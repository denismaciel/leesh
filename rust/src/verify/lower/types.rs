//! Python type annotation lowering and IR expression/type coercion.

use super::*;
use crate::verify::ir::CallbackDomain;

#[path = "keyword_fields.rs"]
mod keyword_fields;

impl Lowerer {
    // -------------------------------------------------------------------------
    // Type lowering & class/constant registration
    // -------------------------------------------------------------------------

    pub(super) fn lower_stdlib_type(
        &mut self,
        module: &str,
        fqn: &str,
        fallback_name: &str,
        range: ruff_text_size::TextRange,
    ) -> Result<Type, VerifyError> {
        match fqn {
            "uuid.UUID" => Ok(Type::Uuid),
            "datetime.date" => Ok(Type::Date),
            "datetime.datetime" => Ok(Type::DateTime),
            "datetime.time" => Ok(Type::Time),
            "datetime.timedelta" => Ok(Type::TimeDelta),
            "decimal.Decimal" => Ok(Type::Real),
            "typing.Any" => Ok(Type::Opaque("PyObject".into())),
            "typing.Self" => {
                if let Some(ref cls) = self.current_class_name {
                    if self.enum_indices.contains_key(cls) {
                        Ok(Type::Enum(cls.clone()))
                    } else {
                        Ok(Type::Dataclass(cls.clone()))
                    }
                } else {
                    Ok(Type::Opaque("Self".into()))
                }
            }
            "email.headerregistry.Address" => Ok(self.register_email_address_type()),
            _ => {
                let top = fqn.split('.').next().unwrap_or("");
                if !is_stdlib_module(top) {
                    let short = fqn.rsplit('.').next().unwrap_or(fallback_name);
                    Ok(Type::Opaque(sanitize_ident(short)))
                } else {
                    Err(self.err_node(module, range, format!("unsupported stdlib type `{fqn}`")))
                }
            }
        }
    }

    pub(super) fn resolve_qualified_attr_fqn(
        &self,
        module: &str,
        expr: &py::Expr,
    ) -> Option<(String, String)> {
        let mut parts = Vec::new();
        let mut cur = expr;
        while let py::Expr::Attribute(a) = cur {
            parts.push(a.attr.as_str());
            cur = a.value.as_ref();
        }
        let py::Expr::Name(root) = cur else {
            return None;
        };
        if parts.is_empty() {
            return None;
        }
        parts.reverse();
        let attr_name = parts.pop()?.to_string();
        let root_id = root.id.as_str();
        let pm = self.loader.get(module);
        let mapped_root = if let Some(mapped) = pm.module_imports.get(root_id) {
            if mapped.starts_with(&format!("{root_id}.")) && !parts.is_empty() {
                root_id.to_string()
            } else {
                mapped.clone()
            }
        } else if let Some(imp) = pm.imports.get(root_id) {
            format!("{}.{}", imp.module, imp.name)
        } else {
            root_id.to_string()
        };
        let mod_path = if parts.is_empty() {
            mapped_root
        } else {
            format!("{mapped_root}.{}", parts.join("."))
        };
        if mod_path.starts_with("fini'") {
            return None;
        }
        Some((mod_path, attr_name))
    }

    pub(super) fn lower_type(
        &mut self,
        module: &str,
        expr: &py::Expr,
    ) -> Result<Type, VerifyError> {
        self.lower_type_named(module, expr, None)
    }

    pub(super) fn lower_type_named(
        &mut self,
        module: &str,
        expr: &py::Expr,
        preferred_union_name: Option<String>,
    ) -> Result<Type, VerifyError> {
        match expr {
            py::Expr::NoneLiteral(_) => Ok(Type::NoneOnly),
            py::Expr::StringLiteral(s) => {
                let parsed =
                    ruff_python_parser::parse_expression(s.value.to_str()).map_err(|e| {
                        self.err_node(
                            module,
                            expr.range(),
                            format!(
                                "failed to parse string type annotation `{}`: {}",
                                s.value.to_str(),
                                e.error
                            ),
                        )
                    })?;
                self.lower_type_named(module, &parsed.into_syntax().body, preferred_union_name)
            }
            py::Expr::Attribute(attr) => {
                let Some((mod_fqn, attr_name)) = self.resolve_qualified_attr_fqn(module, expr)
                else {
                    return Err(self.err_node(
                        module,
                        expr.range(),
                        "unsupported qualified type annotation",
                    ));
                };
                if self.loader.load_module(&mod_fqn)?
                    && let Some(sym) = self.loader.resolve_symbol(&mod_fqn, &attr_name)?
                {
                    return match sym {
                        ResolvedSymbol::Class {
                            module: def_mod,
                            stmt_idx,
                        } => self.register_class_with_args(&def_mod, stmt_idx, Some(Vec::new())),
                        ResolvedSymbol::Stdlib(fqn) => {
                            self.lower_stdlib_type(module, &fqn, &attr_name, expr.range())
                        }
                        ResolvedSymbol::TypeAlias {
                            module: def_mod,
                            stmt_idx,
                        } => {
                            let (alias_name, rhs) = match &self.loader.get(&def_mod).stmts[stmt_idx]
                            {
                                py::Stmt::TypeAlias(ta) => {
                                    let name = match ta.name.as_ref() {
                                        py::Expr::Name(an) => Some(sanitize_ident(an.id.as_str())),
                                        _ => None,
                                    };
                                    (name, ta.value.as_ref().clone())
                                }
                                py::Stmt::Assign(a) => {
                                    let name = match a.targets.first() {
                                        Some(py::Expr::Name(an)) => {
                                            Some(sanitize_ident(an.id.as_str()))
                                        }
                                        _ => None,
                                    };
                                    (name, a.value.as_ref().clone())
                                }
                                _ => unreachable!(),
                            };
                            let alias_key = (
                                def_mod.clone(),
                                alias_name.clone().unwrap_or_else(|| attr_name.clone()),
                            );
                            if !self.resolving_type_aliases.insert(alias_key.clone()) {
                                return Ok(Type::Opaque(alias_key.1));
                            }
                            let res = self.lower_type_named(
                                &def_mod,
                                &rhs,
                                preferred_union_name.or(alias_name),
                            );
                            self.resolving_type_aliases.remove(&alias_key);
                            res
                        }
                        _ => Err(self.err_node(
                            module,
                            expr.range(),
                            format!("unresolved qualified type `{mod_fqn}.{attr_name}`"),
                        )),
                    };
                }
                let fqn = format!("{mod_fqn}.{attr_name}");
                self.lower_stdlib_type(module, &fqn, attr.attr.as_str(), expr.range())
            }
            py::Expr::Name(n) => {
                let id = n.id.as_str();
                if let Some(bound_ty) = self.type_param_bounds.get(id) {
                    return Ok(bound_ty.clone());
                }
                match id {
                    "int" => return Ok(Type::Int),
                    "float" => return Ok(Type::Real),
                    "bool" => return Ok(Type::Bool),
                    "str" => return Ok(Type::Str),
                    "bytes" => return Ok(Type::Bytes),
                    "object" => return Ok(Type::Opaque("PyObject".into())),
                    "None" => return Ok(Type::NoneOnly),
                    _ => {}
                }
                match self.loader.resolve_symbol(module, id)? {
                    Some(ResolvedSymbol::Stdlib(fqn)) => {
                        self.lower_stdlib_type(module, &fqn, id, expr.range())
                    }
                    Some(ResolvedSymbol::Class {
                        module: def_mod,
                        stmt_idx,
                    }) => self.register_class_with_args(&def_mod, stmt_idx, Some(Vec::new())),
                    Some(ResolvedSymbol::TypeAlias {
                        module: def_mod,
                        stmt_idx,
                    }) => {
                        let (alias_name, rhs) = match &self.loader.get(&def_mod).stmts[stmt_idx] {
                            py::Stmt::TypeAlias(ta) => {
                                let name = match ta.name.as_ref() {
                                    py::Expr::Name(an) => Some(sanitize_ident(an.id.as_str())),
                                    _ => None,
                                };
                                (name, ta.value.as_ref().clone())
                            }
                            py::Stmt::Assign(a) => {
                                let name = match a.targets.first() {
                                    Some(py::Expr::Name(an)) => {
                                        Some(sanitize_ident(an.id.as_str()))
                                    }
                                    _ => None,
                                };
                                (name, a.value.as_ref().clone())
                            }
                            _ => unreachable!(),
                        };
                        let alias_key = (
                            def_mod.clone(),
                            alias_name.clone().unwrap_or_else(|| id.to_string()),
                        );
                        if !self.resolving_type_aliases.insert(alias_key.clone()) {
                            return Ok(Type::Opaque(alias_key.1));
                        }
                        let res = self.lower_type_named(
                            &def_mod,
                            &rhs,
                            preferred_union_name.or(alias_name),
                        );
                        self.resolving_type_aliases.remove(&alias_key);
                        res
                    }
                    Some(ResolvedSymbol::Constant {
                        module: def_mod,
                        stmt_idx,
                    }) => {
                        if self.python_mode
                            && let Some(base) = self.primitive_newtype(&def_mod, stmt_idx)?
                        {
                            self.loader.get(module).require_unique(id)?;
                            return Ok(base);
                        }
                        // Legacy type alias like `DecisionChoiceKey = str`
                        if let py::Stmt::Assign(a) = &self.loader.get(&def_mod).stmts[stmt_idx] {
                            let rhs = a.value.as_ref().clone();
                            let name = match a.targets.first() {
                                Some(py::Expr::Name(an)) => Some(sanitize_ident(an.id.as_str())),
                                _ => None,
                            };
                            return self.lower_type_named(
                                &def_mod,
                                &rhs,
                                preferred_union_name.or(name),
                            );
                        }
                        Err(self.err_node(module, expr.range(), format!("unresolved type `{id}`")))
                    }
                    _ => {
                        Err(self.err_node(module, expr.range(), format!("unresolved type `{id}`")))
                    }
                }
            }
            py::Expr::BinOp(b) if b.op == py::Operator::BitOr => {
                let mut members = Vec::new();
                collect_union_exprs(expr, &mut members);
                self.lower_union_type(module, &members, preferred_union_name)
            }
            py::Expr::Subscript(sub) => {
                if self.python_mode
                    && let Some(kind) = runtime::collection(self.loader.get(module), &sub.value)
                {
                    let args = unpack_subscript_tuple(&sub.slice);
                    return match (kind, args.as_slice()) {
                        ("FrozenMap", [key, value]) => Ok(Type::Map(
                            Box::new(self.lower_type(module, key)?),
                            Box::new(self.lower_type(module, value)?),
                        )),
                        ("SortedTuple" | "UniqueTuple", [item]) => {
                            let ty = self.lower_type(module, item)?;
                            runtime::sequence_check(kind, &ty, "xs")?;
                            Ok(Type::Seq(Box::new(ty)))
                        }
                        _ => Err(self.err_node(
                            module,
                            expr.range(),
                            "invalid leesh_core collection annotation",
                        )),
                    };
                }
                let base_name = self.resolve_type_constructor(module, &sub.value)?;
                match base_name.as_str() {
                    "typing.Annotated" | "Annotated" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        if let Some(inner) = items.first() {
                            self.lower_type_named(module, inner, preferred_union_name)
                        } else {
                            Err(self.err_node(
                                module,
                                expr.range(),
                                "`Annotated[...]` expects at least 1 type argument",
                            ))
                        }
                    }
                    "typing.Optional" | "Optional" => {
                        let inner = self.lower_type(module, &sub.slice)?;
                        match inner {
                            Type::Option(_) => Ok(inner),
                            Type::NoneOnly => Ok(Type::NoneOnly),
                            other => Ok(Type::Option(Box::new(other))),
                        }
                    }
                    "typing.Union" | "Union" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        self.lower_union_type(module, &items, preferred_union_name)
                    }
                    "typing.Callable" | "collections.abc.Callable" if self.python_mode => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        let [py::Expr::List(inputs), output] = items.as_slice() else {
                            return Err(self.err_node(
                                module,
                                expr.range(),
                                "Callable requires an explicit list of positional argument types",
                            ));
                        };
                        let params = inputs
                            .elts
                            .iter()
                            .map(|input| self.lower_type(module, input))
                            .collect::<Result<Vec<_>, _>>()?;
                        let result = self.lower_type(module, output)?;
                        Ok(Type::Callable {
                            params,
                            result: Box::new(result),
                            domain: CallbackDomain::Unknown,
                        })
                    }
                    "collections.abc.Collection"
                    | "collections.abc.Sequence"
                    | "collections.abc.Iterable"
                    | "typing.Collection"
                    | "typing.Sequence"
                    | "typing.Iterable"
                    | "list"
                    | "typing.List" => {
                        let inner = self.lower_type(module, &sub.slice)?;
                        Ok(Type::Seq(Box::new(inner)))
                    }
                    "tuple" | "typing.Tuple" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        if items.len() == 2 && matches!(items[1], py::Expr::EllipsisLiteral(_)) {
                            let inner = self.lower_type(module, items[0])?;
                            Ok(Type::Seq(Box::new(inner)))
                        } else if items.len() >= 2 {
                            let mut elem_tys = Vec::with_capacity(items.len());
                            for item in items {
                                elem_tys.push(self.lower_type(module, item)?);
                            }
                            Ok(Type::Tuple(elem_tys))
                        } else {
                            Err(VerifyError::new(format!(
                                "unsupported single-element tuple type in `{module}`"
                            )))
                        }
                    }
                    "frozenset"
                    | "set"
                    | "typing.FrozenSet"
                    | "typing.Set"
                    | "collections.abc.Set"
                    | "collections.abc.AbstractSet" => {
                        let inner = self.lower_type(module, &sub.slice)?;
                        Ok(Type::Set(Box::new(inner)))
                    }
                    "dict"
                    | "typing.Dict"
                    | "collections.abc.Mapping"
                    | "collections.abc.MutableMapping"
                    | "typing.Mapping"
                    | "typing.MutableMapping"
                    | "frozendict" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        if items.len() != 2 {
                            return Err(VerifyError::new(format!(
                                "mapping type `{base_name}[...]` expects 2 type arguments in `{module}`"
                            )));
                        }
                        let k_ty = self.lower_type(module, items[0])?;
                        let v_ty = self.lower_type(module, items[1])?;
                        Ok(Type::Map(Box::new(k_ty), Box::new(v_ty)))
                    }
                    "typing.Literal" | "Literal" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        if !items.is_empty()
                            && items
                                .iter()
                                .all(|e| matches!(e, py::Expr::StringLiteral(_)))
                        {
                            Ok(Type::Str)
                        } else if !items.is_empty()
                            && items
                                .iter()
                                .all(|e| matches!(e, py::Expr::NumberLiteral(_)))
                        {
                            Ok(Type::Int)
                        } else if !items.is_empty()
                            && items
                                .iter()
                                .all(|e| matches!(e, py::Expr::BooleanLiteral(_)))
                        {
                            Ok(Type::Bool)
                        } else if items.len() == 1
                            && let py::Expr::Attribute(a) = items[0]
                            && let py::Expr::Name(en) = a.value.as_ref()
                            && let Some(ResolvedSymbol::Class {
                                module: def_mod,
                                stmt_idx,
                            }) = self.loader.resolve_symbol(module, en.id.as_str())?
                        {
                            self.register_class_type(&def_mod, stmt_idx)
                        } else {
                            Err(VerifyError::new(format!(
                                "unsupported `Literal[...]` annotation in `{module}`"
                            )))
                        }
                    }
                    other => {
                        // Support PEP 695 generic type aliases (`type FieldUpdate[T] = T | _Unset`)
                        // and generic workspace dataclasses (`RenewalApprovalPolicyBatch[T]`).
                        let resolved_base = match sub.value.as_ref() {
                            py::Expr::Name(base_n) => {
                                self.loader.resolve_symbol(module, base_n.id.as_str())?
                            }
                            py::Expr::Attribute(_) => {
                                if let Some((mod_fqn, attr_name)) =
                                    self.resolve_qualified_attr_fqn(module, &sub.value)
                                    && self.loader.load_module(&mod_fqn)?
                                {
                                    self.loader.resolve_symbol(&mod_fqn, &attr_name)?
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        match resolved_base {
                            Some(ResolvedSymbol::TypeAlias {
                                module: def_mod,
                                stmt_idx,
                            }) => {
                                return self.lower_generic_type_alias(
                                    module,
                                    &def_mod,
                                    stmt_idx,
                                    &sub.slice,
                                    preferred_union_name,
                                    expr.range(),
                                );
                            }
                            Some(ResolvedSymbol::Class {
                                module: def_mod,
                                stmt_idx,
                            }) => {
                                let args = unpack_subscript_tuple(&sub.slice)
                                    .into_iter()
                                    .map(|arg| self.lower_type(module, arg))
                                    .collect::<Result<Vec<_>, _>>()?;
                                if args.is_empty() {
                                    return Err(self.err_node(
                                        module,
                                        expr.range(),
                                        "empty class type argument list",
                                    ));
                                }
                                return self.register_class_with_args(
                                    &def_mod,
                                    stmt_idx,
                                    Some(args),
                                );
                            }
                            _ => {}
                        }
                        Err(self.err_node(
                            module,
                            expr.range(),
                            format!("unsupported generic type `{other}[...]`"),
                        ))
                    }
                }
            }
            _ => Err(self.err_node(module, expr.range(), "unsupported type annotation")),
        }
    }

    pub(super) fn resolve_type_constructor(
        &mut self,
        module: &str,
        expr: &py::Expr,
    ) -> Result<String, VerifyError> {
        match expr {
            py::Expr::Name(n) => {
                let id = n.id.as_str();
                if matches!(
                    id,
                    "list" | "tuple" | "set" | "frozenset" | "dict" | "frozendict"
                ) {
                    return Ok(id.to_string());
                }
                match self.loader.resolve_symbol(module, id)? {
                    Some(ResolvedSymbol::Stdlib(fqn)) => Ok(fqn),
                    _ => Ok(id.to_string()),
                }
            }
            py::Expr::Attribute(_) => {
                if let Some((mod_fqn, attr_name)) = self.resolve_qualified_attr_fqn(module, expr) {
                    Ok(format!("{mod_fqn}.{attr_name}"))
                } else {
                    Err(self.err_node(
                        module,
                        expr.range(),
                        "unsupported qualified type constructor",
                    ))
                }
            }
            _ => Err(self.err_node(
                module,
                expr.range(),
                "unsupported type constructor expression",
            )),
        }
    }

    pub(super) fn lower_generic_type_alias(
        &mut self,
        use_module: &str,
        def_mod: &str,
        stmt_idx: usize,
        slice: &py::Expr,
        preferred_union_name: Option<String>,
        range: ruff_text_size::TextRange,
    ) -> Result<Type, VerifyError> {
        let arg_exprs = unpack_subscript_tuple(slice);
        let mut lowered_args = Vec::with_capacity(arg_exprs.len());
        for a in arg_exprs {
            lowered_args.push(self.lower_type(use_module, a)?);
        }

        let (alias_name, type_params, rhs) = match &self.loader.get(def_mod).stmts[stmt_idx] {
            py::Stmt::TypeAlias(ta) => {
                let name = match ta.name.as_ref() {
                    py::Expr::Name(an) => sanitize_ident(an.id.as_str()),
                    _ => "Alias".to_string(),
                };
                let tps: Vec<(String, Option<py::Expr>)> = ta
                    .type_params
                    .as_deref()
                    .map(|tps| {
                        tps.type_params
                            .iter()
                            .filter_map(|tp| match tp {
                                py::TypeParam::TypeVar(tv) => Some((
                                    tv.name.as_str().to_string(),
                                    tv.default.as_deref().cloned(),
                                )),
                                _ => None,
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                (name, tps, ta.value.as_ref().clone())
            }
            py::Stmt::Assign(a) => {
                let name = match a.targets.first() {
                    Some(py::Expr::Name(an)) => sanitize_ident(an.id.as_str()),
                    _ => "Alias".to_string(),
                };
                (name, Vec::new(), a.value.as_ref().clone())
            }
            _ => {
                return Err(self.err_node(
                    use_module,
                    range,
                    "unsupported generic type alias definition",
                ));
            }
        };

        let arg_sig: String = lowered_args
            .iter()
            .map(Type::union_member_name)
            .collect::<Vec<_>>()
            .join("_");
        let alias_key = (def_mod.to_string(), format!("{alias_name}[{arg_sig}]"));
        if !self.resolving_type_aliases.insert(alias_key.clone()) {
            return Ok(Type::Opaque(alias_name));
        }

        let saved_tps = std::mem::take(&mut self.type_param_bounds);
        for (idx, (tp_name, default_ast)) in type_params.into_iter().enumerate() {
            if let Some(arg_ty) = lowered_args.get(idx) {
                self.type_param_bounds.insert(tp_name, arg_ty.clone());
            } else if let Some(def_expr) = default_ast {
                let def_ty = self.lower_type(def_mod, &def_expr)?;
                self.type_param_bounds.insert(tp_name, def_ty);
            } else {
                self.type_param_bounds
                    .insert(tp_name.clone(), Type::Opaque(sanitize_ident(&tp_name)));
            }
        }
        let res = self.lower_type_named(def_mod, &rhs, preferred_union_name);
        self.type_param_bounds = saved_tps;
        self.resolving_type_aliases.remove(&alias_key);
        res
    }

    pub(super) fn flatten_union_member(
        &self,
        ty: Type,
        has_none: &mut bool,
        non_none: &mut Vec<Type>,
    ) {
        match ty {
            Type::NoneOnly => {
                *has_none = true;
            }
            Type::Option(inner) => {
                *has_none = true;
                self.flatten_union_member(*inner, has_none, non_none);
            }
            Type::Union(u_name) => {
                if let Some(&uidx) = self.union_indices.get(&u_name) {
                    let members = self.unions[uidx].member_types.clone();
                    for m in members {
                        self.flatten_union_member(m, has_none, non_none);
                    }
                } else if !non_none.contains(&Type::Union(u_name.clone())) {
                    non_none.push(Type::Union(u_name));
                }
            }
            other => {
                if !non_none.contains(&other) {
                    non_none.push(other);
                }
            }
        }
    }

    /// Expand a union member expression, flattening nested union type aliases (`A | B | C`)
    /// without eagerly registering intermediate unused union datatypes.
    pub(super) fn collect_flattened_union_member(
        &mut self,
        module: &str,
        expr: &py::Expr,
        has_none: &mut bool,
        non_none: &mut Vec<Type>,
    ) -> Result<(), VerifyError> {
        // Expand `Annotated[T, ...]`
        if let py::Expr::Subscript(sub) = expr
            && let Ok(base) = self.resolve_type_constructor(module, &sub.value)
        {
            match base.as_str() {
                "typing.Annotated" | "Annotated" => {
                    let items = unpack_subscript_tuple(&sub.slice);
                    if let Some(inner) = items.first() {
                        return self
                            .collect_flattened_union_member(module, inner, has_none, non_none);
                    }
                }
                "typing.Optional" | "Optional" => {
                    *has_none = true;
                    return self
                        .collect_flattened_union_member(module, &sub.slice, has_none, non_none);
                }
                "typing.Union" | "Union" => {
                    let items = unpack_subscript_tuple(&sub.slice);
                    for item in items {
                        self.collect_flattened_union_member(module, item, has_none, non_none)?;
                    }
                    return Ok(());
                }
                _ => {}
            }
        }
        // Expand nested `A | B`
        if let py::Expr::BinOp(b) = expr
            && b.op == py::Operator::BitOr
        {
            self.collect_flattened_union_member(module, &b.left, has_none, non_none)?;
            self.collect_flattened_union_member(module, &b.right, has_none, non_none)?;
            return Ok(());
        }
        // Expand non-generic `TypeAlias` whose RHS is a union/optional without creating a dead intermediate union.
        if let py::Expr::Name(n) = expr
            && !self.type_param_bounds.contains_key(n.id.as_str())
            && let Ok(Some(ResolvedSymbol::TypeAlias {
                module: def_mod,
                stmt_idx,
            })) = self.loader.resolve_symbol(module, n.id.as_str())
        {
            let rhs_opt = match &self.loader.get(&def_mod).stmts[stmt_idx] {
                py::Stmt::TypeAlias(ta)
                    if ta
                        .type_params
                        .as_deref()
                        .is_none_or(|t| t.type_params.is_empty()) =>
                {
                    Some((sanitize_ident(n.id.as_str()), ta.value.as_ref().clone()))
                }
                py::Stmt::Assign(a) => {
                    Some((sanitize_ident(n.id.as_str()), a.value.as_ref().clone()))
                }
                _ => None,
            };
            if let Some((alias_name, rhs)) = rhs_opt {
                let alias_key = (def_mod.clone(), alias_name.clone());
                if !self.resolving_type_aliases.insert(alias_key.clone()) {
                    let op = Type::Opaque(alias_name);
                    if !non_none.contains(&op) {
                        non_none.push(op);
                    }
                    return Ok(());
                }
                let res = self.collect_flattened_union_member(&def_mod, &rhs, has_none, non_none);
                self.resolving_type_aliases.remove(&alias_key);
                return res;
            }
        }

        let ty = self.lower_type(module, expr)?;
        self.flatten_union_member(ty, has_none, non_none);
        Ok(())
    }

    pub(super) fn lower_union_type(
        &mut self,
        module: &str,
        exprs: &[&py::Expr],
        preferred_name: Option<String>,
    ) -> Result<Type, VerifyError> {
        // Preserve named union aliases inside `Alias | None` (e.g. `AgentDecisionState | None`
        // -> `Option<AgentDecisionState>`, rather than flattening into `Option<A_or_B_or_C_or_D>`).
        let non_none_exprs: Vec<&py::Expr> = exprs
            .iter()
            .copied()
            .filter(|e| {
                !matches!(e, py::Expr::NoneLiteral(_))
                    && !matches!(e, py::Expr::Name(n) if n.id.as_str() == "None")
            })
            .collect();
        if non_none_exprs.len() == 1 && non_none_exprs.len() < exprs.len() {
            let inner = self.lower_type_named(module, non_none_exprs[0], None)?;
            return match inner {
                Type::Option(_) => Ok(inner),
                Type::NoneOnly => Ok(Type::NoneOnly),
                other => Ok(Type::Option(Box::new(other))),
            };
        }

        // Preserve the Python container class only for directly spelled, closed
        // scalar/list/dict unions. Flattening arbitrary aliases loses this information.
        let direct_containers = self.python_mode
            && exprs.iter().all(|e| match e {
                py::Expr::NoneLiteral(_) => true,
                py::Expr::Name(n) => matches!(n.id.as_str(), "int" | "str" | "bool" | "float"),
                py::Expr::Subscript(s) => matches!(s.value.as_ref(), py::Expr::Name(n)
                    if matches!(n.id.as_str(), "list" | "dict")
                    && matches!(self.loader.resolve_symbol(module, n.id.as_str()), Ok(None))),
                _ => false,
            });
        let mut has_none = false;
        let mut non_none = Vec::new();
        for e in exprs {
            let start = non_none.len();
            self.collect_flattened_union_member(module, e, &mut has_none, &mut non_none)?;
            // A recursive PEP 695 alias refers to the entire nullable type, not
            // just its non-null union. Only replace direct self references.
            if direct_containers
                && let Some(alias) = &preferred_name
                && self
                    .resolving_type_aliases
                    .contains(&(module.to_owned(), alias.clone()))
                && let py::Expr::Subscript(sub) = e
                && let Some(py::Expr::Name(child)) = unpack_subscript_tuple(&sub.slice).last()
                && child.id.as_str() == alias
                && let Some(Type::Seq(ty) | Type::Map(_, ty)) = non_none.get_mut(start)
                && matches!(ty.as_ref(), Type::Opaque(name) if name == alias)
            {
                let inner = Type::Union(alias.clone());
                **ty = if non_none_exprs.len() < exprs.len() {
                    Type::Option(Box::new(inner))
                } else {
                    inner
                };
            }
        }
        let concrete_containers = direct_containers
            && non_none
                .iter()
                .any(|ty| matches!(ty, Type::Seq(_) | Type::Map(_, _)));
        self.intern_union(non_none, preferred_name, concrete_containers, has_none)
    }

    pub(super) fn intern_union(
        &mut self,
        non_none: Vec<Type>,
        preferred_name: Option<String>,
        concrete_containers: bool,
        has_none: bool,
    ) -> Result<Type, VerifyError> {
        let base = match non_none.len() {
            0 => return Ok(Type::NoneOnly),
            1 => non_none.into_iter().next().unwrap(),
            _ => {
                if let Some(&existing_idx) = self.union_by_members.get(&non_none) {
                    if self.unions[existing_idx].concrete_containers != concrete_containers {
                        return Err(VerifyError::new(
                            "ambiguous runtime classes for erased union containers",
                        ));
                    }
                    Type::Union(self.unions[existing_idx].name.clone())
                } else {
                    let union_name = preferred_name.unwrap_or_else(|| {
                        non_none
                            .iter()
                            .map(Type::union_member_name)
                            .collect::<Vec<_>>()
                            .join("_or_")
                    });
                    if self.python_mode && self.union_indices.contains_key(&union_name) {
                        return Err(VerifyError::new(format!(
                            "conflicting union definitions for `{union_name}`"
                        )));
                    }
                    if !self.union_indices.contains_key(&union_name) {
                        let idx = self.unions.len();
                        self.unions.push(UnionSpec {
                            concrete_containers,
                            name: union_name.clone(),
                            member_types: non_none.clone(),
                        });
                        self.union_indices.insert(union_name.clone(), idx);
                        self.union_by_members.insert(non_none, idx);
                    }
                    Type::Union(union_name)
                }
            }
        };
        if has_none {
            Ok(Type::Option(Box::new(base)))
        } else {
            Ok(base)
        }
    }

    /// Field annotations constrain incoming records just as they constrain
    /// individual parameters. Every caller must establish the same domain.
    pub(super) fn record_literal_domains(
        &mut self,
        ty: &Type,
        param: &str,
        visiting: &mut HashSet<String>,
    ) -> Result<Vec<String>, VerifyError> {
        let name = match ty {
            Type::Option(inner) => {
                let domains =
                    self.record_literal_domains(inner, &format!("{param}.value"), visiting)?;
                return Ok(domains
                    .into_iter()
                    .map(|d| format!("{param}.None? || ({d})"))
                    .collect());
            }
            Type::Map(_, value) => {
                let key = format!("literal'{}", param.len());
                let domains =
                    self.record_literal_domains(value, &format!("{param}[{key}]"), visiting)?;
                return Ok(domains
                    .into_iter()
                    .map(|d| format!("forall {key} :: {key} in {param} ==> ({d})"))
                    .collect());
            }
            Type::Seq(inner) => {
                let index = format!("literal'{}", param.len());
                let domains =
                    self.record_literal_domains(inner, &format!("{param}[{index}]"), visiting)?;
                return Ok(domains
                    .into_iter()
                    .map(|d| format!("forall {index} :: 0 <= {index} < |{param}| ==> ({d})"))
                    .collect());
            }
            Type::Dataclass(name) => name,
            _ => return Ok(Vec::new()),
        };
        let Some(meta) = self.dataclass_meta.get(name) else {
            return Ok(Vec::new());
        };
        // Recursive records stop at the back edge. No assumptions about
        // deeper elements are needed to type the outer record.
        // Built-in records such as email.headerregistry.Address have no Python class body.
        if meta.module.is_empty() {
            return Ok(Vec::new());
        }
        if !meta.type_args.is_empty() || !visiting.insert(name.clone()) {
            return Ok(Vec::new());
        }
        let children: Vec<_> = meta
            .fields
            .iter()
            .filter(|f| {
                matches!(
                    f.ty,
                    Type::Dataclass(_) | Type::Option(_) | Type::Seq(_) | Type::Map(..)
                )
            })
            .map(|f| (f.name.clone(), f.ty.clone()))
            .collect();
        let pm = self.loader.get(&meta.module);
        let py::Stmt::ClassDef(class) = &pm.stmts[meta.class_stmt_idx] else {
            return Ok(Vec::new());
        };
        let annotations: Vec<_> = class
            .body
            .iter()
            .filter_map(|stmt| {
                let py::Stmt::AnnAssign(field) = stmt else {
                    return None;
                };
                let py::Expr::Name(n) = field.target.as_ref() else {
                    return None;
                };
                let f = meta.fields.iter().find(|f| f.py_name == n.id.as_str())?;
                if !self
                    .read_fields
                    .contains(&(name.clone(), f.py_name.clone()))
                {
                    return None;
                }
                let ty = match &f.ty {
                    Type::Option(inner) => inner.as_ref(),
                    t => t,
                };
                if !matches!(ty, Type::Int | Type::Str | Type::Bool) {
                    return None;
                }
                Some((format!("{param}.{}", f.name), (*field.annotation).clone()))
            })
            .collect();
        let module = meta.module.clone();
        let mut domains = Vec::new();
        for (field, annotation) in annotations {
            if let Some(domain) =
                self.extract_literal_domain_precondition(&module, &annotation, &field)?
            {
                domains.push(domain);
            }
        }
        for (field, ty) in children {
            domains.extend(self.record_literal_domains(
                &ty,
                &format!("{param}.{field}"),
                visiting,
            )?);
        }
        visiting.remove(name);
        Ok(domains)
    }

    /// Extract an automatic Dafny domain precondition for a `Literal[...]` parameter type
    /// (including through `Annotated[...]`, type aliases, and `Literal[...] | None`).
    pub(super) fn extract_literal_domain_precondition(
        &mut self,
        module: &str,
        expr: &py::Expr,
        param_dafny: &str,
    ) -> Result<Option<String>, VerifyError> {
        let mut visited: HashSet<(String, String)> = HashSet::new();
        let Some((values, is_optional)) =
            self.collect_literal_domain_values(module, expr, &mut visited)?
        else {
            return Ok(None);
        };
        if values.is_empty() {
            return Ok(None);
        }
        let target = if is_optional {
            format!("{param_dafny}.value")
        } else {
            param_dafny.to_string()
        };
        let disj = values
            .iter()
            .map(|v| format!("{target} == {v}"))
            .collect::<Vec<_>>()
            .join(" || ");
        if is_optional {
            Ok(Some(format!("{param_dafny}.None? || {disj}")))
        } else {
            Ok(Some(disj))
        }
    }

    fn collect_literal_domain_values(
        &mut self,
        module: &str,
        expr: &py::Expr,
        visited: &mut HashSet<(String, String)>,
    ) -> Result<Option<(Vec<String>, bool)>, VerifyError> {
        match expr {
            py::Expr::StringLiteral(s) => {
                if let Ok(parsed) = ruff_python_parser::parse_expression(s.value.to_str()) {
                    return self.collect_literal_domain_values(
                        module,
                        &parsed.into_syntax().body,
                        visited,
                    );
                }
                Ok(None)
            }
            py::Expr::Name(n) => {
                let id = n.id.as_str();
                if self.type_param_bounds.contains_key(id) {
                    return Ok(None);
                }
                match self.loader.resolve_symbol(module, id)? {
                    Some(ResolvedSymbol::TypeAlias {
                        module: def_mod,
                        stmt_idx,
                    }) => {
                        let key = (def_mod.clone(), id.to_string());
                        if !visited.insert(key) {
                            return Ok(None);
                        }
                        let rhs_opt = match &self.loader.get(&def_mod).stmts[stmt_idx] {
                            py::Stmt::TypeAlias(ta)
                                if ta
                                    .type_params
                                    .as_deref()
                                    .is_none_or(|t| t.type_params.is_empty()) =>
                            {
                                Some(ta.value.as_ref().clone())
                            }
                            py::Stmt::Assign(a) => Some(a.value.as_ref().clone()),
                            _ => None,
                        };
                        if let Some(rhs) = rhs_opt {
                            return self.collect_literal_domain_values(&def_mod, &rhs, visited);
                        }
                        Ok(None)
                    }
                    Some(ResolvedSymbol::Constant {
                        module: def_mod,
                        stmt_idx,
                    }) => {
                        let key = (def_mod.clone(), id.to_string());
                        if !visited.insert(key) {
                            return Ok(None);
                        }
                        if let py::Stmt::Assign(a) = &self.loader.get(&def_mod).stmts[stmt_idx] {
                            let rhs = a.value.as_ref().clone();
                            return self.collect_literal_domain_values(&def_mod, &rhs, visited);
                        }
                        Ok(None)
                    }
                    _ => Ok(None),
                }
            }
            py::Expr::Attribute(_) => {
                if let Some((mod_fqn, attr_name)) = self.resolve_qualified_attr_fqn(module, expr)
                    && self.loader.load_module(&mod_fqn)?
                    && let Some(ResolvedSymbol::TypeAlias {
                        module: def_mod,
                        stmt_idx,
                    }) = self.loader.resolve_symbol(&mod_fqn, &attr_name)?
                {
                    let key = (def_mod.clone(), attr_name);
                    if !visited.insert(key) {
                        return Ok(None);
                    }
                    let rhs_opt = match &self.loader.get(&def_mod).stmts[stmt_idx] {
                        py::Stmt::TypeAlias(ta)
                            if ta
                                .type_params
                                .as_deref()
                                .is_none_or(|t| t.type_params.is_empty()) =>
                        {
                            Some(ta.value.as_ref().clone())
                        }
                        py::Stmt::Assign(a) => Some(a.value.as_ref().clone()),
                        _ => None,
                    };
                    if let Some(rhs) = rhs_opt {
                        return self.collect_literal_domain_values(&def_mod, &rhs, visited);
                    }
                }
                Ok(None)
            }
            py::Expr::Subscript(sub) => {
                let Ok(base) = self.resolve_type_constructor(module, &sub.value) else {
                    return Ok(None);
                };
                match base.as_str() {
                    "typing.Annotated" | "Annotated" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        if let Some(inner) = items.first() {
                            return self.collect_literal_domain_values(module, inner, visited);
                        }
                        Ok(None)
                    }
                    "typing.Optional" | "Optional" => {
                        if let Some((vals, _)) =
                            self.collect_literal_domain_values(module, &sub.slice, visited)?
                        {
                            return Ok(Some((vals, true)));
                        }
                        Ok(None)
                    }
                    "typing.Union" | "Union" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        let mut all_vals = Vec::new();
                        let mut is_opt = false;
                        for item in items {
                            if matches!(item, py::Expr::NoneLiteral(_))
                                || matches!(item, py::Expr::Name(n) if n.id.as_str() == "None")
                            {
                                is_opt = true;
                                continue;
                            }
                            let Some((sub_vals, sub_opt)) =
                                self.collect_literal_domain_values(module, item, visited)?
                            else {
                                return Ok(None);
                            };
                            is_opt |= sub_opt;
                            for v in sub_vals {
                                if !all_vals.contains(&v) {
                                    all_vals.push(v);
                                }
                            }
                        }
                        Ok((!all_vals.is_empty()).then_some((all_vals, is_opt)))
                    }
                    "typing.Literal" | "Literal" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        if !items.is_empty()
                            && items
                                .iter()
                                .all(|e| matches!(e, py::Expr::StringLiteral(_)))
                        {
                            let mut vals = Vec::with_capacity(items.len());
                            for item in items {
                                if let py::Expr::StringLiteral(sl) = item {
                                    let formatted = format_expr_for_spec(&Expr::StrLit(
                                        sl.value.to_str().to_string(),
                                    ));
                                    if !vals.contains(&formatted) {
                                        vals.push(formatted);
                                    }
                                }
                            }
                            return Ok(Some((vals, false)));
                        }
                        if !items.is_empty()
                            && items.iter().all(|e| match e {
                                py::Expr::NumberLiteral(n) => {
                                    matches!(n.value, py::Number::Int(_))
                                }
                                py::Expr::UnaryOp(u)
                                    if u.op == py::UnaryOp::USub
                                        && matches!(
                                            u.operand.as_ref(),
                                            py::Expr::NumberLiteral(n)
                                                if matches!(n.value, py::Number::Int(_))
                                        ) =>
                                {
                                    true
                                }
                                _ => false,
                            })
                        {
                            let mut vals = Vec::with_capacity(items.len());
                            for item in items {
                                let formatted = match item {
                                    py::Expr::NumberLiteral(n) => match &n.value {
                                        py::Number::Int(i) => i.to_string(),
                                        _ => unreachable!(),
                                    },
                                    py::Expr::UnaryOp(u) => match u.operand.as_ref() {
                                        py::Expr::NumberLiteral(n) => match &n.value {
                                            py::Number::Int(i) => format!("-{i}"),
                                            _ => unreachable!(),
                                        },
                                        _ => unreachable!(),
                                    },
                                    _ => unreachable!(),
                                };
                                if !vals.contains(&formatted) {
                                    vals.push(formatted);
                                }
                            }
                            return Ok(Some((vals, false)));
                        }
                        Ok(None)
                    }
                    _ => Ok(None),
                }
            }
            py::Expr::BinOp(b) if b.op == py::Operator::BitOr => {
                let mut members = Vec::new();
                collect_union_exprs(expr, &mut members);
                let mut all_vals = Vec::new();
                let mut is_opt = false;
                for m in members {
                    if matches!(m, py::Expr::NoneLiteral(_))
                        || matches!(m, py::Expr::Name(n) if n.id.as_str() == "None")
                    {
                        is_opt = true;
                        continue;
                    }
                    let Some((sub_vals, sub_opt)) =
                        self.collect_literal_domain_values(module, m, visited)?
                    else {
                        return Ok(None);
                    };
                    is_opt |= sub_opt;
                    for v in sub_vals {
                        if !all_vals.contains(&v) {
                            all_vals.push(v);
                        }
                    }
                }
                Ok((!all_vals.is_empty()).then_some((all_vals, is_opt)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn register_email_address_type(&mut self) -> Type {
        let name = "Address".to_string();
        if self.dataclass_meta.contains_key(&name) {
            return Type::Dataclass(name);
        }
        let fields_meta = vec![
            DataclassFieldMeta {
                name: "addr_spec".into(),
                py_name: "addr_spec".into(),
                ty: Type::Str,
                default_expr: None,
                init: true,
            },
            DataclassFieldMeta {
                name: "domain".into(),
                py_name: "domain".into(),
                ty: Type::Str,
                default_expr: None,
                init: true,
            },
        ];
        let fields_ir = vec![
            DataclassField {
                name: "addr_spec".into(),
                py_name: "addr_spec".into(),
                ty: Type::Str,
                default: None,
            },
            DataclassField {
                name: "domain".into(),
                py_name: "domain".into(),
                ty: Type::Str,
                default: None,
            },
        ];
        self.dataclass_meta.insert(
            name.clone(),
            DataclassMeta {
                type_args: Vec::new(),
                module: String::new(),
                class_stmt_idx: 0,
                fields: fields_meta,
                methods: HashMap::new(),
                class_vars: HashMap::new(),
            },
        );
        let dc_idx = self.dataclasses.len();
        self.dataclasses.push(DataclassDecl {
            name: name.clone(),
            fields: fields_ir,
            methods: Vec::new(),
            loc: None,
        });
        self.dataclass_indices.insert(name.clone(), dc_idx);
        Type::Dataclass(name)
    }

    /// If `ann` is `ClassVar[T]` or bare `ClassVar` (from `typing`), return `Some(Some(T))` or `Some(None)`.
    pub(super) fn extract_classvar_inner<'a>(
        &mut self,
        module: &str,
        ann: &'a py::Expr,
    ) -> Result<Option<Option<&'a py::Expr>>, VerifyError> {
        let is_cv_head = |this: &mut Self, head: &py::Expr| -> Result<bool, VerifyError> {
            match head {
                py::Expr::Name(n) => {
                    if n.id.as_str() == "ClassVar" {
                        return Ok(true);
                    }
                    Ok(matches!(
                        this.loader.resolve_symbol(module, n.id.as_str())?,
                        Some(ResolvedSymbol::Stdlib(ref fqn)) if fqn == "typing.ClassVar"
                    ))
                }
                py::Expr::Attribute(a) if a.attr.as_str() == "ClassVar" => {
                    if let py::Expr::Name(m) = a.value.as_ref() {
                        Ok(this
                            .loader
                            .get(module)
                            .module_imports
                            .get(m.id.as_str())
                            .is_some_and(|rm| rm == "typing"))
                    } else {
                        Ok(false)
                    }
                }
                _ => Ok(false),
            }
        };
        match ann {
            py::Expr::Subscript(s) if is_cv_head(self, &s.value)? => Ok(Some(Some(&s.slice))),
            other if is_cv_head(self, other)? => Ok(Some(None)),
            _ => Ok(None),
        }
    }

    pub(super) fn coerce_tuple_to_seq_if_unifiable(
        &self,
        expr: Expr,
        ty: Type,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if let Type::Tuple(etys) = &ty
            && !etys.is_empty()
        {
            let mut unified = etys[0].clone();
            let mut ok = true;
            for et in &etys[1..] {
                if let Some(u) = unify_optional_types(&unified, et) {
                    unified = u;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                if let Expr::TupleLit(elts) = &expr {
                    let mut coerced = Vec::with_capacity(elts.len());
                    for (e, et) in elts.iter().zip(etys.iter()) {
                        coerced.push(self.coerce_expr(e.clone(), et, &unified, line)?);
                    }
                    return Ok((Expr::SeqLit(coerced), Type::Seq(Box::new(unified))));
                }
                if is_cheap_scrutinee(&expr) {
                    let mut coerced = Vec::with_capacity(etys.len());
                    for (idx, et) in etys.iter().enumerate() {
                        let proj = Expr::TupleIndex {
                            target: Box::new(expr.clone()),
                            index: idx,
                        };
                        coerced.push(self.coerce_expr(proj, et, &unified, line)?);
                    }
                    return Ok((Expr::SeqLit(coerced), Type::Seq(Box::new(unified))));
                } else {
                    let tmp = "tup_iter".to_string();
                    let mut coerced = Vec::with_capacity(etys.len());
                    for (idx, et) in etys.iter().enumerate() {
                        let proj = Expr::TupleIndex {
                            target: Box::new(Expr::Var(tmp.clone())),
                            index: idx,
                        };
                        coerced.push(self.coerce_expr(proj, et, &unified, line)?);
                    }
                    return Ok((
                        Expr::Let {
                            var: tmp,
                            val: Box::new(expr),
                            body: Box::new(Expr::SeqLit(coerced)),
                        },
                        Type::Seq(Box::new(unified)),
                    ));
                }
            }
        }
        Ok((expr, ty))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_bound_call_args(
        &mut self,
        call_module: &str,
        def_module: &str,
        callee_label: &str,
        params: &[(String, Type, Option<py::Expr>, bool)],
        arguments: &py::Arguments,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Vec<Expr>, VerifyError> {
        self.bind_slots(
            call_module,
            def_module,
            callee_label,
            &mut params.to_vec(),
            arguments,
            env,
            line,
            &Binding::Declared,
        )
    }

    /// Only a literal table whose every value is a checked function can
    /// be looked up and invoked. An annotation on a parameter cannot promise
    /// this. Refuse unpacking and indirect table construction.
    pub(super) fn callback_table(
        &mut self,
        module: &str,
        name: &str,
        expr: &py::Expr,
        expected: &mut Type,
        line: usize,
    ) -> Result<(), VerifyError> {
        let Type::Map(_, value) = expected else {
            return Ok(());
        };
        let Type::Callable { domain, .. } = value.as_mut() else {
            return Ok(());
        };
        self.loader.get(module).require_unique(name)?;
        let literal = match expr {
            py::Expr::Call(c)
                if matches!(c.func.as_ref(), py::Expr::Name(n) if n.id.as_str()=="frozendict")
                    && c.arguments.keywords.is_empty()
                    && c.arguments.args.len() == 1 =>
            {
                self.check_builtin(module, "frozendict", &LocalEnv::default(), line)?;
                &c.arguments.args[0]
            }
            _ => expr,
        };
        if let py::Expr::Dict(d) = literal
            && !d.items.is_empty()
            && d.items
                .iter()
                .all(|i| i.key.is_some() && matches!(i.value, py::Expr::Name(_)))
        {
            // The name hook binds each value and enqueues the definition.
            *domain = CallbackDomain::Checked;
        }
        Ok(())
    }

    // A total arrow needs a checked body, including every __post_init__
    // assertion. It is never enough to pass the bare Dafny record constructor.
    fn constructor_callback(
        &mut self,
        module: &str,
        line: usize,
        env: &LocalEnv,
        params: &[Type],
        constructed: &Type,
        result: &Type,
    ) -> Result<Expr, VerifyError> {
        let Type::Dataclass(name) = constructed else {
            return Err(self.err_at(module, line, "expected a dataclass callback"));
        };
        let meta = &self.dataclass_meta[name];
        let pm = self.loader.get(&meta.module);
        let py::Stmt::ClassDef(class) = &pm.stmts[meta.class_stmt_idx] else {
            unreachable!()
        };
        pm.require_unique(class.name.as_str())?;
        let invalid = || {
            self.err_at(
                module,
                line,
                "expected a frozen dataclass with matching positional signature",
            )
        };
        let [decorator] = class.decorator_list.as_slice() else {
            return Err(invalid());
        };
        let Some(dec) = decorator.expression.as_call_expr() else {
            return Err(invalid());
        };
        let Some(factory) = dec.func.as_name_expr() else {
            return Err(invalid());
        };
        pm.require_unique(factory.id.as_str())?;
        if !pm
            .imports
            .get(factory.id.as_str())
            .is_some_and(|imp| imp.module == "dataclasses" && imp.name == "dataclass")
            || class.type_params.is_some()
            || !dec.arguments.args.is_empty()
            || !dec
                .arguments
                .keywords
                .iter()
                .any(|kw| kw.arg.as_deref() == Some("frozen"))
            || !dec.arguments.keywords.iter().all(|kw| {
                (matches!(kw.arg.as_deref(), Some("frozen" | "slots"))
                    || (params.is_empty() && kw.arg.as_deref() == Some("kw_only")))
                    && matches!(kw.value, py::Expr::BooleanLiteral(ref b) if b.value)
            })
            || !meta.fields.iter().map(|field| &field.ty).eq(params)
            || meta
                .fields
                .iter()
                .any(|field| !field.init || field.default_expr.is_some())
            || class.body.iter().any(|stmt| match stmt {
                py::Stmt::AnnAssign(field)
                    if params.is_empty()
                        && field
                            .target
                            .as_name_expr()
                            .is_some_and(|n| meta.class_vars.contains_key(n.id.as_str())) =>
                {
                    false
                }
                py::Stmt::Assign(a)
                    if params.is_empty()
                        && a.value
                            .as_name_expr()
                            .is_some_and(|n| pm.functions.contains_key(n.id.as_str()))
                        && a.targets.iter().all(|t| {
                            t.as_name_expr()
                                .is_some_and(|n| !n.id.as_str().starts_with("__"))
                        }) =>
                {
                    false
                }
                py::Stmt::Pass(_) => false,
                py::Stmt::FunctionDef(f)
                    if params.is_empty() && !f.name.as_str().starts_with("__") =>
                {
                    false
                }
                py::Stmt::AnnAssign(field) => {
                    field.value.is_some()
                        || !field
                            .target
                            .as_name_expr()
                            .is_some_and(|n| meta.fields.iter().any(|f| f.py_name == n.id.as_str()))
                }
                py::Stmt::FunctionDef(f) => f.name.as_str() != "__post_init__",
                _ => !is_docstring_stmt(stmt),
            })
        {
            return Err(invalid());
        }
        let formals = meta
            .fields
            .iter()
            .enumerate()
            .map(|(i, field)| Param {
                name: format!("arg'{i}"),
                py_name: field.py_name.clone(),
                ty: field.ty.clone(),
                default: None,
            })
            .collect::<Vec<_>>();
        let value = Expr::DataclassCtor {
            type_name: name.clone(),
            qualified: false,
            args: formals.iter().map(|p| Expr::Var(p.name.clone())).collect(),
        };
        let body = self.checked_construction(module, line, &LocalEnv::default(), name, value)?;
        let body = self.coerce_expr(body, constructed, result, line)?;
        let helper = self.alloc_helper_name("constructor");
        if env.has_dafny_name(&helper) {
            return Err(self.err_at(module, line, "shadowed constructor helper"));
        }
        self.helper_functions.push(FunctionDecl {
            name: helper.clone(),
            params: formals,
            ret_ty: result.clone(),
            requires: vec![],
            requires_locs: vec![],
            ensures: vec![],
            ensures_locs: vec![],
            decreases: vec![],
            decreases_locs: vec![],
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });
        Ok(Expr::Var(helper))
    }

    /// Preserve the callback signature during specialization. A bare
    /// annotation can describe a partial function, so only a named, checked
    /// workspace definition can supply a total callback.
    pub(super) fn bind_callback(
        &mut self,
        module: &str,
        arg: &py::Expr,
        env: &LocalEnv,
        slot: &mut Type,
        variable: Option<&str>,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        let Type::Callable {
            params,
            result,
            domain,
        } = slot
        else {
            unreachable!()
        };
        let infer = variable.is_some_and(|key| **result == Type::Opaque(sanitize_ident(key)));
        if let py::Expr::Lambda(lambda) = arg {
            let expected = (!infer).then_some(result.as_ref());
            let (expr, actual) = self.bind_lambda(module, lambda, env, params, expected, line)?;
            **result = actual;
            *domain = CallbackDomain::Checked;
            return Ok(expr);
        }
        let py::Expr::Name(n) = arg else {
            return Err(self.err_at(module, line, "expected a named callback"));
        };
        let id = n.id.as_str();
        if let Some((
            name,
            Type::Callable {
                params: actual,
                result: returned,
                domain: known,
            },
        )) = env.vars.get(id)
            && actual == params
            && (infer || returned == result)
        {
            **result = (**returned).clone();
            *domain = *known;
            return Ok(Expr::Var(name.clone()));
        }
        if env.vars.contains_key(id) || env.local_fns.contains_key(id) {
            return Err(self.err_at(module, line, "incompatible local callback"));
        }
        self.check_helper_name(module, id, n.range())?;
        let symbol = self.loader.resolve_symbol(module, id)?;
        if self.python_mode
            && let Some(ResolvedSymbol::Class {
                module: source,
                stmt_idx,
            }) = &symbol
        {
            let actual = self.register_class_with_args(source, *stmt_idx, Some(vec![]))?;
            if infer {
                **result = actual.clone();
            } else if actual != **result
                && !matches!(result.as_ref(), Type::Union(u)
                if self.union_indices.get(u).is_some_and(|&i| self.unions[i].member_types.contains(&actual)))
            {
                return Err(self.err_at(module, line, "constructor callback result mismatch"));
            }
            let helper = self.constructor_callback(module, line, env, params, &actual, result)?;
            *domain = CallbackDomain::Checked;
            return Ok(helper);
        }
        let Some(ResolvedSymbol::Function {
            module: source,
            stmt_idx,
        }) = symbol
        else {
            return Err(self.err_at(module, line, "expected a workspace callback function"));
        };
        let pm = self.loader.get(&source);
        let f = Self::get_fn_def_stmt(pm, stmt_idx, None);
        let name = f.name.as_str().to_owned();
        pm.require_unique(&name)?;
        if !f.parameters.kwonlyargs.is_empty()
            || f.type_params.is_some()
            || !f.decorator_list.is_empty()
            || f.is_async
        {
            return Err(self.err_at(module, line, "unsupported callback signature"));
        }
        let meta = self.register_fn_sig(&source, &name, stmt_idx)?;
        if meta.is_method
            || env.has_dafny_name(&meta.name)
            || meta.params.iter().any(|p| p.default_expr.is_some())
            || !meta.params.iter().map(|p| &p.ty).eq(params.iter())
            || matches!(meta.ret_ty, Type::Result(..) | Type::Unit)
            || (!infer && meta.ret_ty != **result)
        {
            return Err(self.err_at(
                module,
                line,
                "expected a pure callback with matching positional signature",
            ));
        }
        **result = meta.ret_ty;
        self.enqueue_fn((source, name));
        *domain = CallbackDomain::Checked;
        Ok(Expr::Var(meta.name))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn bind_slots(
        &mut self,
        call_module: &str,
        def_module: &str,
        callee_label: &str,
        params: &mut [(String, Type, Option<py::Expr>, bool)],
        arguments: &py::Arguments,
        env: &LocalEnv,
        line: usize,
        binding: &Binding,
    ) -> Result<Vec<Expr>, VerifyError> {
        let expanded = if self.python_mode
            && matches!(binding, Binding::Declared)
            && env.bound_arguments == Some(arguments.range())
            && arguments.keywords.iter().any(|kw| kw.arg.is_none())
            && self
                .dataclass_meta
                .get(callee_label)
                .is_some_and(|meta| meta.module == def_module)
        {
            Some(keyword_fields::expand(
                self,
                call_module,
                callee_label,
                arguments,
                env,
            )?)
        } else {
            None
        };
        let arguments = expanded.as_ref().unwrap_or(arguments);
        let lower_argument = |this: &mut Self, arg: &py::Expr, ty: &mut Type| {
            if let Binding::Specialize { variable } = binding
                && matches!(ty, Type::Callable { .. })
            {
                return this.bind_callback(call_module, arg, env, ty, variable.as_deref(), line);
            }
            let argument = |this: &mut Self, expected: Option<&Type>| {
                if env.bound_arguments == Some(arguments.range()) {
                    this.lower_bound_value(call_module, arg, env, expected, None)
                } else {
                    this.lower_expr(call_module, arg, env, expected)
                }
            };
            if matches!(binding, Binding::Specialize { .. })
                && matches!(ty, Type::Opaque(n) if n == "PyObject")
            {
                let (expr, actual) = argument(this, None)?;
                if matches!(actual, Type::Unit | Type::NoneOnly | Type::Real) {
                    return Err(this.err_at(
                        call_module,
                        line,
                        "cannot specialize object with an ambiguous runtime type",
                    ));
                }
                *ty = actual;
                return Ok(expr);
            }
            if let Binding::Specialize {
                variable: Some(variable),
            } = binding
                && matches!(ty, Type::Seq(inner) if **inner == Type::Opaque(sanitize_ident(variable)))
            {
                let (expr, actual) = argument(this, None)?;
                let element = match &actual {
                    Type::Seq(inner) => Some(inner.as_ref()),
                    Type::Tuple(items) => items
                        .first()
                        .filter(|first| items.iter().all(|t| t == *first)),
                    _ => None,
                };
                if let Some(
                    t @ (Type::Str | Type::Int | Type::Bool | Type::Dataclass(_) | Type::Enum(_)),
                ) = element
                {
                    *ty = Type::Seq(Box::new(t.clone()));
                }
                return this.coerce_expr_with_env(expr, &actual, ty, Some(arg), env, line);
            }
            let (expr, actual) = argument(this, Some(ty))?;
            if this.python_mode
                && def_module.starts_with("fini'")
                && matches!(ty, Type::Seq(_))
                && !this.accepts_finilei_list(call_module, env, arg, &expr, &actual)
            {
                return Err(this.err_at(
                    call_module,
                    line,
                    "Finilei List requires a Python list or tuple",
                ));
            }
            this.coerce_expr_with_env(expr, &actual, ty, Some(arg), env, line)
        };
        let mut bound: Vec<Option<Expr>> = vec![None; params.len()];

        // Map positional args only to `init == true` slots.
        let init_slots: Vec<usize> = params
            .iter()
            .enumerate()
            .filter_map(|(i, (_, _, _, init))| (*init).then_some(i))
            .collect();

        for (i, arg) in arguments.args.iter().enumerate() {
            if matches!(arg, py::Expr::Starred(_)) {
                return Err(VerifyError::new(format!(
                    "line {line}: `*args` unpacking in call to `{callee_label}` is not supported"
                )));
            }
            let Some(&slot) = init_slots.get(i) else {
                return Err(VerifyError::new(format!(
                    "line {line}: too many positional arguments to `{callee_label}`"
                )));
            };
            bound[slot] = Some(lower_argument(self, arg, &mut params[slot].1)?);
        }

        // Keyword arguments
        for kw in &arguments.keywords {
            let Some(kw_name) = kw.arg.as_ref() else {
                return Err(VerifyError::new(format!(
                    "line {line}: `**kwargs` unpacking in call to `{callee_label}` is not supported"
                )));
            };
            let kw_str = kw_name.as_str();
            let pos = params
                .iter()
                .position(|(name, _, _, _)| name == kw_str)
                .ok_or_else(|| {
                    VerifyError::new(format!(
                        "line {line}: unknown keyword argument `{kw_str}` to `{callee_label}`"
                    ))
                })?;
            if self.python_mode && bound[pos].is_some() {
                return Err(self.err_at(
                    call_module,
                    line,
                    format!("duplicate argument `{kw_str}`"),
                ));
            }
            let argument = lower_argument(self, &kw.value, &mut params[pos].1)?;
            if expanded.is_some() {
                parser::check_callback(self, call_module, &kw.value, &argument)?;
            }
            bound[pos] = Some(argument);
        }

        // Fill defaults for any omitted arguments (including `init=False` dataclass fields).
        let empty_env = LocalEnv::default();
        let mut out = Vec::with_capacity(params.len());
        for (i, slot) in bound.into_iter().enumerate() {
            match slot {
                Some(e) => out.push(e),
                None => {
                    let (ref pname, ref pty, ref default_ast, _) = params[i];
                    let def_ast = default_ast.as_ref().ok_or_else(|| {
                        VerifyError::new(format!(
                            "line {line}: missing required argument `{pname}` to `{callee_label}`"
                        ))
                    })?;
                    let (e, ety) = self.lower_expr(def_module, def_ast, &empty_env, Some(pty))?;
                    out.push(self.coerce_expr(e, &ety, pty, line)?);
                }
            }
        }
        Ok(out)
    }

    pub(super) fn try_widen_sub_union(
        &self,
        expr: Expr,
        src_union: &str,
        dst_union: &str,
        excluded: Option<&HashSet<Type>>,
        env: Option<&LocalEnv>,
    ) -> Option<Expr> {
        let &src_idx = self.union_indices.get(src_union)?;
        let &dst_idx = self.union_indices.get(dst_union)?;
        let src_spec = &self.unions[src_idx];
        let dst_spec = &self.unions[dst_idx];
        let remaining: Vec<&Type> = src_spec
            .member_types
            .iter()
            .filter(|m| excluded.is_none_or(|ex| !ex.contains(*m)))
            .collect();
        if remaining.is_empty() || !remaining.iter().all(|m| dst_spec.member_types.contains(*m)) {
            return None;
        }
        let (bind, target) = if is_cheap_scrutinee(&expr) {
            (None, expr)
        } else {
            let tmp = env
                .map(|e| self.fresh_local_name(e, "u"))
                .unwrap_or_else(|| "u_widen".to_string());
            (Some((tmp.clone(), expr)), Expr::Var(tmp))
        };
        let mut iter = remaining.into_iter().rev();
        let last = iter.next()?;
        let last_ctor = last.union_member_name();
        let mut acc = Expr::UnionWrap {
            union_name: dst_union.to_string(),
            ctor_name: last_ctor.clone(),
            qualified: true,
            args: vec![Expr::UnionUnwrap {
                target: Box::new(target.clone()),
                union_name: src_union.to_string(),
                ctor_name: last_ctor,
                field_name: String::new(),
                is_merged: false,
            }],
        };
        for rem in iter {
            let ctor = rem.union_member_name();
            let wrapped = Expr::UnionWrap {
                union_name: dst_union.to_string(),
                ctor_name: ctor.clone(),
                qualified: true,
                args: vec![Expr::UnionUnwrap {
                    target: Box::new(target.clone()),
                    union_name: src_union.to_string(),
                    ctor_name: ctor.clone(),
                    field_name: String::new(),
                    is_merged: false,
                }],
            };
            acc = Expr::If {
                cond: Box::new(Expr::UnionVariantTest {
                    target: Box::new(target.clone()),
                    union_name: src_union.to_string(),
                    ctor_name: ctor,
                }),
                then_br: Box::new(wrapped),
                else_br: Box::new(acc),
            };
        }
        if let Some((var, val)) = bind {
            acc = Expr::Let {
                var,
                val: Box::new(val),
                body: Box::new(acc),
            };
        }
        Some(acc)
    }

    pub(super) fn coerce_expr_with_env(
        &self,
        expr: Expr,
        actual: &Type,
        expected: &Type,
        val_ast: Option<&py::Expr>,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        if let (Type::Union(src_u), Type::Union(dst_u)) = (actual, expected)
            && src_u != dst_u
        {
            let excluded = val_ast
                .and_then(expr_path)
                .and_then(|p| env.excluded_variants.get(&p));
            if let Some(widened) =
                self.try_widen_sub_union(expr.clone(), src_u, dst_u, excluded, Some(env))
            {
                return Ok(widened);
            }
        }
        // Narrow `Option<Union>` -> `Option<T>` or `Option<SubUnion>` when variants were excluded
        // (e.g., `FieldUpdate[UUID | None]` after `if isinstance(x, _Unset): ...`).
        if let (Type::Option(a_inner), Type::Option(e_inner)) = (actual, expected)
            && let Type::Union(src_u) = a_inner.as_ref()
            && let Some(excluded) = val_ast
                .and_then(expr_path)
                .and_then(|p| env.excluded_variants.get(&p))
            && let Some(&src_idx) = self.union_indices.get(src_u)
        {
            let remaining: Vec<Type> = self.unions[src_idx]
                .member_types
                .iter()
                .filter(|m| !excluded.contains(*m))
                .cloned()
                .collect();
            let v_var = self.fresh_local_name(env, "v_opt");
            let mapped = if remaining.len() == 1 && &remaining[0] == e_inner.as_ref() {
                let ctor = remaining[0].union_member_name();
                Some(Expr::UnionUnwrap {
                    target: Box::new(Expr::Var(v_var.clone())),
                    union_name: src_u.clone(),
                    ctor_name: ctor,
                    field_name: String::new(),
                    is_merged: false,
                })
            } else if let Type::Union(dst_u) = e_inner.as_ref() {
                self.try_widen_sub_union(
                    Expr::Var(v_var.clone()),
                    src_u,
                    dst_u,
                    Some(excluded),
                    Some(env),
                )
            } else {
                None
            };
            if let Some(mapped_expr) = mapped {
                return Ok(Expr::Match {
                    scrutinee: Box::new(expr),
                    arms: vec![
                        (MatchPattern::Ctor("None".into()), Expr::NoneLit),
                        (
                            MatchPattern::CtorBind("Some".into(), v_var),
                            Expr::Some(Box::new(mapped_expr)),
                        ),
                    ],
                });
            }
        }
        self.coerce_expr(expr, actual, expected, line)
    }

    // Erasing an enum to its text is valid only for the ordinary StrEnum
    // implementation. Hooks or mixins can change equality and conversion.
    fn plain_text_enum(&self, name: &str) -> bool {
        let Some(meta) = self.enum_meta.get(name) else {
            return false;
        };
        let pm = self.loader.get(&meta.module);
        let py::Stmt::ClassDef(class) = &pm.stmts[meta.class_stmt_idx] else {
            return false;
        };
        let [base] = class.bases() else { return false };
        let binding = match base {
            py::Expr::Name(n) => n,
            py::Expr::Attribute(a) if let Some(n) = a.value.as_name_expr() => n,
            _ => return false,
        };
        if !self.is_str_enum(name)
            || pm.require_unique(binding.id.as_str()).is_err()
            || !pm.imported_call(base, &LocalEnv::default(), "enum", "StrEnum")
            || !class.decorator_list.is_empty()
            || !class.keywords().is_empty()
            || class.type_params.is_some()
        {
            return false;
        }
        let mut values = HashSet::new();
        class.body.iter().all(|stmt| {
            if is_docstring_stmt(stmt) {
                return true;
            }
            let py::Stmt::Assign(a) = stmt else {
                return false;
            };
            matches!((a.targets.as_slice(), a.value.as_ref()),
                ([py::Expr::Name(n)], py::Expr::StringLiteral(v))
                if !n.id.as_str().starts_with('_') && values.insert(v.value.to_str()))
        })
    }

    pub(super) fn coerce_expr(
        &self,
        expr: Expr,
        actual: &Type,
        expected: &Type,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        if actual == expected {
            return Ok(expr);
        }
        // The projection is partial. Dafny must prove the integer tag,
        // including exclusion of Python bool, at this precise use site.
        if self.python_mode
            && matches!(actual, Type::Opaque(n) if n=="PyObject")
            && *expected == Type::Int
        {
            return Ok(Expr::FieldAccess {
                target: Box::new(expr),
                field: "py_int".into(),
            });
        }
        // Preserve the runtime tag at object-valued returns and in
        // heterogeneous records. An optional scalar has two possible tags.
        if self.python_mode && matches!(expected, Type::Opaque(n) if n == "PyObject") {
            let wrap = |tag: &str, args| Expr::UnionWrap {
                union_name: "PyObject".into(),
                ctor_name: tag.into(),
                qualified: true,
                args,
            };
            let null = || wrap("PyNull", vec![]);
            if matches!(expr, Expr::NoneLit) {
                return Ok(null());
            }
            if let Type::Option(inner) = actual {
                let name = "boxed'value";
                let v = Expr::Var(name.into());
                let present = self.coerce_expr(
                    Expr::OptionValue(Box::new(v.clone())),
                    inner,
                    expected,
                    line,
                )?;
                return Ok(Expr::Let {
                    var: name.into(),
                    val: Box::new(expr),
                    body: Box::new(Expr::If {
                        cond: Box::new(Expr::OptionIsSome(Box::new(v))),
                        then_br: Box::new(present),
                        else_br: Box::new(null()),
                    }),
                });
            }
            match actual {
                Type::Str => return Ok(wrap("PyText", vec![expr])),
                Type::Enum(name) if self.plain_text_enum(name) => {
                    let text = self.coerce_expr(expr, actual, &Type::Str, line)?;
                    return Ok(wrap("PyText", vec![text]));
                }
                Type::Bool => return Ok(wrap("PyBool", vec![expr])),
                Type::Int => return Ok(wrap("PyInteger", vec![expr])),
                Type::Dataclass(name) if let Some(tag) = self.record_tag(name) => {
                    return Ok(wrap(&tag, vec![expr]));
                }
                _ => {}
            }
        }
        // Int -> Real promotion
        if *actual == Type::Int && *expected == Type::Real {
            return Ok(Expr::IntToReal(Box::new(expr)));
        }
        // StrEnum -> string coercion via `EnumName_value(...)`
        if let (Type::Enum(enum_name), Type::Str) = (actual, expected) {
            return Ok(Expr::EnumValue {
                enum_name: enum_name.clone(),
                expr: Box::new(expr),
            });
        }
        // Set<T> -> Seq<T> coercion (e.g. passing `frozenset[T]` to `Collection[T]`/`Iterable[T]`)
        if let (Type::Set(a_inner), Type::Seq(e_inner)) = (actual, expected)
            && a_inner == e_inner
        {
            return Ok(Expr::SetToSeq(Box::new(expr)));
        }
        // Empty collection literals inherit expected element / container type.
        if matches!((&expr, expected), (Expr::SeqLit(v), Type::Seq(_)) if v.is_empty()) {
            return Ok(expr);
        }
        if matches!((&expr, expected), (Expr::SeqLit(v), Type::Set(_)) if v.is_empty()) {
            return Ok(Expr::SetLit(Vec::new()));
        }
        if matches!((&expr, expected), (Expr::SetLit(v), Type::Set(_)) if v.is_empty()) {
            return Ok(expr);
        }
        if matches!((&expr, expected), (Expr::SetLit(v), Type::Seq(_)) if v.is_empty()) {
            return Ok(Expr::SeqLit(Vec::new()));
        }
        if matches!((&expr, expected), (Expr::MapLit(v), Type::Map(_, _)) if v.is_empty()) {
            return Ok(expr);
        }
        // Result Ok-lifting (`T` -> `Ok(T)`).
        if let Type::Result(ok_ty, _) = expected
            && let Ok(inner_coerced) = self.coerce_expr(expr.clone(), actual, ok_ty, line)
        {
            return Ok(Expr::Ok(Box::new(inner_coerced)));
        }
        // Homogeneous tuple -> Seq coercion (literals and fixed-tuple values)
        if let (Type::Tuple(etys), Type::Seq(inner)) = (actual, expected)
            && !etys.is_empty()
        {
            if let Expr::TupleLit(elts) = &expr {
                let mut coerced = Vec::with_capacity(elts.len());
                let mut all_ok = true;
                for (e, et) in elts.iter().zip(etys.iter()) {
                    if let Ok(c) = self.coerce_expr(e.clone(), et, inner, line) {
                        coerced.push(c);
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    return Ok(Expr::SeqLit(coerced));
                }
            } else if etys.iter().all(|t| t == inner.as_ref()) && is_cheap_scrutinee(&expr) {
                let elts = (0..etys.len())
                    .map(|idx| Expr::TupleIndex {
                        target: Box::new(expr.clone()),
                        index: idx,
                    })
                    .collect();
                return Ok(Expr::SeqLit(elts));
            }
        }
        // A homogeneous sequence of one dataclass variant can be used as a
        // sequence of its union. Bind the input once, preserving order and length.
        if let (Type::Seq(src), Type::Seq(dst)) = (actual, expected)
            && matches!(src.as_ref(), Type::Dataclass(_))
            && matches!(dst.as_ref(), Type::Union(_))
        {
            if let Expr::SeqLit(items) = expr {
                return items
                    .into_iter()
                    .map(|item| self.coerce_expr(item, src, dst, line))
                    .collect::<Result<Vec<_>, _>>()
                    .map(Expr::SeqLit);
            }
            let source = "variant_items".to_string();
            let index = "variant_index".to_string();
            let item = Expr::Index {
                target: Box::new(Expr::Var(source.clone())),
                index: Box::new(Expr::Var(index.clone())),
            };
            let widened = self.coerce_expr(item, src, dst, line)?;
            return Ok(Expr::Let {
                var: source.clone(),
                val: Box::new(expr),
                body: Box::new(Expr::SeqMap {
                    idx_var: index,
                    len: Box::new(Expr::Len(Box::new(Expr::Var(source)))),
                    body: Box::new(widened),
                }),
            });
        }
        // Optional lifting (`None` -> `None`, `T` -> `Some(T)` including coercible `T`).
        if let Type::Option(inner) = expected {
            if *actual == Type::NoneOnly {
                return Ok(Expr::NoneLit);
            }
            if actual == inner.as_ref() {
                if let Expr::OptionValue(orig) = expr {
                    return Ok(*orig);
                }
                return Ok(Expr::Some(Box::new(expr)));
            }
            if !matches!(actual, Type::Option(_))
                && let Ok(inner_coerced) = self.coerce_expr(expr.clone(), actual, inner, line)
            {
                return Ok(Expr::Some(Box::new(inner_coerced)));
            }
            if let Type::Option(a_inner) = actual {
                let v_var = "v_opt".to_string();
                if let Ok(mapped) = self.coerce_expr(Expr::Var(v_var.clone()), a_inner, inner, line)
                {
                    return Ok(Expr::Match {
                        scrutinee: Box::new(expr),
                        arms: vec![
                            (MatchPattern::Ctor("None".into()), Expr::NoneLit),
                            (
                                MatchPattern::CtorBind("Some".into(), v_var),
                                Expr::Some(Box::new(mapped)),
                            ),
                        ],
                    });
                }
            }
        }
        // Union wrapping (`A` -> `Union.A(...)`) and sub-union widening (`A | B` -> `A | B | C`).
        if let Type::Union(union_name) = expected
            && let Some(&uidx) = self.union_indices.get(union_name)
        {
            let spec = &self.unions[uidx];
            if spec.member_types.contains(actual) {
                return Ok(Expr::UnionWrap {
                    union_name: union_name.clone(),
                    ctor_name: actual.union_member_name(),
                    qualified: true,
                    args: vec![expr],
                });
            }
            // Empty collection literal or homogeneous tuple -> unique `Seq<T>` / `Set<T>` union variant
            if matches!(&expr, Expr::SeqLit(v) if v.is_empty()) {
                let seq_variants: Vec<&Type> = spec
                    .member_types
                    .iter()
                    .filter(|m| matches!(m, Type::Seq(_)))
                    .collect();
                if seq_variants.len() == 1 {
                    return Ok(Expr::UnionWrap {
                        union_name: union_name.clone(),
                        ctor_name: seq_variants[0].union_member_name(),
                        qualified: true,
                        args: vec![Expr::SeqLit(Vec::new())],
                    });
                }
            }
            if matches!(&expr, Expr::SetLit(v) if v.is_empty()) {
                let set_variants: Vec<&Type> = spec
                    .member_types
                    .iter()
                    .filter(|m| matches!(m, Type::Set(_)))
                    .collect();
                if set_variants.len() == 1 {
                    return Ok(Expr::UnionWrap {
                        union_name: union_name.clone(),
                        ctor_name: set_variants[0].union_member_name(),
                        qualified: true,
                        args: vec![Expr::SetLit(Vec::new())],
                    });
                }
            }
            if matches!(actual, Type::Tuple(_)) {
                let seq_variants: Vec<&Type> = spec
                    .member_types
                    .iter()
                    .filter(|m| matches!(m, Type::Seq(_)))
                    .collect();
                if seq_variants.len() == 1
                    && let Ok(coerced_seq) =
                        self.coerce_expr(expr.clone(), actual, seq_variants[0], line)
                {
                    return Ok(Expr::UnionWrap {
                        union_name: union_name.clone(),
                        ctor_name: seq_variants[0].union_member_name(),
                        qualified: true,
                        args: vec![coerced_seq],
                    });
                }
            }
            if let Type::Union(src_union) = actual
                && let Some(widened) =
                    self.try_widen_sub_union(expr.clone(), src_union, union_name, None, None)
            {
                return Ok(widened);
            }
        }
        Err(VerifyError::new(format!(
            "line {line}: type mismatch: expected `{}`, got `{}`",
            expected.dafny_name(),
            actual.dafny_name()
        )))
    }
}
