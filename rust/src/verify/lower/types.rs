//! Python type annotation lowering and IR expression/type coercion.

use super::*;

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
                        } => self.register_class_type(&def_mod, stmt_idx),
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
                    }) => self.register_class_type(&def_mod, stmt_idx),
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
                let base_name = self.resolve_type_constructor(module, &sub.value)?;
                match base_name.as_str() {
                    "typing.Optional" | "Optional" => {
                        let inner = self.lower_type(module, &sub.slice)?;
                        Ok(Type::Option(Box::new(inner)))
                    }
                    "typing.Union" | "Union" => {
                        let items = unpack_subscript_tuple(&sub.slice);
                        self.lower_union_type(module, &items, preferred_union_name)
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
                        // Support PEP 695 generic workspace dataclasses like `RenewalApprovalPolicyBatch[T]`.
                        if let py::Expr::Name(base_n) = sub.value.as_ref()
                            && let Some(ResolvedSymbol::Class {
                                module: def_mod,
                                stmt_idx,
                            }) = self.loader.resolve_symbol(module, base_n.id.as_str())?
                        {
                            return self.register_class_type(&def_mod, stmt_idx);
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

    pub(super) fn lower_union_type(
        &mut self,
        module: &str,
        exprs: &[&py::Expr],
        preferred_name: Option<String>,
    ) -> Result<Type, VerifyError> {
        let mut has_none = false;
        let mut non_none = Vec::new();
        for e in exprs {
            let ty = self.lower_type(module, e)?;
            if ty == Type::NoneOnly {
                has_none = true;
            } else if !non_none.contains(&ty) {
                non_none.push(ty);
            }
        }
        let base = match non_none.len() {
            0 => return Ok(Type::NoneOnly),
            1 => non_none.into_iter().next().unwrap(),
            _ => {
                if let Some(&existing_idx) = self.union_by_members.get(&non_none) {
                    Type::Union(self.unions[existing_idx].name.clone())
                } else {
                    let union_name = preferred_name.unwrap_or_else(|| {
                        non_none
                            .iter()
                            .map(Type::union_member_name)
                            .collect::<Vec<_>>()
                            .join("_or_")
                    });
                    if !self.union_indices.contains_key(&union_name) {
                        let idx = self.unions.len();
                        self.unions.push(UnionSpec {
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
            let (_, ref param_ty, _, _) = params[slot];
            let (e, ety) = self.lower_expr(call_module, arg, env, Some(param_ty))?;
            bound[slot] = Some(self.coerce_expr(e, &ety, param_ty, line)?);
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
            let (_, ref param_ty, _, _) = params[pos];
            let (e, ety) = self.lower_expr(call_module, &kw.value, env, Some(param_ty))?;
            bound[pos] = Some(self.coerce_expr(e, &ety, param_ty, line)?);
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
        self.coerce_expr(expr, actual, expected, line)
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
