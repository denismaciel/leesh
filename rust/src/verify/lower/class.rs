//! Class, enum, dataclass, union-field, property, and constant registration.

use super::*;

pub(super) type LoweredClassMethod = ((String, Vec<FnParamMeta>, Type), FunctionDecl);

impl Lowerer {
    /// Resolve a class on a statically imported workspace module. An ordinary
    /// object method, including one on a shadowing local, is not a constructor.
    pub(super) fn imported_class(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
    ) -> Result<Option<Type>, VerifyError> {
        let py::Expr::Attribute(attr) = expr else {
            return Ok(None);
        };
        let py::Expr::Name(base) = attr.value.as_ref() else {
            return Ok(None);
        };
        let root = base.id.as_str();
        let pm = self.loader.get(module);
        if env.vars.contains_key(root)
            || pm
                .module_imports
                .get(root)
                .is_some_and(|path| path.starts_with(&format!("{root}.")))
            || !(pm.module_imports.contains_key(root) || pm.imports.contains_key(root))
        {
            return Ok(None);
        }
        let Some((path, name)) = self.resolve_qualified_attr_fqn(module, expr) else {
            return Ok(None);
        };
        if self.loader.load_module(&path)?
            && let Some(ResolvedSymbol::Class {
                module: def_mod,
                stmt_idx,
            }) = self.loader.resolve_symbol(&path, &name)?
        {
            return self.register_class_type(&def_mod, stmt_idx).map(Some);
        }
        Ok(None)
    }

    pub(super) fn register_class_type(
        &mut self,
        module: &str,
        stmt_idx: usize,
    ) -> Result<Type, VerifyError> {
        // Constructor/method references reuse the specialization selected by annotations.
        self.register_class_with_args(module, stmt_idx, None)
    }

    pub(super) fn register_class_with_args(
        &mut self,
        module: &str,
        stmt_idx: usize,
        args: Option<Vec<Type>>,
    ) -> Result<Type, VerifyError> {
        let (class_def, class_line) = {
            let pm = self.loader.get(module);
            let c = match &pm.stmts[stmt_idx] {
                py::Stmt::ClassDef(c) => c.clone(),
                _ => unreachable!(),
            };
            let line = pm.line_index.line_of(c.name.range().start().to_usize());
            (c, line)
        };
        let class_loc = Some(self.loc_at(module, class_line));
        let mut name =
            if self.python_mode && is_dataclass(&class_def) && class_def.type_params.is_some() {
                self.specialization_name(module, stmt_idx, &class_def, args.as_deref())?
            } else {
                sanitize_ident(class_def.name.as_str())
            };
        // A short name is not a class identity. Preserve the familiar name for
        // the first class and qualify subsequent definitions from other modules.
        if self.python_mode
            && self
                .dataclass_meta
                .get(&name)
                .is_some_and(|meta| meta.module != module)
        {
            name = format!("{}_{}", module.replace('.', "_"), name);
        }
        if let Some(meta) = self.enum_meta.get(&name) {
            if meta.module != module || meta.class_stmt_idx != stmt_idx {
                return Err(self.err_at(
                    module,
                    class_line,
                    format!("conflicting class definitions for `{name}`"),
                ));
            }
            return Ok(Type::Enum(name));
        }
        if let Some(meta) = self.dataclass_meta.get(&name) {
            // The IR has a single constructor per class. Never silently reuse its fields
            // for a different specialization, including a bare annotation.
            if meta.module != module
                || meta.class_stmt_idx != stmt_idx
                || args.as_ref().is_some_and(|types| *types != meta.type_args)
            {
                return Err(self.err_at(
                    module,
                    class_line,
                    format!("conflicting dataclass specializations for `{name}`; only one definition and one set of type arguments are supported per verification unit"),
                ));
            }
            return Ok(Type::Dataclass(name));
        }
        let type_args = args.unwrap_or_default();

        if let Some(enum_kind) = enum_class_kind(&class_def) {
            let mut members = Vec::new();
            let mut methods = HashMap::new();
            let extract_enum_lit = |val: &py::Expr| -> Option<(String, bool)> {
                match val {
                    py::Expr::StringLiteral(s) => Some((s.value.to_str().to_string(), false)),
                    py::Expr::NumberLiteral(n) => match &n.value {
                        py::Number::Int(i) => Some((i.to_string(), true)),
                        _ => None,
                    },
                    py::Expr::UnaryOp(u)
                        if matches!(u.op, py::UnaryOp::USub | py::UnaryOp::UAdd) =>
                    {
                        if let py::Expr::NumberLiteral(n) = u.operand.as_ref()
                            && let py::Number::Int(i) = &n.value
                        {
                            let s = if u.op == py::UnaryOp::USub {
                                format!("-{i}")
                            } else {
                                i.to_string()
                            };
                            Some((s, true))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };
            let is_non_member_attr = |mname: &str| {
                (mname.starts_with("__") && mname.ends_with("__")) || mname == "_ignore_"
            };
            for (body_idx, stmt) in class_def.body.iter().enumerate() {
                match stmt {
                    py::Stmt::Assign(a) => {
                        let stmt_line = self
                            .loader
                            .get(module)
                            .line_index
                            .line_of(a.range().start().to_usize());
                        if a.targets.len() != 1 {
                            return Err(self.err_at(
                                module,
                                stmt_line,
                                format!("enum `{name}` has unsupported multi-target assignment"),
                            ));
                        }
                        if let py::Expr::Name(m) = &a.targets[0] {
                            let mname = m.id.as_str();
                            if is_non_member_attr(mname) {
                                continue;
                            }
                            let Some((val_str, is_int)) = extract_enum_lit(a.value.as_ref()) else {
                                return Err(self.err_at(
                                    module,
                                    stmt_line,
                                    format!(
                                        "enum `{name}` member `{mname}` has unsupported non-literal value"
                                    ),
                                ));
                            };
                            if enum_kind == EnumKind::Int && !is_int {
                                return Err(self.err_at(
                                    module,
                                    stmt_line,
                                    format!(
                                        "IntEnum `{name}` member `{mname}` must have an integer literal value"
                                    ),
                                ));
                            }
                            if enum_kind == EnumKind::Str && is_int {
                                return Err(self.err_at(
                                    module,
                                    stmt_line,
                                    format!(
                                        "StrEnum `{name}` member `{mname}` must have a string literal value"
                                    ),
                                ));
                            }
                            members.push((sanitize_ident(mname), val_str));
                        } else {
                            return Err(self.err_at(
                                module,
                                stmt_line,
                                format!("enum `{name}` has unsupported assignment target"),
                            ));
                        }
                    }
                    py::Stmt::AnnAssign(a) => {
                        if is_classvar_annotation(&a.annotation) {
                            continue;
                        }
                        let Some(val) = a.value.as_deref() else {
                            continue;
                        };
                        let stmt_line = self
                            .loader
                            .get(module)
                            .line_index
                            .line_of(a.range().start().to_usize());
                        if let py::Expr::Name(m) = a.target.as_ref() {
                            let mname = m.id.as_str();
                            if is_non_member_attr(mname) {
                                continue;
                            }
                            let Some((val_str, is_int)) = extract_enum_lit(val) else {
                                return Err(self.err_at(
                                    module,
                                    stmt_line,
                                    format!(
                                        "enum `{name}` member `{mname}` has unsupported non-literal value"
                                    ),
                                ));
                            };
                            if enum_kind == EnumKind::Int && !is_int {
                                return Err(self.err_at(
                                    module,
                                    stmt_line,
                                    format!(
                                        "IntEnum `{name}` member `{mname}` must have an integer literal value"
                                    ),
                                ));
                            }
                            if enum_kind == EnumKind::Str && is_int {
                                return Err(self.err_at(
                                    module,
                                    stmt_line,
                                    format!(
                                        "StrEnum `{name}` member `{mname}` must have a string literal value"
                                    ),
                                ));
                            }
                            members.push((sanitize_ident(mname), val_str));
                        }
                    }
                    py::Stmt::FunctionDef(f) => {
                        let mname = f.name.as_str();
                        if !mname.starts_with("__") {
                            methods.insert(
                                mname.to_string(),
                                DataclassMethodMeta {
                                    body_idx,
                                    is_property: has_decorator(f, "property"),
                                    is_classmethod: has_decorator(f, "classmethod"),
                                    is_staticmethod: has_decorator(f, "staticmethod"),
                                },
                            );
                        }
                    }
                    _ => {}
                }
            }
            if members.is_empty() {
                return Err(self.err_at(
                    module,
                    class_line,
                    format!("enum `{name}` has no extractable members"),
                ));
            }
            let idx = self.enums.len();
            self.enums.push(EnumDecl {
                name: name.clone(),
                kind: enum_kind,
                members,
                emit_value_fn: false,
                emit_parse_fn: false,
                methods: Vec::new(),
                loc: class_loc,
            });
            self.enum_indices.insert(name.clone(), idx);
            self.enum_meta.insert(
                name.clone(),
                EnumMeta {
                    module: module.to_string(),
                    class_stmt_idx: stmt_idx,
                    methods,
                },
            );
            return Ok(Type::Enum(name));
        }

        let is_dc = is_dataclass(&class_def);
        let is_proto = is_protocol_class(&class_def);
        let is_pydantic = is_pydantic_model(&class_def);
        if is_dc || is_proto || is_pydantic {
            let saved_tps = if type_args.is_empty() {
                self.push_type_params(module, class_def.type_params.as_deref())?
            } else {
                // Methods require a separate binding environment at each call site.
                // Restrict specialization to records whose fields fully describe them.
                let params = class_def
                    .type_params
                    .as_deref()
                    .map(|p| p.type_params.as_slice())
                    .unwrap_or_default();
                if params.len() != type_args.len() {
                    return Err(self.err_at(
                        module,
                        class_line,
                        format!(
                            "class `{name}` expects {} type argument(s), got {}",
                            params.len(),
                            type_args.len()
                        ),
                    ));
                }
                if self.python_mode && is_dc && class_def.arguments.is_none() {
                    self.validate_generic_record(module, &class_def)?;
                } else if !is_dc
                    || class_def.arguments.is_some()
                    || class_def.body.iter().any(|stmt| {
                        !matches!(stmt, py::Stmt::AnnAssign(_) | py::Stmt::Pass(_))
                            && !is_docstring_stmt(stmt)
                    })
                {
                    return Err(self.err_at(
                        module,
                        class_line,
                        format!("specializing `{name}` requires a field-only dataclass without base classes"),
                    ));
                }
                let mut bindings = HashMap::new();
                for (param, arg) in params.iter().zip(&type_args) {
                    let py::TypeParam::TypeVar(tv) = param else {
                        return Err(self.err_at(
                            module,
                            class_line,
                            "variadic dataclass type parameters are unsupported",
                        ));
                    };
                    if let Some(bound) = tv.bound.as_deref()
                        && self.lower_type(module, bound)? != *arg
                    {
                        return Err(self.err_at(
                            module,
                            class_line,
                            "dataclass type arguments must match their declared bounds exactly",
                        ));
                    }
                    bindings.insert(tv.name.as_str().to_string(), arg.clone());
                }
                std::mem::replace(&mut self.type_param_bounds, bindings)
            };
            let saved_cls = self.current_class_name.replace(name.clone());
            // Insert placeholder first to avoid infinite recursion on self-referential types.
            self.dataclass_meta.insert(
                name.clone(),
                DataclassMeta {
                    type_args: type_args.clone(),
                    module: module.to_string(),
                    class_stmt_idx: stmt_idx,
                    fields: Vec::new(),
                    methods: HashMap::new(),
                    class_vars: HashMap::new(),
                },
            );
            let mut fields_meta = Vec::new();
            let mut fields_ir = Vec::new();
            let mut methods = HashMap::new();
            let mut class_vars = HashMap::new();
            for (body_idx, stmt) in class_def.body.iter().enumerate() {
                match stmt {
                    py::Stmt::AnnAssign(a) => {
                        if let py::Expr::Name(f_name) = a.target.as_ref() {
                            let py_name = f_name.id.as_str().to_string();
                            // Skip Pydantic `model_config` annotations/assignments.
                            if is_pydantic && py_name == "model_config" {
                                continue;
                            }
                            // Skip `typing.ClassVar[...]` fields from dataclass constructor params
                            // (matching Python `dataclasses` semantics); record simple constant
                            // values opportunistically for `self.<cv>` reads.
                            if let Some(inner_ann) =
                                self.extract_classvar_inner(module, &a.annotation)?
                            {
                                if let Some(val_ast) = a.value.as_deref() {
                                    let inner_ty =
                                        inner_ann.and_then(|ia| self.lower_type(module, ia).ok());
                                    if let Some(ty) = inner_ty {
                                        if let Some(val_expr) = self
                                            .try_lower_simple_field_default(module, val_ast, &ty)
                                        {
                                            class_vars.insert(py_name, (val_expr, ty));
                                        }
                                    } else if let py::Expr::StringLiteral(sl) = val_ast {
                                        class_vars.insert(
                                            py_name,
                                            (
                                                Expr::StrLit(sl.value.to_str().to_string()),
                                                Type::Str,
                                            ),
                                        );
                                    }
                                }
                                continue;
                            }
                            let ty = self.lower_type(module, &a.annotation)?;
                            let dafny_name = sanitize_ident(&py_name);
                            let (default_expr, init) =
                                extract_dataclass_field_default(a.value.as_deref());
                            let lowered_default = default_expr.as_ref().and_then(|def_ast| {
                                self.try_lower_simple_field_default(module, def_ast, &ty)
                            });
                            fields_meta.push(DataclassFieldMeta {
                                name: dafny_name.clone(),
                                py_name: py_name.clone(),
                                ty: ty.clone(),
                                default_expr,
                                init,
                            });
                            fields_ir.push(DataclassField {
                                name: dafny_name,
                                py_name,
                                ty,
                                default: lowered_default,
                            });
                        }
                    }
                    py::Stmt::FunctionDef(f) => {
                        let mname = f.name.as_str();
                        if is_proto && !is_dc && !is_pydantic && has_decorator(f, "property") {
                            if let Some(ret_ann) = f.returns.as_deref() {
                                let py_name = mname.to_string();
                                let ty = self.lower_type(module, ret_ann)?;
                                let dafny_name = sanitize_ident(&py_name);
                                fields_meta.push(DataclassFieldMeta {
                                    name: dafny_name.clone(),
                                    py_name: py_name.clone(),
                                    ty: ty.clone(),
                                    default_expr: None,
                                    init: true,
                                });
                                fields_ir.push(DataclassField {
                                    name: dafny_name,
                                    py_name,
                                    ty,
                                    default: None,
                                });
                            }
                        } else if !mname.starts_with("__") {
                            let is_property = has_decorator(f, "property");
                            let is_classmethod = has_decorator(f, "classmethod");
                            let is_staticmethod = has_decorator(f, "staticmethod");
                            methods.insert(
                                mname.to_string(),
                                DataclassMethodMeta {
                                    body_idx,
                                    is_property,
                                    is_classmethod,
                                    is_staticmethod,
                                },
                            );
                        }
                    }
                    _ => {}
                }
            }
            // Dafny 4 requires datatype constructor default field values to form a trailing suffix.
            let mut allow_default = true;
            for f in fields_ir.iter_mut().rev() {
                if f.default.is_none() {
                    allow_default = false;
                } else if !allow_default {
                    f.default = None;
                }
            }
            self.type_param_bounds = saved_tps;
            self.current_class_name = saved_cls;
            self.dataclass_meta.insert(
                name.clone(),
                DataclassMeta {
                    type_args,
                    module: module.to_string(),
                    class_stmt_idx: stmt_idx,
                    fields: fields_meta,
                    methods,
                    class_vars,
                },
            );
            let dc_idx = self.dataclasses.len();
            self.dataclasses.push(DataclassDecl {
                name: name.clone(),
                fields: fields_ir,
                methods: Vec::new(),
                loc: class_loc,
            });
            self.dataclass_indices.insert(name.clone(), dc_idx);
            return Ok(Type::Dataclass(name));
        }

        Err(self.err_at(
            module,
            class_line,
            format!(
                "class `{name}` is neither an Enum/StrEnum, Protocol, BaseModel, nor a @dataclass"
            ),
        ))
    }

    /// Lower pure literal / None / empty-collection / enum / timedelta / time dataclass field defaults
    /// without pulling in complex runtime expressions or failing dataclass registration.
    pub(super) fn try_lower_simple_field_default(
        &mut self,
        module: &str,
        expr: &py::Expr,
        ty: &Type,
    ) -> Option<Expr> {
        let is_simple = match expr {
            py::Expr::NoneLiteral(_)
            | py::Expr::BooleanLiteral(_)
            | py::Expr::NumberLiteral(_)
            | py::Expr::StringLiteral(_) => true,
            py::Expr::UnaryOp(u)
                if matches!(u.op, py::UnaryOp::USub | py::UnaryOp::UAdd)
                    && matches!(u.operand.as_ref(), py::Expr::NumberLiteral(_)) =>
            {
                true
            }
            py::Expr::Tuple(t) => t.elts.is_empty(),
            py::Expr::List(l) => l.elts.is_empty(),
            py::Expr::Set(s) => s.elts.is_empty(),
            py::Expr::Dict(d) => d.items.is_empty(),
            py::Expr::Attribute(a) => matches!(a.value.as_ref(), py::Expr::Name(_)),
            py::Expr::Call(c) => {
                if let py::Expr::Name(n) = c.func.as_ref() {
                    let s = n.id.as_str();
                    (matches!(s, "frozenset" | "set" | "list" | "tuple" | "dict")
                        && c.arguments.args.is_empty()
                        && c.arguments.keywords.is_empty())
                        || (matches!(s, "timedelta" | "time")
                            && c.arguments
                                .args
                                .iter()
                                .all(|a| matches!(a, py::Expr::NumberLiteral(_)))
                            && c.arguments
                                .keywords
                                .iter()
                                .all(|k| matches!(k.value, py::Expr::NumberLiteral(_))))
                } else {
                    false
                }
            }
            _ => false,
        };
        if !is_simple {
            return None;
        }
        let empty_env = LocalEnv::default();
        let (e, actual_ty) = self.lower_expr(module, expr, &empty_env, Some(ty)).ok()?;
        self.coerce_expr(e, &actual_ty, ty, 0).ok()
    }

    pub(super) fn ensure_enum_method(
        &mut self,
        enum_name: &str,
        method_py: &str,
    ) -> Result<(String, Vec<FnParamMeta>, Type), VerifyError> {
        let key = (enum_name.to_string(), method_py.to_string());
        if let Some(existing) = self.enum_method_registered.get(&key) {
            return Ok(existing.clone());
        }
        let meta = self
            .enum_meta
            .get(enum_name)
            .ok_or_else(|| VerifyError::new(format!("unknown enum `{enum_name}`")))?
            .clone();
        let method_meta = meta
            .methods
            .get(method_py)
            .ok_or_else(|| {
                VerifyError::new(format!("enum `{enum_name}` has no method `{method_py}`"))
            })?
            .clone();
        let (sig, decl) = self.lower_class_member_method(
            enum_name,
            Type::Enum(enum_name.to_string()),
            &meta.module,
            meta.class_stmt_idx,
            method_py,
            &method_meta,
            true,
        )?;
        let eidx = self.enum_indices[enum_name];
        self.enums[eidx].methods.push(decl);
        Ok(sig)
    }

    pub(super) fn ensure_dataclass_method(
        &mut self,
        dc_name: &str,
        method_py: &str,
    ) -> Result<(String, Vec<FnParamMeta>, Type), VerifyError> {
        let key = (dc_name.to_string(), method_py.to_string());
        if let Some(existing) = self.dataclass_method_registered.get(&key) {
            return Ok(existing.clone());
        }
        let dc_meta = self
            .dataclass_meta
            .get(dc_name)
            .ok_or_else(|| VerifyError::new(format!("unknown dataclass `{dc_name}`")))?
            .clone();
        let method_meta = dc_meta
            .methods
            .get(method_py)
            .ok_or_else(|| {
                VerifyError::new(format!("dataclass `{dc_name}` has no method `{method_py}`"))
            })?
            .clone();
        let saved = if self.python_mode && !dc_meta.type_args.is_empty() {
            let bindings = self.method_bindings(&dc_meta);
            Some(std::mem::replace(&mut self.type_param_bounds, bindings))
        } else {
            None
        };
        let lowered = self.lower_class_member_method(
            dc_name,
            Type::Dataclass(dc_name.to_string()),
            &dc_meta.module,
            dc_meta.class_stmt_idx,
            method_py,
            &method_meta,
            false,
        );
        if let Some(saved) = saved {
            self.type_param_bounds = saved;
        }
        let (sig, decl) = lowered?;
        let dc_idx = self.dataclass_indices[dc_name];
        self.dataclasses[dc_idx].methods.push(decl);
        Ok(sig)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_class_member_method(
        &mut self,
        owner_name: &str,
        owner_ty: Type,
        owner_module: &str,
        class_stmt_idx: usize,
        method_py: &str,
        method_meta: &DataclassMethodMeta,
        is_enum: bool,
    ) -> Result<LoweredClassMethod, VerifyError> {
        let key = (owner_name.to_string(), method_py.to_string());
        let (func, mut fn_spec, mut inline_specs, def_line, fn_end_line) = {
            let pm = self.loader.get(owner_module);
            let py::Stmt::ClassDef(class_def) = &pm.stmts[class_stmt_idx] else {
                unreachable!()
            };
            let py::Stmt::FunctionDef(f) = &class_def.body[method_meta.body_idx] else {
                unreachable!()
            };
            let def_line = pm.line_index.line_of(f.name.range().start().to_usize());
            let fn_spec = pm
                .specs
                .fn_specs
                .get(&def_line)
                .cloned()
                .unwrap_or_default();
            let fn_start = pm.line_index.line_of(f.range().start().to_usize());
            let fn_end = pm.line_index.line_of(f.range().end().to_usize());
            let specs: Vec<InlineSpec> = pm
                .specs
                .inline_specs
                .iter()
                .filter(|s| s.line >= fn_start && s.line <= fn_end)
                .cloned()
                .collect();
            (f.clone(), fn_spec, specs, def_line, fn_end)
        };

        let is_static = method_meta.is_classmethod || method_meta.is_staticmethod;
        // Ergonomics: allow natural Python `self.` in `#@` specs on instance methods.
        if !is_static {
            for r in &mut fn_spec.requires {
                *r = rewrite_self_to_this(r);
            }
            for e in &mut fn_spec.ensures {
                *e = rewrite_self_to_this(e);
            }
            for d in &mut fn_spec.decreases {
                *d = rewrite_self_to_this(d);
            }
            for sp in &mut inline_specs {
                sp.text = rewrite_self_to_this(&sp.text);
            }
        }

        let fn_loc = Some(self.loc_at(owner_module, def_line));
        let mut requires_locs: Vec<Option<SourceLoc>> = fn_spec
            .requires_lines
            .iter()
            .map(|&l| Some(self.loc_at(owner_module, l)))
            .collect();
        let ensures_locs: Vec<Option<SourceLoc>> = fn_spec
            .ensures_lines
            .iter()
            .map(|&l| Some(self.loc_at(owner_module, l)))
            .collect();
        let decreases_locs: Vec<Option<SourceLoc>> = fn_spec
            .decreases_lines
            .iter()
            .map(|&l| Some(self.loc_at(owner_module, l)))
            .collect();

        let saved_cls = self.current_class_name.replace(owner_name.to_string());
        let mut param_metas = Vec::new();
        let mut lit_reqs: Vec<String> = Vec::new();
        let all_params = func
            .parameters
            .posonlyargs
            .iter()
            .chain(func.parameters.args.iter())
            .chain(func.parameters.kwonlyargs.iter());
        for (i, p) in all_params.enumerate() {
            let p_py_name = p.parameter.name.as_str().to_string();
            if i == 0
                && !method_meta.is_staticmethod
                && (p_py_name == "self" || (method_meta.is_classmethod && p_py_name == "cls"))
            {
                continue;
            }
            let ann = p.parameter.annotation.as_deref().ok_or_else(|| {
                self.err_at(
                    owner_module,
                    def_line,
                    format!(
                        "parameter `{p_py_name}` of `{owner_name}.{method_py}` is missing a type annotation"
                    ),
                )
            })?;
            let ty = self.lower_type(owner_module, ann)?;
            let dafny_p = sanitize_ident(&p_py_name);
            if let Some(req) =
                self.extract_literal_domain_precondition(owner_module, ann, &dafny_p)?
            {
                lit_reqs.push(req);
            }
            param_metas.push(FnParamMeta {
                name: dafny_p,
                py_name: p_py_name,
                ty,
                default_expr: p.default.as_deref().cloned(),
            });
        }

        let ret_ann = func.returns.as_deref().ok_or_else(|| {
            self.err_at(
                owner_module,
                def_line,
                format!("method `{owner_name}.{method_py}` is missing a return type annotation"),
            )
        })?;
        let raw_ret_ty = self.lower_type(owner_module, ret_ann)?;
        let param_types: HashMap<String, Type> = param_metas
            .iter()
            .map(|p| (p.py_name.clone(), p.ty.clone()))
            .collect();
        let raises_err = if fn_spec.assume_pure {
            None
        } else {
            self.detect_fn_error_type(owner_module, &func.body, &param_types)?
        };
        let ret_ty = if let Some(ref err_ty) = raises_err {
            let ok_ty = if raw_ret_ty == Type::NoneOnly {
                Type::Unit
            } else {
                raw_ret_ty
            };
            Type::Result(Box::new(ok_ty), Box::new(err_ty.clone()))
        } else if raw_ret_ty == Type::NoneOnly {
            Type::Unit
        } else {
            raw_ret_ty
        };

        let spec_ctx =
            self.build_spec_ctx(&param_metas, &ret_ty, (!is_static).then_some(&owner_ty));
        self.desugar_fn_spec(&mut fn_spec, &spec_ctx);
        lit_reqs.retain(|r| !fn_spec.requires.contains(r));
        if !lit_reqs.is_empty() {
            let n = lit_reqs.len();
            lit_reqs.extend(fn_spec.requires);
            fn_spec.requires = lit_reqs;
            let mut new_locs: Vec<Option<SourceLoc>> = vec![fn_loc.clone(); n];
            new_locs.extend(requires_locs);
            requires_locs = new_locs;
        }

        let dafny_method_name = sanitize_ident(method_py);

        // Register early to guard against recursive calls.
        let sig = (
            dafny_method_name.clone(),
            param_metas.clone(),
            ret_ty.clone(),
        );
        if is_enum {
            self.enum_method_registered.insert(key.clone(), sig.clone());
        } else {
            self.dataclass_method_registered
                .insert(key.clone(), sig.clone());
        }

        let params = self.lower_params(owner_module, &param_metas)?;

        // Check whether the method body requires imperative lowering (including transitive
        // calls to imperative functions, classmethods, or instance methods).
        let mut is_method_body = stmts_have_imperative_construct(&func.body);
        if !is_method_body && !fn_spec.assume_pure {
            let mut vis = HashSet::new();
            vis.insert((
                owner_module.to_string(),
                format!("{class_stmt_idx}::{method_py}"),
            ));
            is_method_body = self.compute_body_calls_method(
                owner_module,
                &func,
                Some((owner_module, class_stmt_idx)),
                &mut vis,
            )?;
        }

        if is_enum {
            self.enum_method_is_method
                .insert(key.clone(), is_method_body && !fn_spec.assume_pure);
        } else {
            self.dataclass_method_is_method
                .insert(key.clone(), is_method_body && !fn_spec.assume_pure);
        }

        // P0 soundness rule: NEVER auto-stub a method/property marked `#@ verify`,
        // seeded as a verification target, or carrying `#@ ensures`/`#@ requires`
        // unless explicitly annotated with `#@ assume_pure`.
        let must_lower = !fn_spec.assume_pure
            && (fn_spec.verify
                || !fn_spec.ensures.is_empty()
                || !fn_spec.requires.is_empty()
                || self.seeded_verify_methods.contains(&key));

        let decl = if fn_spec.assume_pure
            || (method_meta.is_property
                && !must_lower
                && self.property_has_unsupported_body(owner_module, &func.body)?)
        {
            let (requires, requires_locs, ensures, ensures_locs, decreases, decreases_locs) =
                if fn_spec.assume_pure {
                    (
                        fn_spec.requires,
                        requires_locs,
                        fn_spec.ensures,
                        ensures_locs,
                        fn_spec.decreases,
                        decreases_locs,
                    )
                } else {
                    self.record_auto_axiom(format!("{owner_name}.{dafny_method_name}"));
                    (
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                    )
                };
            FunctionDecl {
                name: dafny_method_name,
                params,
                ret_ty,
                requires,
                requires_locs,
                ensures,
                ensures_locs,
                decreases,
                decreases_locs,
                assume_pure: true,
                is_method: false,
                is_static,
                body: None,
                loc: fn_loc,
            }
        } else {
            let exec_stmts: Vec<&py::Stmt> = func
                .body
                .iter()
                .enumerate()
                .filter(|(i, s)| !(*i == 0 && is_docstring_stmt(s)))
                .map(|(_, s)| s)
                .collect();
            let prev_fn = std::mem::replace(
                &mut self.current_fn_name,
                format!("{owner_name}_{method_py}"),
            );
            if is_method_body {
                let mut env = LocalEnv::default();
                if method_meta.is_classmethod {
                    env.current_cls = Some(owner_name.to_string());
                } else if !method_meta.is_staticmethod {
                    env.current_self = Some(owner_ty);
                }
                for p in &param_metas {
                    env.insert_method_var(p.py_name.clone(), p.name.clone(), p.ty.clone());
                }
                let mut stmts = self
                    .lower_method_stmts(
                        owner_module,
                        &exec_stmts,
                        &mut env,
                        &ret_ty,
                        &inline_specs,
                        0,
                        fn_end_line,
                        false,
                    )
                    .map_err(|e| self.enrich_err(owner_module, e))?;
                if matches!(&ret_ty, Type::Result(ok, _) if **ok == Type::Unit)
                    && !matches!(
                        stmts.last(),
                        Some(Stmt::Return(_) | Stmt::ReturnMethodCall { .. })
                    )
                {
                    stmts.push(Stmt::Return(Expr::Ok(Box::new(Expr::UnitLit))));
                }
                self.current_fn_name = prev_fn;
                FunctionDecl {
                    name: dafny_method_name,
                    params,
                    ret_ty,
                    requires: fn_spec.requires,
                    requires_locs,
                    ensures: fn_spec.ensures,
                    ensures_locs,
                    decreases: fn_spec.decreases,
                    decreases_locs,
                    assume_pure: false,
                    is_method: true,
                    is_static,
                    body: Some(FnBody::Stmts(stmts)),
                    loc: fn_loc,
                }
            } else {
                let mut env = LocalEnv::default();
                if method_meta.is_classmethod {
                    env.current_cls = Some(owner_name.to_string());
                } else if !method_meta.is_staticmethod {
                    env.current_self = Some(owner_ty);
                }
                for p in &param_metas {
                    env.insert(p.py_name.clone(), p.name.clone(), p.ty.clone());
                }
                let inline_asserts: Vec<(usize, String)> = inline_specs
                    .iter()
                    .filter(|s| s.kind == InlineSpecKind::Assert)
                    .map(|s| (s.line, s.text.clone()))
                    .collect();
                let body_res =
                    self.lower_stmts(owner_module, &exec_stmts, &env, &ret_ty, &inline_asserts, 0);
                self.current_fn_name = prev_fn;

                match body_res {
                    Ok(body_expr) => FunctionDecl {
                        name: dafny_method_name,
                        params,
                        ret_ty,
                        requires: fn_spec.requires,
                        requires_locs,
                        ensures: fn_spec.ensures,
                        ensures_locs,
                        decreases: fn_spec.decreases,
                        decreases_locs,
                        assume_pure: false,
                        is_method: false,
                        is_static,
                        body: Some(FnBody::Expr(body_expr)),
                        loc: fn_loc,
                    },
                    Err(_) if method_meta.is_property && !must_lower => {
                        self.record_auto_axiom(format!("{owner_name}.{dafny_method_name}"));
                        FunctionDecl {
                            name: dafny_method_name,
                            params,
                            ret_ty,
                            requires: Vec::new(),
                            requires_locs: Vec::new(),
                            ensures: Vec::new(),
                            ensures_locs: Vec::new(),
                            decreases: Vec::new(),
                            decreases_locs: Vec::new(),
                            assume_pure: true,
                            is_method: false,
                            is_static,
                            body: None,
                            loc: fn_loc,
                        }
                    }
                    Err(e) => {
                        let enriched = self.enrich_err(owner_module, e);
                        self.current_class_name = saved_cls;
                        return Err(enriched);
                    }
                }
            }
        };

        self.current_class_name = saved_cls;
        Ok((sig, decl))
    }

    /// If only some variants support an accessor, its callers must prove
    /// membership in that subset. No assumption is made at the Python boundary.
    fn accessor_precondition(variants: &[String], total: usize) -> Vec<String> {
        if variants.len() == total {
            return Vec::new();
        }
        vec![
            variants
                .iter()
                .map(|name| format!("this.{name}?"))
                .collect::<Vec<_>>()
                .join(" || "),
        ]
    }

    /// Generate a pure member function on a union of dataclasses for a common field
    /// (e.g. `draft.mailbox_email`, `draft.gmail_thread_id`, `draft.id`, `draft.created_at`
    /// on `EmailDraft | UserDraft`), lifting `T` to `Option<T>` when some variants are optional.
    pub(super) fn try_ensure_union_field(
        &mut self,
        union_name: &str,
        field_py: &str,
    ) -> Result<Option<(String, Type)>, VerifyError> {
        let key = (union_name.to_string(), field_py.to_string());
        if let Some(existing) = self.union_method_registered.get(&key) {
            return Ok(Some(existing.clone()));
        }

        let Some(&uidx) = self.union_indices.get(union_name) else {
            return Ok(None);
        };
        let member_types = self.unions[uidx].member_types.clone();

        let mut variant_fields: Vec<(String, String, Type)> = Vec::new();
        let mut unified_ty: Option<Type> = None;

        for mty in &member_types {
            let Type::Dataclass(dc_name) = mty else {
                return Ok(None);
            };
            let Some(dc_meta) = self.dataclass_meta.get(dc_name) else {
                return Ok(None);
            };
            let Some(fmeta) = dc_meta.fields.iter().find(|f| f.py_name == field_py) else {
                if self.python_mode {
                    continue;
                }
                return Ok(None);
            };
            let fty = fmeta.ty.clone();
            unified_ty = match unified_ty {
                None => Some(fty.clone()),
                Some(prev) => match unify_optional_types(&prev, &fty) {
                    Some(u) => Some(u),
                    None => return Ok(None),
                },
            };
            variant_fields.push((dc_name.clone(), fmeta.name.clone(), fty));
        }

        let Some(ret_ty) = unified_ty else {
            return Ok(None);
        };
        let dafny_method = sanitize_ident(field_py);
        let supported = variant_fields
            .iter()
            .map(|(name, _, _)| name.clone())
            .collect::<Vec<_>>();
        let requires = Self::accessor_precondition(&supported, member_types.len());

        let mut chain: Option<Expr> = None;
        for (dc_name, dafny_field, fty) in variant_fields.into_iter().rev() {
            let unwrapped = Expr::UnionUnwrap {
                target: Box::new(Expr::This),
                union_name: union_name.to_string(),
                ctor_name: dc_name.clone(),
                field_name: String::new(),
                is_merged: false,
            };
            let access = Expr::FieldAccess {
                target: Box::new(unwrapped),
                field: dafny_field,
            };
            let coerced = self.coerce_expr(access, &fty, &ret_ty, 0)?;
            chain = Some(match chain {
                None => coerced,
                Some(else_br) => Expr::If {
                    cond: Box::new(Expr::UnionVariantTest {
                        target: Box::new(Expr::This),
                        union_name: union_name.to_string(),
                        ctor_name: dc_name,
                    }),
                    then_br: Box::new(coerced),
                    else_br: Box::new(else_br),
                },
            });
        }

        let decl = FunctionDecl {
            name: dafny_method.clone(),
            params: Vec::new(),
            ret_ty: ret_ty.clone(),
            requires,
            requires_locs: Vec::new(),
            ensures: Vec::new(),
            ensures_locs: Vec::new(),
            decreases: Vec::new(),
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: chain.map(FnBody::Expr),
            loc: None,
        };
        self.union_methods
            .entry(union_name.to_string())
            .or_default()
            .push(decl);
        self.union_method_registered
            .insert(key, (dafny_method.clone(), ret_ty.clone()));
        Ok(Some((dafny_method, ret_ty)))
    }

    pub(super) fn try_ensure_union_property(
        &mut self,
        union_name: &str,
        prop_py: &str,
    ) -> Result<Option<(String, Type)>, VerifyError> {
        let key = (union_name.to_string(), prop_py.to_string());
        if let Some(existing) = self.union_method_registered.get(&key) {
            return Ok(Some(existing.clone()));
        }

        let Some(&uidx) = self.union_indices.get(union_name) else {
            return Ok(None);
        };
        let member_types = self.unions[uidx].member_types.clone();

        let mut supported = Vec::new();
        // Track the dataclasses with `@property def prop_py(self) -> R`.
        let mut common_ret_ty: Option<Type> = None;
        let mut any_assume_pure_or_unsupported = false;

        for mty in &member_types {
            let Type::Dataclass(dc_name) = mty else {
                return Ok(None);
            };
            let Some(dc_meta) = self.dataclass_meta.get(dc_name).cloned() else {
                return Ok(None);
            };
            let Some(method_meta) = dc_meta.methods.get(prop_py).cloned() else {
                if self.python_mode {
                    continue;
                }
                return Ok(None);
            };
            supported.push(dc_name.clone());
            if !method_meta.is_property {
                return Ok(None);
            }
            let (func, fn_spec) = {
                let pm = self.loader.get(&dc_meta.module);
                let py::Stmt::ClassDef(class_def) = &pm.stmts[dc_meta.class_stmt_idx] else {
                    unreachable!()
                };
                let py::Stmt::FunctionDef(f) = &class_def.body[method_meta.body_idx] else {
                    unreachable!()
                };
                let def_line = pm.line_index.line_of(f.name.range().start().to_usize());
                let spec = pm
                    .specs
                    .fn_specs
                    .get(&def_line)
                    .cloned()
                    .unwrap_or_default();
                (f.clone(), spec)
            };
            let Some(ret_ann) = func.returns.as_deref() else {
                return Ok(None);
            };
            let ret_ty = self.lower_type(&dc_meta.module, ret_ann)?;
            if let Some(ref prev) = common_ret_ty {
                if prev != &ret_ty {
                    return Ok(None);
                }
            } else {
                common_ret_ty = Some(ret_ty);
            }
            let variant_must_lower = !fn_spec.assume_pure
                && (fn_spec.verify
                    || !fn_spec.ensures.is_empty()
                    || !fn_spec.requires.is_empty()
                    || self
                        .seeded_verify_methods
                        .contains(&(dc_name.clone(), prop_py.to_string())));
            if fn_spec.assume_pure
                || (!variant_must_lower
                    && self.property_has_unsupported_body(&dc_meta.module, &func.body)?)
            {
                any_assume_pure_or_unsupported = true;
            }
        }

        let Some(ret_ty) = common_ret_ty else {
            return Ok(None);
        };
        let dafny_prop = sanitize_ident(prop_py);

        // Emit `{:axiom}` member function on the union datatype when any variant is
        // `#@ assume_pure` or delegates to unsupported crypto/json helpers.
        let decl = if any_assume_pure_or_unsupported {
            FunctionDecl {
                name: dafny_prop.clone(),
                params: Vec::new(),
                ret_ty: ret_ty.clone(),
                requires: Vec::new(),
                requires_locs: Vec::new(),
                ensures: Vec::new(),
                ensures_locs: Vec::new(),
                decreases: Vec::new(),
                decreases_locs: Vec::new(),
                assume_pure: true,
                is_method: false,
                is_static: false,
                body: None,
                loc: None,
            }
        } else {
            // Pure dispatch across each variant's property.
            let mut chain: Option<Expr> = None;
            for dc_name in supported.iter().rev() {
                let (m_dafny, _, _) = self.ensure_dataclass_method(dc_name, prop_py)?;
                let unwrapped = Expr::UnionUnwrap {
                    target: Box::new(Expr::This),
                    union_name: union_name.to_string(),
                    ctor_name: dc_name.clone(),
                    field_name: String::new(),
                    is_merged: false,
                };
                let call = Expr::MethodCall {
                    target: Box::new(unwrapped),
                    method: m_dafny,
                    args: Vec::new(),
                };
                chain = Some(match chain {
                    None => call,
                    Some(else_br) => Expr::If {
                        cond: Box::new(Expr::UnionVariantTest {
                            target: Box::new(Expr::This),
                            union_name: union_name.to_string(),
                            ctor_name: dc_name.clone(),
                        }),
                        then_br: Box::new(call),
                        else_br: Box::new(else_br),
                    },
                });
            }
            FunctionDecl {
                name: dafny_prop.clone(),
                params: Vec::new(),
                ret_ty: ret_ty.clone(),
                requires: Self::accessor_precondition(&supported, member_types.len()),
                requires_locs: Vec::new(),
                ensures: Vec::new(),
                ensures_locs: Vec::new(),
                decreases: Vec::new(),
                decreases_locs: Vec::new(),
                assume_pure: false,
                is_method: false,
                is_static: false,
                body: chain.map(FnBody::Expr),
                loc: None,
            }
        };

        self.union_methods
            .entry(union_name.to_string())
            .or_default()
            .push(decl);
        self.union_method_registered
            .insert(key, (dafny_prop.clone(), ret_ty.clone()));
        Ok(Some((dafny_prop, ret_ty)))
    }

    /// Detect if a `@property` body (or its immediate helper callee) uses unsupported
    /// stdlib/runtime constructs like `json`, `hashlib`, `asdict`, `base64`, `re`, f-strings, etc.
    pub(super) fn property_has_unsupported_body(
        &mut self,
        module: &str,
        body: &[py::Stmt],
    ) -> Result<bool, VerifyError> {
        if stmts_use_unsupported_runtime(body, &self.loader.get(module).module_imports) {
            return Ok(true);
        }
        let mut callees = Vec::new();
        collect_direct_callees_in_stmts(body, &mut callees);
        for callee in callees {
            if let Some(ResolvedSymbol::Function {
                module: def_mod,
                stmt_idx,
            }) = self.loader.resolve_symbol(module, &callee)?
            {
                let pm = self.loader.get(&def_mod);
                if let py::Stmt::FunctionDef(f) = &pm.stmts[stmt_idx] {
                    let def_line = pm.line_index.line_of(f.name.range().start().to_usize());
                    if pm
                        .specs
                        .fn_specs
                        .get(&def_line)
                        .is_some_and(|s| s.assume_pure)
                        || stmts_use_unsupported_runtime(&f.body, &pm.module_imports)
                    {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    pub(super) fn register_constant(
        &mut self,
        module: &str,
        py_name: &str,
        stmt_idx: usize,
    ) -> Result<(String, Type), VerifyError> {
        let dafny_name = sanitize_ident(py_name);
        let key = (module.to_string(), py_name.to_string());
        if self.const_registered.contains(&key) {
            let ty = self.const_types[&dafny_name].clone();
            return Ok((dafny_name, ty));
        }

        let (ann_expr, val_expr, const_line) = {
            let pm = self.loader.get(module);
            let stmt = &pm.stmts[stmt_idx];
            let line = pm.line_index.line_of(stmt.range().start().to_usize());
            match stmt {
                py::Stmt::Assign(a) => (None, a.value.as_ref().clone(), line),
                py::Stmt::AnnAssign(a) => (
                    Some(a.annotation.as_ref().clone()),
                    a.value.as_deref().unwrap().clone(),
                    line,
                ),
                _ => unreachable!(),
            }
        };
        let const_loc = Some(self.loc_at(module, const_line));

        let expected = match ann_expr {
            Some(ref ann) => Some(self.lower_type(module, ann)?),
            None => None,
        };
        let empty_env = LocalEnv::default();
        let (ir_val, inferred_ty) = self
            .lower_expr(module, &val_expr, &empty_env, expected.as_ref())
            .map_err(|e| self.enrich_err(module, e))?;
        // Promote unannotated homogeneous constant tuples of length >= 3 (e.g., `ACTIVE_DEAL_STAGES = (DealStage.A, ...)`)
        // to `seq<T>` so both Python bodies and `#@ ensures` specs can use `x in CONST`.
        let (ir_val, inferred_ty) = if expected.is_none()
            && let (Expr::TupleLit(elts), Type::Tuple(etys)) = (&ir_val, &inferred_ty)
            && etys.len() >= 3
            && etys.iter().all(|t| t == &etys[0])
        {
            (
                Expr::SeqLit(elts.clone()),
                Type::Seq(Box::new(etys[0].clone())),
            )
        } else {
            (ir_val, inferred_ty)
        };
        let final_ty = match expected {
            Some(exp) => exp,
            None => inferred_ty.clone(),
        };
        let ir_val = self.coerce_expr(ir_val, &inferred_ty, &final_ty, 0)?;

        self.const_registered.insert(key);
        self.const_types
            .insert(dafny_name.clone(), final_ty.clone());

        // When a constant map is keyed by EVERY member of an Enum (e.g., `_ALLOWED_STATUS_TRANSITIONS`),
        // emit a total `match` function `name(k: Enum): V` instead of a Dafny `const map` so Dafny
        // never demands domain-membership proofs on indexing (`m[k]`) in code or `#@ ensures` specs.
        if let (Expr::MapLit(pairs), Type::Map(k_ty, v_ty)) = (&ir_val, &final_ty)
            && let Type::Enum(enum_name) = k_ty.as_ref()
            && let Some(&eidx) = self.enum_indices.get(enum_name)
        {
            let enum_members: Vec<String> = self.enums[eidx]
                .members
                .iter()
                .map(|(m, _)| m.clone())
                .collect();
            let mut variant_map: HashMap<String, Expr> = HashMap::new();
            let mut all_variant_keys = true;
            for (k_e, v_e) in pairs {
                if let Expr::EnumLit {
                    enum_name: ke,
                    member,
                } = k_e
                    && ke == enum_name
                {
                    variant_map.insert(member.clone(), v_e.clone());
                } else {
                    all_variant_keys = false;
                    break;
                }
            }
            if all_variant_keys
                && variant_map.len() == enum_members.len()
                && enum_members.iter().all(|m| variant_map.contains_key(m))
            {
                let arms = enum_members
                    .iter()
                    .map(|m| {
                        (
                            MatchPattern::Ctor(m.clone()),
                            variant_map.remove(m).unwrap(),
                        )
                    })
                    .collect();
                let fn_decl = FunctionDecl {
                    name: dafny_name.clone(),
                    params: vec![Param {
                        name: "key".into(),
                        py_name: "key".into(),
                        ty: (**k_ty).clone(),
                        default: None,
                    }],
                    ret_ty: (**v_ty).clone(),
                    requires: Vec::new(),
                    requires_locs: Vec::new(),
                    ensures: Vec::new(),
                    ensures_locs: Vec::new(),
                    decreases: Vec::new(),
                    decreases_locs: Vec::new(),
                    assume_pure: false,
                    is_method: false,
                    is_static: false,
                    body: Some(FnBody::Expr(Expr::Match {
                        scrutinee: Box::new(Expr::Var("key".into())),
                        arms,
                    })),
                    loc: const_loc.clone(),
                };
                self.helper_functions.push(fn_decl);
                self.total_enum_maps
                    .insert(dafny_name.clone(), (enum_name.clone(), (**v_ty).clone()));
                return Ok((dafny_name, final_ty));
            }
        }

        self.constants.push(ConstDecl {
            name: dafny_name.clone(),
            ty: final_ty.clone(),
            value: ir_val,
            loc: const_loc,
        });
        Ok((dafny_name, final_ty))
    }
}

/// A closed, total expression subset for post-init guards. Only read data
/// fields on the already constructed record, never methods or properties.
struct GuardContext<'a> {
    meta: &'a DataclassMeta,
    module: &'a ParsedModule,
    record: &'a str,
}

impl GuardContext<'_> {
    fn field(&self, expr: &py::Expr) -> Option<(String, &Type)> {
        let py::Expr::Attribute(a) = expr else {
            return None;
        };
        if !matches!(a.value.as_ref(), py::Expr::Name(n) if n.id.as_str() == "self")
            || self.meta.methods.contains_key(a.attr.as_str())
        {
            return None;
        }
        let field = self
            .meta
            .fields
            .iter()
            .find(|f| f.py_name == a.attr.as_str())?;
        Some((format!("{}.{}", self.record, field.name), &field.ty))
    }

    fn length(&self, expr: &py::Expr) -> Option<String> {
        let (name, ty) = self.field(expr)?;
        match ty {
            Type::Str | Type::Seq(_) | Type::Set(_) | Type::Map(_, _) => Some(format!("|{name}|")),
            _ => None,
        }
    }

    fn integer(&self, expr: &py::Expr) -> Option<String> {
        match expr {
            py::Expr::Attribute(_) => {
                let (name, ty) = self.field(expr)?;
                (*ty == Type::Int).then_some(name)
            }
            py::Expr::NumberLiteral(n) => match &n.value {
                py::Number::Int(i) => Some(i.to_string()),
                _ => None,
            },
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::USub => {
                Some(format!("(-{})", self.integer(&u.operand)?))
            }
            py::Expr::BinOp(b) => {
                let op = match b.op {
                    py::Operator::Add => "+",
                    py::Operator::Sub => "-",
                    _ => return None,
                };
                Some(format!(
                    "({} {op} {})",
                    self.integer(&b.left)?,
                    self.integer(&b.right)?
                ))
            }
            py::Expr::Call(call)
                if matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "len")
                    && call.arguments.keywords.is_empty()
                    && self.module.require_unique("len").is_ok()
                    && !self.module.functions.contains_key("len")
                    && !self.module.classes.contains_key("len")
                    && !self.module.constants.contains_key("len")
                    && !self.module.type_aliases.contains_key("len")
                    && !self.module.imports.contains_key("len")
                    && !self.module.module_imports.contains_key("len") =>
            {
                let [arg] = call.arguments.args.as_ref() else {
                    return None;
                };
                self.length(arg)
            }
            _ => None,
        }
    }

    fn test(&self, expr: &py::Expr) -> Option<String> {
        match expr {
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => {
                Some(format!("!({})", self.test(&u.operand)?))
            }
            py::Expr::BoolOp(b) => {
                let join = match b.op {
                    py::BoolOp::And => " && ",
                    py::BoolOp::Or => " || ",
                };
                let clauses = b
                    .values
                    .iter()
                    .map(|v| self.test(v))
                    .collect::<Option<Vec<_>>>()?;
                Some(format!("({})", clauses.join(join)))
            }
            py::Expr::Attribute(_) => {
                let (name, ty) = self.field(expr)?;
                match ty {
                    Type::Bool => Some(name),
                    Type::Int => Some(format!("({name} != 0)")),
                    _ => Some(format!("({} > 0)", self.length(expr)?)),
                }
            }
            py::Expr::Compare(test) => {
                let mut clauses = Vec::new();
                for (pair, op) in test.operands.windows(2).zip(&test.ops) {
                    let left = self.integer(&pair[0])?;
                    let right = self.integer(&pair[1])?;
                    let op = match op {
                        py::CmpOp::Lt => "<",
                        py::CmpOp::LtE => "<=",
                        py::CmpOp::Gt => ">",
                        py::CmpOp::GtE => ">=",
                        py::CmpOp::Eq => "==",
                        py::CmpOp::NotEq => "!=",
                        _ => return None,
                    };
                    clauses.push(format!("{left} {op} {right}"));
                }
                Some(format!("({})", clauses.join(" && ")))
            }
            _ => None,
        }
    }
}

fn constructor_guards(hook: &py::StmtFunctionDef, ctx: GuardContext<'_>) -> Option<String> {
    let params = &hook.parameters;
    let [param] = params.args.as_slice() else {
        return None;
    };
    if hook.is_async
        || !hook.decorator_list.is_empty()
        || param.parameter.name.as_str() != "self"
        || !params.posonlyargs.is_empty()
        || !params.kwonlyargs.is_empty()
        || params.vararg.is_some()
        || params.kwarg.is_some()
    {
        return None;
    }
    let mut guards = Vec::new();
    for stmt in &hook.body {
        match stmt {
            py::Stmt::Assert(a)
                if a.msg
                    .as_deref()
                    .is_none_or(|m| matches!(m, py::Expr::StringLiteral(_))) =>
            {
                guards.push(ctx.test(&a.test)?);
            }
            py::Stmt::If(branch) if branch.elif_else_clauses.is_empty() => {
                let [py::Stmt::Raise(raise)] = branch.body.as_ref() else {
                    return None;
                };
                let py::Expr::Call(call) = raise.exc.as_deref()? else {
                    return None;
                };
                if raise.cause.is_some()
                    || !matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "ValueError")
                    || !call.arguments.keywords.is_empty()
                    || !matches!(
                        call.arguments.args.as_ref(),
                        [] | [py::Expr::StringLiteral(_)]
                    )
                {
                    return None;
                }
                guards.push(format!("!({})", ctx.test(&branch.test)?));
            }
            _ if is_docstring_stmt(stmt) => (),
            _ => return None,
        }
    }
    (!guards.is_empty()).then(|| guards.join(" && "))
}

impl Lowerer {
    /// Check the completed record once. Replacement calls also run __post_init__,
    /// including when the guarded field comes from the original instance.
    pub(super) fn checked_construction(
        &self,
        module: &str,
        line: usize,
        env: &LocalEnv,
        meta: &DataclassMeta,
        value: Expr,
    ) -> Result<Expr, VerifyError> {
        if !self.python_mode {
            return Ok(value);
        }
        let unsupported = |what: &str| {
            self.err_at(
                module,
                line,
                format!("unsupported Python dataclass construction: {what}"),
            )
        };
        let Some(py::Stmt::ClassDef(class)) = self
            .loader
            .modules
            .get(&meta.module)
            .and_then(|pm| pm.stmts.get(meta.class_stmt_idx))
        else {
            return Err(unsupported("missing class definition"));
        };
        if !is_dataclass(class) || class.decorator_list.len() != 1 || class.arguments.is_some() {
            return Err(unsupported(
                "expected a dataclass without base classes or extra decorators",
            ));
        }
        let disabled = match &class.decorator_list[0].expression {
            py::Expr::Call(dec) => dec.arguments.keywords.iter().any(|kw| {
                kw.arg.is_none()
                    || kw.arg.as_deref() == Some("init")
                        && !matches!(&kw.value, py::Expr::BooleanLiteral(b) if b.value)
            }),
            _ => false,
        };
        if disabled || meta.fields.iter().any(|field| !field.init) {
            return Err(unsupported("custom or disabled __init__"));
        }
        let name = self.fresh_local_name(env, "post_init_value");
        let mut guard = None;
        for stmt in &class.body {
            match stmt {
                py::Stmt::FunctionDef(f) if f.name.as_str() == "__post_init__" && guard.is_none() => {
                    guard = Some(constructor_guards(f, GuardContext { meta, module: self.loader.get(&meta.module), record: &name })
                        .ok_or_else(|| unsupported("unrecognized __post_init__ guard"))?);
                }
                py::Stmt::FunctionDef(f)
                    if matches!(f.name.as_str(), "__init__" | "__post_init__" | "__new__" | "__setattr__" | "__getattribute__") =>
                {
                    return Err(unsupported(f.name.as_str()));
                }
                py::Stmt::FunctionDef(_) | py::Stmt::Pass(_) => (),
                py::Stmt::AnnAssign(a) if matches!(a.target.as_ref(), py::Expr::Name(n) if !n.id.as_str().starts_with("__")) => (),
                py::Stmt::Assign(a) if a.targets.iter().all(|target| matches!(target, py::Expr::Name(n) if !n.id.as_str().starts_with("__"))) => (),
                _ if is_docstring_stmt(stmt) => (),
                _ => return Err(unsupported("dynamic class body or assigned hook")),
            }
        }
        let Some(guard) = guard else {
            return Ok(value);
        };
        Ok(Expr::Let {
            var: name.clone(),
            val: Box::new(value),
            body: Box::new(Expr::Assert {
                expr: guard,
                loc: Some(self.loc_at(module, line)),
                body: Box::new(Expr::Var(name)),
            }),
        })
    }
}
