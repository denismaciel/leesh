//! Call lowering, builtins, stdlib constructors, `isinstance` narrowing, and f-strings.

use super::*;

#[path = "hashlib.rs"]
mod hashlib;
#[path = "literal_args.rs"]
mod literal_args;
#[path = "range.rs"]
mod range;
#[path = "search.rs"]
mod search;
#[path = "utf16.rs"]
mod utf16;

impl Lowerer {
    // -------------------------------------------------------------------------
    // Call lowering
    // -------------------------------------------------------------------------

    pub(super) fn lower_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        expected_ty: Option<&Type>,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode
            && let Some(kind) = runtime::collection(self.loader.get(module), &call.func)
        {
            let id = call.func.as_name_expr().unwrap().id.as_str();
            self.check_helper_name(module, id, call.func.range())?;
            if env.vars.contains_key(id)
                || call.arguments.args.len() != 1
                || !call.arguments.keywords.is_empty()
            {
                return Err(self.err_at(
                    module,
                    line,
                    "expected an unshadowed collection constructor with one input",
                ));
            }
            let (e, t) =
                self.lower_bound_value(module, &call.arguments.args[0], env, expected_ty, None)?;
            if kind == "FrozenMap" && matches!(t, Type::Map(..)) {
                return Ok((e, t));
            }
            let (e, t) = self.coerce_tuple_to_seq_if_unifiable(e, t, line)?;
            let Type::Seq(inner) = &t else {
                return Err(self.err_at(module, line, "unsupported leesh_core collection source"));
            };
            let var = self.fresh_local_name(env, "snapshot");
            let check = runtime::sequence_check(kind, inner, &var)?;
            return Ok((
                Expr::Let {
                    var: var.clone(),
                    val: Box::new(e),
                    body: Box::new(Expr::Assert {
                        expr: check,
                        loc: Some(self.loc_at(module, line)),
                        body: Box::new(Expr::Var(var)),
                    }),
                },
                t,
            ));
        }
        if self.python_mode
            && ["to_enum", "from_enum"].iter().any(|name| {
                self.loader
                    .get(module)
                    .imported_call(&call.func, env, "finilei.interop", name)
            })
        {
            return self.finilei_enum(module, call, env, line);
        }
        if self.python_mode
            && let Some(result) = self.parser_call(module, call, env, line)?
        {
            return Ok(result);
        }
        if self.python_mode
            && let Some(result) = self.choice_call(module, call, env, line)?
        {
            return Ok(result);
        }
        if self.python_mode
            && let Some(result) = self.literal_args(module, call, env)?
        {
            return Ok(result);
        }
        if self.python_mode
            && let Some(result) = self.sha256_hex(module, call, env, line)?
        {
            return Ok(result);
        }
        if self.python_mode
            && let Some(result) = self.regex_value(module, call, env)?
        {
            return Ok(result);
        }
        if self.python_mode {
            let pm = self.loader.get(module);
            let normalize = pm.imported_call(&call.func, env, "unicodedata", "normalize");
            if normalize || pm.imported_call(&call.func, env, "unicodedata", "combining") {
                let bad = || {
                    VerifyError::new(format!(
                        "line {line}: expected combining(character) or normalize with a literal NFC, NFD, NFKC or NFKD form"
                    ))
                };
                let name = match call.func.as_ref() {
                    py::Expr::Name(n) => n,
                    py::Expr::Attribute(a) => a.value.as_name_expr().ok_or_else(bad)?,
                    _ => return Err(bad()),
                };
                pm.require_unique(name.id.as_str())?;
                if !call.arguments.keywords.is_empty() {
                    return Err(bad());
                }
                let (callee, compose, text) = match call.arguments.args.as_ref() {
                    [text] if !normalize => ("Py'Combining", false, text),
                    [py::Expr::StringLiteral(form), text] if normalize => match form.value.to_str()
                    {
                        "NFC" => ("Py'Nfd", true, text),
                        "NFD" => ("Py'Nfd", false, text),
                        "NFKC" => ("Py'Nfkd", true, text),
                        "NFKD" => ("Py'Nfkd", false, text),
                        _ => return Err(bad()),
                    },
                    _ => return Err(bad()),
                };
                let (value, ty) = self.lower_expr(module, text, env, Some(&Type::Str))?;
                let value = self.coerce_expr(value, &ty, &Type::Str, line)?;
                let result = Expr::Call {
                    callee: callee.into(),
                    args: vec![value],
                };
                return Ok(if compose {
                    (
                        Expr::Call {
                            callee: "Py'Compose".into(),
                            args: vec![result],
                        },
                        Type::Str,
                    )
                } else {
                    (result, if normalize { Type::Str } else { Type::Int })
                });
            }
            let escape = pm.imported_call(&call.func, env, "html", "escape");
            let lines = matches!(call.func.as_ref(), py::Expr::Attribute(a) if a.attr.as_str() == "splitlines");
            if escape || lines {
                let bad =
                    || VerifyError::new(format!("line {line}: unsupported string call arguments"));
                let (text, rest, flag) = if escape {
                    let name = match call.func.as_ref() {
                        py::Expr::Name(n) => n,
                        py::Expr::Attribute(a) => a.value.as_name_expr().ok_or_else(bad)?,
                        _ => return Err(bad()),
                    };
                    pm.require_unique(name.id.as_str())?;
                    let (first, rest) = call.arguments.args.split_first().ok_or_else(bad)?;
                    (first, rest, "quote")
                } else {
                    (
                        &*call.func.as_attribute_expr().unwrap().value,
                        call.arguments.args.as_ref(),
                        "keepends",
                    )
                };
                let (value, ty) = self.lower_expr(module, text, env, Some(&Type::Str))?;
                let value = self.coerce_expr(value, &ty, &Type::Str, line)?;
                let option = match (rest, call.arguments.keywords.as_ref()) {
                    ([], []) => None,
                    ([arg], []) => Some(arg),
                    ([], [kw]) if kw.arg.as_ref().is_some_and(|id| id.as_str() == flag) => {
                        Some(&kw.value)
                    }
                    _ => return Err(bad()),
                };
                let enabled = if let Some(arg) = option {
                    let (v, ty) = self.lower_expr(module, arg, env, Some(&Type::Bool))?;
                    self.coerce_expr(v, &ty, &Type::Bool, line)?
                } else {
                    Expr::BoolLit(escape)
                };
                return Ok(if escape {
                    (
                        Expr::Call {
                            callee: "PyEscapeHtml".into(),
                            args: vec![value, enabled],
                        },
                        Type::Str,
                    )
                } else {
                    (
                        Expr::Call {
                            callee: "PyLines".into(),
                            args: vec![value, enabled, Expr::IntLit(0)],
                        },
                        Type::Seq(Box::new(Type::Str)),
                    )
                });
            }
        }
        // 1. Method / module-qualified calls (`obj.method(...)` or `math.ceil(...)`)
        if let py::Expr::Attribute(attr) = call.func.as_ref() {
            let method = attr.attr.as_str();

            if self.python_mode
                && let Some(value) = self.finilei_option(module, attr, &call.arguments, env)?
            {
                return Ok(value);
            }

            if self.python_mode
                && let Some(ResolvedSymbol::Function {
                    module: def_mod,
                    stmt_idx,
                }) = self.workspace_member(module, attr, env)?
            {
                return self.qualified_call(module, &def_mod, stmt_idx, call, env, line);
            }

            // Module-qualified stdlib calls like `math.ceil(x)`, `dataclasses.replace(...)`,
            // `datetime.timedelta(...)`, `decimal.Decimal(...)`
            if let py::Expr::Name(mod_alias) = attr.value.as_ref()
                && !env.vars.contains_key(mod_alias.id.as_str())
                && let Some(real_mod) = self
                    .loader
                    .get(module)
                    .module_imports
                    .get(mod_alias.id.as_str())
                    .cloned()
            {
                if real_mod == "math" && matches!(method, "ceil" | "floor") {
                    self.loader
                        .get(module)
                        .require_unique(mod_alias.id.as_str())?;
                    return self.math_bound(module, call, env, line, method == "floor");
                }
                if real_mod == "dataclasses" && method == "replace" {
                    return self.lower_dataclasses_replace(module, call, env, line);
                }
                if real_mod == "datetime" && method == "timedelta" {
                    return self.lower_timedelta_ctor(module, call, env, line);
                }
                if real_mod == "decimal" && method == "Decimal" {
                    return self.lower_decimal_ctor(module, call, env, line);
                }
                if real_mod == "uuid" && method == "uuid5" {
                    return self.lower_uuid5_call(module, call, env, line);
                }
            }

            if self.python_mode
                && let Some(ty) = self.imported_class(module, &call.func, env)?
            {
                match ty {
                    Type::Dataclass(name) => {
                        return self.lower_record_ctor(module, line, env, &name, &call.arguments);
                    }
                    Type::Enum(name) => {
                        return self.lower_enum_cast_call(module, &name, call, env, line);
                    }
                    _ => unreachable!(),
                }
            }

            // `dict.fromkeys(seq[, val])`
            if method == "fromkeys"
                && let py::Expr::Name(base) = attr.value.as_ref()
                && base.id.as_str() == "dict"
                && !env.vars.contains_key("dict")
                && (call.arguments.args.len() == 1 || call.arguments.args.len() == 2)
                && call.arguments.keywords.is_empty()
            {
                let (raw_iter, raw_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, None)?;
                let (iter_expr, iter_ty) =
                    self.coerce_tuple_to_seq_if_unifiable(raw_iter, raw_ty, line)?;
                let k_ty = match iter_ty {
                    Type::Seq(inner) | Type::Set(inner) => *inner,
                    other => {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "`dict.fromkeys(...)` requires a sequence or set, got `{}`",
                                other.dafny_name()
                            ),
                        ));
                    }
                };
                let (val_expr, val_ty) = if call.arguments.args.len() == 2 {
                    self.lower_expr(module, &call.arguments.args[1], env, None)?
                } else {
                    let v_ty = match expected_ty {
                        Some(Type::Map(_, v)) if matches!(v.as_ref(), Type::Option(_)) => {
                            (**v).clone()
                        }
                        _ => Type::Option(Box::new(Type::Unit)),
                    };
                    (Expr::NoneLit, v_ty)
                };
                let k_var = self.fresh_local_name(env, "k");
                return Ok((
                    Expr::MapComp {
                        var: k_var,
                        map: Box::new(iter_expr),
                        cond: None,
                        val: Box::new(val_expr),
                    },
                    Type::Map(Box::new(k_ty), Box::new(val_ty)),
                ));
            }

            // `cls.<classmethod|staticmethod>(...)` inside a `@classmethod` (Dataclass or StrEnum)
            if let py::Expr::Name(base) = attr.value.as_ref()
                && base.id.as_str() == "cls"
                && let Some(ref cls_name) = env.current_cls
            {
                if self.dataclass_meta.get(cls_name).is_some_and(|m| {
                    m.methods
                        .get(method)
                        .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod)
                }) {
                    let dc_mod = self.dataclass_meta[cls_name].module.clone();
                    let (dafny_m, param_metas, ret_ty) =
                        self.ensure_dataclass_method(cls_name, method)?;
                    if self
                        .dataclass_method_is_method
                        .get(&(cls_name.clone(), method.to_string()))
                        .copied()
                        .unwrap_or(false)
                    {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "classmethod `{cls_name}.{method}` is an imperative method and cannot be called inside a nested expression; bind its result to a local variable"
                            ),
                        ));
                    }
                    let args = self.lower_bound_call_args(
                        module,
                        &dc_mod,
                        &format!("{cls_name}.{method}"),
                        &param_metas
                            .iter()
                            .map(|p| {
                                (
                                    p.py_name.clone(),
                                    p.ty.clone(),
                                    p.default_expr.clone(),
                                    true,
                                )
                            })
                            .collect::<Vec<_>>(),
                        &call.arguments,
                        env,
                        line,
                    )?;
                    return Ok((
                        Expr::Call {
                            callee: format!("{cls_name}.{dafny_m}"),
                            args,
                        },
                        ret_ty,
                    ));
                }
                if self.enum_meta.get(cls_name).is_some_and(|m| {
                    m.methods
                        .get(method)
                        .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod)
                }) {
                    let em_mod = self.enum_meta[cls_name].module.clone();
                    let (dafny_m, param_metas, ret_ty) =
                        self.ensure_enum_method(cls_name, method)?;
                    if self
                        .enum_method_is_method
                        .get(&(cls_name.clone(), method.to_string()))
                        .copied()
                        .unwrap_or(false)
                    {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "classmethod `{cls_name}.{method}` is an imperative method and cannot be called inside a nested expression; bind its result to a local variable"
                            ),
                        ));
                    }
                    let args = self.lower_bound_call_args(
                        module,
                        &em_mod,
                        &format!("{cls_name}.{method}"),
                        &param_metas
                            .iter()
                            .map(|p| {
                                (
                                    p.py_name.clone(),
                                    p.ty.clone(),
                                    p.default_expr.clone(),
                                    true,
                                )
                            })
                            .collect::<Vec<_>>(),
                        &call.arguments,
                        env,
                        line,
                    )?;
                    return Ok((
                        Expr::Call {
                            callee: format!("{cls_name}.{dafny_m}"),
                            args,
                        },
                        ret_ty,
                    ));
                }
                return Err(self.err_at(
                    module,
                    line,
                    format!("class `{cls_name}` has no supported classmethod `{method}`"),
                ));
            }

            // `ClassName.<classmethod|staticmethod>(...)` (Dataclass, StrEnum, or arbitrary class @staticmethod)
            if let py::Expr::Name(base) = attr.value.as_ref()
                && !env.vars.contains_key(base.id.as_str())
                && base.id.as_str() != "self"
                && base.id.as_str() != "cls"
                && let Some(ResolvedSymbol::Class {
                    module: def_mod,
                    stmt_idx,
                }) = self.loader.resolve_symbol(module, base.id.as_str())?
            {
                if let Some((class_py_name, body_idx)) =
                    self.find_standalone_staticmethod(&def_mod, stmt_idx, method)
                {
                    let meta = self.register_static_class_method(
                        &def_mod,
                        stmt_idx,
                        body_idx,
                        &class_py_name,
                        method,
                    )?;
                    self.enqueue_fn((def_mod.clone(), format!("{class_py_name}.{method}")));
                    if meta.is_method {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "staticmethod `{class_py_name}.{method}` is an imperative method and cannot be called inside a nested expression; bind its result to a local variable"
                            ),
                        ));
                    }
                    let args = self.lower_bound_call_args(
                        module,
                        &def_mod,
                        &format!("{class_py_name}.{method}"),
                        &meta
                            .params
                            .iter()
                            .map(|p| {
                                (
                                    p.py_name.clone(),
                                    p.ty.clone(),
                                    p.default_expr.clone(),
                                    true,
                                )
                            })
                            .collect::<Vec<_>>(),
                        &call.arguments,
                        env,
                        line,
                    )?;
                    return Ok((
                        Expr::Call {
                            callee: meta.name,
                            args,
                        },
                        meta.ret_ty,
                    ));
                }
                let ty = self.register_class_type(&def_mod, stmt_idx)?;
                if let Type::Dataclass(ref dc_name) = ty
                    && self.dataclass_meta.get(dc_name).is_some_and(|m| {
                        m.methods
                            .get(method)
                            .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod)
                    })
                {
                    let dc_mod = self.dataclass_meta[dc_name].module.clone();
                    let (dafny_m, param_metas, ret_ty) =
                        self.ensure_dataclass_method(dc_name, method)?;
                    if self
                        .dataclass_method_is_method
                        .get(&(dc_name.clone(), method.to_string()))
                        .copied()
                        .unwrap_or(false)
                    {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "classmethod `{dc_name}.{method}` is an imperative method and cannot be called inside a nested expression; bind its result to a local variable"
                            ),
                        ));
                    }
                    let args = self.lower_bound_call_args(
                        module,
                        &dc_mod,
                        &format!("{dc_name}.{method}"),
                        &param_metas
                            .iter()
                            .map(|p| {
                                (
                                    p.py_name.clone(),
                                    p.ty.clone(),
                                    p.default_expr.clone(),
                                    true,
                                )
                            })
                            .collect::<Vec<_>>(),
                        &call.arguments,
                        env,
                        line,
                    )?;
                    return Ok((
                        Expr::Call {
                            callee: format!("{dc_name}.{dafny_m}"),
                            args,
                        },
                        ret_ty,
                    ));
                }
                if let Type::Enum(ref enum_name) = ty
                    && self.enum_meta.get(enum_name).is_some_and(|m| {
                        m.methods
                            .get(method)
                            .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod)
                    })
                {
                    let em_mod = self.enum_meta[enum_name].module.clone();
                    let (dafny_m, param_metas, ret_ty) =
                        self.ensure_enum_method(enum_name, method)?;
                    if self
                        .enum_method_is_method
                        .get(&(enum_name.clone(), method.to_string()))
                        .copied()
                        .unwrap_or(false)
                    {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "classmethod `{enum_name}.{method}` is an imperative method and cannot be called inside a nested expression; bind its result to a local variable"
                            ),
                        ));
                    }
                    let args = self.lower_bound_call_args(
                        module,
                        &em_mod,
                        &format!("{enum_name}.{method}"),
                        &param_metas
                            .iter()
                            .map(|p| {
                                (
                                    p.py_name.clone(),
                                    p.ty.clone(),
                                    p.default_expr.clone(),
                                    true,
                                )
                            })
                            .collect::<Vec<_>>(),
                        &call.arguments,
                        env,
                        line,
                    )?;
                    return Ok((
                        Expr::Call {
                            callee: format!("{enum_name}.{dafny_m}"),
                            args,
                        },
                        ret_ty,
                    ));
                }
                return Err(self.err_at(
                    module,
                    line,
                    format!(
                        "class `{}` has no supported classmethod `{method}`",
                        ty.dafny_name()
                    ),
                ));
            }

            // `datetime.combine(d, t[, tzinfo=UTC])`
            if method == "combine"
                && let py::Expr::Name(base) = attr.value.as_ref()
                && !env.vars.contains_key(base.id.as_str())
                && matches!(
                    self.loader.resolve_symbol(module, base.id.as_str())?,
                    Some(ResolvedSymbol::Stdlib(ref fqn)) if fqn == "datetime.datetime"
                )
                && call.arguments.args.len() == 2
            {
                for kw in &call.arguments.keywords {
                    match kw.arg.as_deref() {
                        Some("tzinfo") => {}
                        Some(other) => {
                            return Err(self.err_at(
                                module,
                                line,
                                format!("unsupported keyword argument `{other}` to `datetime.combine(...)`"),
                            ));
                        }
                        None => {
                            return Err(self.err_at(
                                module,
                                line,
                                "`**kwargs` in `datetime.combine(...)` is not supported",
                            ));
                        }
                    }
                }
                let (d_expr, d_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Date))?;
                let d_expr = self.coerce_expr(d_expr, &d_ty, &Type::Date, line)?;
                let t_expr = if let Ok((t_e, Type::Time)) =
                    self.lower_expr(module, &call.arguments.args[1], env, Some(&Type::Time))
                {
                    t_e
                } else if let py::Expr::Call(time_call) = &call.arguments.args[1] {
                    let is_time_call = match time_call.func.as_ref() {
                        py::Expr::Name(n) => n.id.as_str() == "time",
                        py::Expr::Attribute(a) => a.attr.as_str() == "time",
                        _ => false,
                    };
                    if !is_time_call {
                        return Err(self.err_at(
                            module,
                            line,
                            "`datetime.combine` second argument must be a `time` value or `time(...)` call",
                        ));
                    }
                    self.lower_time_ctor(module, time_call, env, line)?.0
                } else {
                    return Err(self.err_at(
                        module,
                        line,
                        "`datetime.combine` second argument must be a `time` value or `time(...)` call",
                    ));
                };
                return Ok((
                    Expr::DateTimeCombine {
                        date: Box::new(d_expr),
                        time: Box::new(t_expr),
                    },
                    Type::DateTime,
                ));
            }

            // The import succeeded, but this operation has no verified model.
            // Avoid reporting the module alias as an unbound local.
            if self.python_mode
                && let py::Expr::Name(base) = attr.value.as_ref()
                && !env.vars.contains_key(base.id.as_str())
                && !env.local_fns.contains_key(base.id.as_str())
                && let Some(path) = self.loader.get(module).module_imports.get(base.id.as_str())
            {
                let kind = if is_stdlib_module(path) {
                    "stdlib"
                } else {
                    "imported"
                };
                return Err(self.err_node(
                    module,
                    call.range(),
                    format!("unsupported {kind} call `{path}.{method}(...)`"),
                ));
            }

            // `" ".join(value.split())` -> `CollapseWhitespace(value)`,
            // `sep.join(filter(None, (...)))` / `sep.join(xs)` -> `JoinStr(sep, xs)`.
            if method == "join"
                && call.arguments.args.len() == 1
                && call.arguments.keywords.is_empty()
            {
                let (sep_expr, sep_ty) =
                    self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                if sep_ty == Type::Str {
                    let arg0 = &call.arguments.args[0];
                    if let py::Expr::Generator(g) = arg0 {
                        let (xs, ty) = self.generator_sequence(module, g, env, line)?;
                        let xs =
                            self.coerce_expr(xs, &ty, &Type::Seq(Box::new(Type::Str)), line)?;
                        return Ok((
                            Expr::JoinStr {
                                sep: Box::new(sep_expr),
                                xs: Box::new(xs),
                            },
                            Type::Str,
                        ));
                    }
                    // `" ".join(x.split())`
                    if matches!(&sep_expr, Expr::StrLit(s) if s == " ")
                        && let py::Expr::Call(split_call) = arg0
                        && let py::Expr::Attribute(split_attr) = split_call.func.as_ref()
                        && split_attr.attr.as_str() == "split"
                        && split_call.arguments.args.is_empty()
                        && split_call.arguments.keywords.is_empty()
                    {
                        let (s_expr, s_ty) =
                            self.lower_expr(module, &split_attr.value, env, Some(&Type::Str))?;
                        let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                        return Ok((Expr::CollapseWhitespace(Box::new(s_expr)), Type::Str));
                    }
                    // `sep.join(filter(None, iterable))`
                    if let py::Expr::Call(flt_call) = arg0
                        && matches!(flt_call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "filter")
                        && flt_call.arguments.args.len() == 2
                        && matches!(flt_call.arguments.args[0], py::Expr::NoneLiteral(_))
                    {
                        let xs_expr = self.lower_filter_none_strs(
                            module,
                            &flt_call.arguments.args[1],
                            env,
                            line,
                        )?;
                        return Ok((
                            Expr::JoinStr {
                                sep: Box::new(sep_expr),
                                xs: Box::new(xs_expr),
                            },
                            Type::Str,
                        ));
                    }
                    let (xs_expr, xs_ty) =
                        self.lower_expr(module, arg0, env, Some(&Type::Seq(Box::new(Type::Str))))?;
                    let xs_expr =
                        self.coerce_expr(xs_expr, &xs_ty, &Type::Seq(Box::new(Type::Str)), line)?;
                    return Ok((
                        Expr::JoinStr {
                            sep: Box::new(sep_expr),
                            xs: Box::new(xs_expr),
                        },
                        Type::Str,
                    ));
                }
            }

            // `s.strip()` -> `Strip(s)`
            if method == "strip"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                return Ok((Expr::Strip(Box::new(s_expr)), Type::Str));
            }

            if self.python_mode && method == "isascii" && call.arguments.is_empty() {
                let (s, ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let s = self.coerce_expr(s, &ty, &Type::Str, line)?;
                return Ok((
                    Expr::Call {
                        callee: "PyAscii".into(),
                        args: vec![s],
                    },
                    Type::Bool,
                ));
            }
            if self.python_mode && call.arguments.is_empty() {
                let predicate = match method {
                    "isdigit" => Some("PyIsDigit"),
                    "isalpha" => Some("PyIsAlpha"),
                    "isnumeric" => Some("PyIsNumeric"),
                    "isdecimal" => Some("PyIsDecimal"),
                    _ => None,
                };
                if let Some(callee) = predicate {
                    let (s, ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                    let s = self.coerce_expr(s, &ty, &Type::Str, line)?;
                    return Ok((
                        Expr::Call {
                            callee: callee.into(),
                            args: vec![s],
                        },
                        Type::Bool,
                    ));
                }
            }

            // `s.strip().casefold()` -> `StripCasefold(s)`
            if method == "casefold"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
                && let py::Expr::Call(inner_call) = attr.value.as_ref()
                && let py::Expr::Attribute(inner_attr) = inner_call.func.as_ref()
                && inner_attr.attr.as_str() == "strip"
                && inner_call.arguments.args.is_empty()
                && inner_call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) =
                    self.lower_expr(module, &inner_attr.value, env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                if self.python_mode {
                    return Ok((
                        Expr::Casefold(Box::new(Expr::Strip(Box::new(s_expr)))),
                        Type::Str,
                    ));
                }
                return Ok((Expr::StripCasefold(Box::new(s_expr)), Type::Str));
            }

            // `s.casefold()` -> `Casefold(s)`
            if method == "casefold"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                return Ok((Expr::Casefold(Box::new(s_expr)), Type::Str));
            }

            // `s.lower()` -> `Lower(s)`
            if method == "lower"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                return Ok((Expr::Lower(Box::new(s_expr)), Type::Str));
            }

            // `s.upper()` -> `Upper(s)`
            if method == "upper"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                return Ok((Expr::Upper(Box::new(s_expr)), Type::Str));
            }

            if self.python_mode
                && matches!(method, "lstrip" | "rstrip")
                && call.arguments.is_empty()
            {
                let (s, ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let s = self.coerce_expr(s, &ty, &Type::Str, line)?;
                return Ok((
                    Expr::Call {
                        callee: "PyTrim".into(),
                        args: vec![s, Expr::BoolLit(method == "lstrip")],
                    },
                    Type::Str,
                ));
            }
            if self.python_mode
                && call.arguments.keywords.is_empty()
                && ((method == "split" && call.arguments.args.len() <= 1)
                    || (method == "partition" && call.arguments.args.len() == 1))
            {
                let (s, ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let mut args = vec![self.coerce_expr(s, &ty, &Type::Str, line)?];
                let callee = if let Some(sep) = call.arguments.args.first() {
                    let (value, ty) = self.lower_expr(module, sep, env, Some(&Type::Str))?;
                    args.push(self.coerce_expr(value, &ty, &Type::Str, line)?);
                    if method == "partition" {
                        "PyPartition"
                    } else {
                        "PySplit"
                    }
                } else {
                    "PySplitWords"
                };
                let ty = if method == "partition" {
                    Type::Tuple(vec![Type::Str; 3])
                } else {
                    Type::Seq(Box::new(Type::Str))
                };
                return Ok((
                    Expr::Call {
                        callee: callee.into(),
                        args,
                    },
                    ty,
                ));
            }

            if (matches!(method, "lstrip" | "rstrip") || self.python_mode && method == "strip")
                && let [chars] = call.arguments.args.as_ref()
                && call.arguments.keywords.is_empty()
            {
                let (s, ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let mut value = self.coerce_expr(s, &ty, &Type::Str, line)?;
                let (c, ty) = self.lower_expr(module, chars, env, Some(&Type::Str))?;
                let chars = self.coerce_expr(c, &ty, &Type::Str, line)?;
                if method != "rstrip" {
                    value = Expr::Lstrip {
                        s: Box::new(value),
                        chars: Box::new(chars.clone()),
                    };
                }
                if method != "lstrip" {
                    value = Expr::Rstrip {
                        s: Box::new(value),
                        chars: Box::new(chars),
                    };
                }
                return Ok((value, Type::Str));
            }

            // `s.split(sep, maxsplit=1)` / `s.split(sep, 1)` -> `SplitFirst(s, sep)`
            // `s.rsplit(sep, maxsplit=1)` / `s.rsplit(sep, 1)` -> `RsplitFirst(s, sep)`
            if matches!(method, "split" | "rsplit") {
                let mut sep_ast: Option<&py::Expr> = None;
                let mut maxsplit_is_one = false;
                if call.arguments.args.len() == 2 && call.arguments.keywords.is_empty() {
                    sep_ast = Some(&call.arguments.args[0]);
                    if let py::Expr::NumberLiteral(n) = &call.arguments.args[1]
                        && let py::Number::Int(i) = &n.value
                        && i.as_i64() == Some(1)
                    {
                        maxsplit_is_one = true;
                    }
                } else if call.arguments.args.len() == 1
                    && call.arguments.keywords.len() == 1
                    && call.arguments.keywords[0].arg.as_deref() == Some("maxsplit")
                {
                    sep_ast = Some(&call.arguments.args[0]);
                    if let py::Expr::NumberLiteral(n) = &call.arguments.keywords[0].value
                        && let py::Number::Int(i) = &n.value
                        && i.as_i64() == Some(1)
                    {
                        maxsplit_is_one = true;
                    }
                } else if call.arguments.args.is_empty() && call.arguments.keywords.len() == 2 {
                    for kw in &call.arguments.keywords {
                        match kw.arg.as_deref() {
                            Some("sep") => sep_ast = Some(&kw.value),
                            Some("maxsplit") => {
                                if let py::Expr::NumberLiteral(n) = &kw.value
                                    && let py::Number::Int(i) = &n.value
                                    && i.as_i64() == Some(1)
                                {
                                    maxsplit_is_one = true;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if maxsplit_is_one && let Some(sep_a) = sep_ast {
                    let (s_expr, s_ty) =
                        self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                    let (sep_expr, sep_ty) =
                        self.lower_expr(module, sep_a, env, Some(&Type::Str))?;
                    let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                    let sep_expr = self.coerce_expr(sep_expr, &sep_ty, &Type::Str, line)?;
                    let expr = if method == "rsplit" {
                        Expr::RsplitFirst {
                            s: Box::new(s_expr),
                            sep: Box::new(sep_expr),
                        }
                    } else {
                        Expr::SplitFirst {
                            s: Box::new(s_expr),
                            sep: Box::new(sep_expr),
                        }
                    };
                    return Ok((expr, Type::Seq(Box::new(Type::Str))));
                }
            }

            // `s.rpartition(sep)` -> `Rpartition(s, sep)`
            if method == "rpartition"
                && call.arguments.args.len() == 1
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let (sep_expr, sep_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                let sep_expr = self.coerce_expr(sep_expr, &sep_ty, &Type::Str, line)?;
                return Ok((
                    Expr::Rpartition {
                        s: Box::new(s_expr),
                        sep: Box::new(sep_expr),
                    },
                    Type::Tuple(vec![Type::Str, Type::Str, Type::Str]),
                ));
            }

            // `s.isalnum()` -> `IsAlnum(s)`
            if method == "isalnum"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                if s_ty == Type::Str {
                    return Ok((Expr::IsAlnum(Box::new(s_expr)), Type::Bool));
                }
            }

            // `s.removeprefix(p)` -> `if StartsWith(s, p) then s[|p|..] else s`
            if method == "removeprefix"
                && call.arguments.args.len() == 1
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let (p_expr, p_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                let p_expr = self.coerce_expr(p_expr, &p_ty, &Type::Str, line)?;
                let mut env_tmp = env.clone();
                let (s_ref, s_bind) =
                    if is_cheap_scrutinee(&s_expr) || matches!(s_expr, Expr::StrLit(_)) {
                        (s_expr, None)
                    } else {
                        let tmp = self.fresh_local_name(&env_tmp, "rp_s");
                        env_tmp.vars.insert(tmp.clone(), (tmp.clone(), Type::Str));
                        (Expr::Var(tmp.clone()), Some((tmp, s_expr)))
                    };
                let (p_ref, p_bind) =
                    if is_cheap_scrutinee(&p_expr) || matches!(p_expr, Expr::StrLit(_)) {
                        (p_expr, None)
                    } else {
                        let tmp = self.fresh_local_name(&env_tmp, "rp_p");
                        env_tmp.vars.insert(tmp.clone(), (tmp.clone(), Type::Str));
                        (Expr::Var(tmp.clone()), Some((tmp, p_expr)))
                    };
                let mut res = Expr::If {
                    cond: Box::new(Expr::StartsWith {
                        s: Box::new(s_ref.clone()),
                        prefix: Box::new(p_ref.clone()),
                    }),
                    then_br: Box::new(Expr::Slice {
                        target: Box::new(s_ref.clone()),
                        start: Some(Box::new(Expr::Len(Box::new(p_ref)))),
                        end: None,
                    }),
                    else_br: Box::new(s_ref),
                };
                if let Some((var, val)) = p_bind {
                    res = Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(res),
                    };
                }
                if let Some((var, val)) = s_bind {
                    res = Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(res),
                    };
                }
                return Ok((res, Type::Str));
            }

            // `s.removesuffix(p)` -> `if EndsWith(s, p) then s[..|s| - |p|] else s`
            if method == "removesuffix"
                && call.arguments.args.len() == 1
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let (p_expr, p_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                let p_expr = self.coerce_expr(p_expr, &p_ty, &Type::Str, line)?;
                let mut env_tmp = env.clone();
                let (s_ref, s_bind) =
                    if is_cheap_scrutinee(&s_expr) || matches!(s_expr, Expr::StrLit(_)) {
                        (s_expr, None)
                    } else {
                        let tmp = self.fresh_local_name(&env_tmp, "rs_s");
                        env_tmp.vars.insert(tmp.clone(), (tmp.clone(), Type::Str));
                        (Expr::Var(tmp.clone()), Some((tmp, s_expr)))
                    };
                let (p_ref, p_bind) =
                    if is_cheap_scrutinee(&p_expr) || matches!(p_expr, Expr::StrLit(_)) {
                        (p_expr, None)
                    } else {
                        let tmp = self.fresh_local_name(&env_tmp, "rs_p");
                        env_tmp.vars.insert(tmp.clone(), (tmp.clone(), Type::Str));
                        (Expr::Var(tmp.clone()), Some((tmp, p_expr)))
                    };
                let mut res = Expr::If {
                    cond: Box::new(Expr::EndsWith {
                        s: Box::new(s_ref.clone()),
                        suffix: Box::new(p_ref.clone()),
                    }),
                    then_br: Box::new(Expr::Slice {
                        target: Box::new(s_ref.clone()),
                        start: None,
                        end: Some(Box::new(Expr::BinOp {
                            op: BinOp::Sub,
                            left: Box::new(Expr::Len(Box::new(s_ref.clone()))),
                            right: Box::new(Expr::Len(Box::new(p_ref))),
                        })),
                    }),
                    else_br: Box::new(s_ref),
                };
                if let Some((var, val)) = p_bind {
                    res = Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(res),
                    };
                }
                if let Some((var, val)) = s_bind {
                    res = Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(res),
                    };
                }
                return Ok((res, Type::Str));
            }

            // `s.startswith(prefix)` -> `StartsWith(s, prefix)`
            if method == "startswith"
                && call.arguments.args.len() == 1
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let (p_expr, p_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                let p_expr = self.coerce_expr(p_expr, &p_ty, &Type::Str, line)?;
                return Ok((
                    Expr::StartsWith {
                        s: Box::new(s_expr),
                        prefix: Box::new(p_expr),
                    },
                    Type::Bool,
                ));
            }

            // `s.endswith(suffix)` -> `EndsWith(s, suffix)`
            if method == "endswith"
                && call.arguments.args.len() == 1
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let (p_expr, p_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                let p_expr = self.coerce_expr(p_expr, &p_ty, &Type::Str, line)?;
                return Ok((
                    Expr::EndsWith {
                        s: Box::new(s_expr),
                        suffix: Box::new(p_expr),
                    },
                    Type::Bool,
                ));
            }

            // `s.replace(old, new)` -> `ReplaceStr(s, old, new)` (works for `str` and `StrEnum`)
            if method == "replace"
                && call.arguments.args.len() == 2
                && call.arguments.keywords.is_empty()
            {
                let (s_expr, s_ty) = self.lower_expr(module, &attr.value, env, Some(&Type::Str))?;
                let (old_e, old_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Str))?;
                let (new_e, new_ty) =
                    self.lower_expr(module, &call.arguments.args[1], env, Some(&Type::Str))?;
                let s_expr = self.coerce_expr(s_expr, &s_ty, &Type::Str, line)?;
                let old_e = self.coerce_expr(old_e, &old_ty, &Type::Str, line)?;
                let new_e = self.coerce_expr(new_e, &new_ty, &Type::Str, line)?;
                return Ok((
                    Expr::ReplaceStr {
                        s: Box::new(s_expr),
                        old: Box::new(old_e),
                        new_s: Box::new(new_e),
                    },
                    Type::Str,
                ));
            }

            // Lower receiver for Date/DateTime/Map/Dataclass methods.
            let (recv_expr, recv_ty) = self.lower_expr(module, &attr.value, env, None)?;
            // Only unwrap at a binding that will actually evaluate this method.
            // These date operations always retain the receiver in the emitted IR.
            let (recv_expr, recv_ty) = if self.python_mode
                && env.bound_arguments == Some(call.arguments.range())
                && matches!(method, "isoformat" | "weekday")
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
                && matches!(&recv_ty, Type::Result(ok, _) if **ok == Type::Date)
            {
                (
                    self.checked_result_value(module, &attr.value, recv_expr),
                    Type::Date,
                )
            } else {
                (recv_expr, recv_ty)
            };
            if self.python_mode
                && matches!(recv_ty, Type::Seq(_) | Type::Tuple(_) | Type::Str)
                && matches!(method, "find" | "rfind" | "index" | "rindex" | "count")
            {
                let result =
                    self.search_call(module, call, env, (recv_expr, recv_ty), method, line)?;
                return Ok((result, Type::Int));
            }

            if recv_ty == Type::Date {
                if self.python_mode
                    && method == "strftime"
                    && call.arguments.keywords.is_empty()
                    && let [py::Expr::StringLiteral(fmt)] = call.arguments.args.as_ref()
                {
                    let var = self.fresh_local_name(env, "iso_date");
                    let body =
                        Self::numeric_date_format(fmt.value.to_str(), &var).ok_or_else(|| {
                            self.err_at(module, line, "unsupported numeric date format")
                        })?;
                    return Ok((
                        Expr::Let {
                            var,
                            val: Box::new(Expr::FormatDateIso(Box::new(recv_expr))),
                            body: Box::new(body),
                        },
                        Type::Str,
                    ));
                }
                if method == "weekday"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    return Ok((Expr::Weekday(Box::new(recv_expr)), Type::Int));
                }
                if method == "isoformat"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    return Ok((Expr::FormatDateIso(Box::new(recv_expr)), Type::Str));
                }
            }

            if recv_ty == Type::DateTime {
                if method == "date"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    return Ok((Expr::DateOf(Box::new(recv_expr)), Type::Date));
                }
                if method == "weekday"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    return Ok((
                        Expr::Weekday(Box::new(Expr::DateOf(Box::new(recv_expr)))),
                        Type::Int,
                    ));
                }
                if method == "timestamp"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    return Ok((Expr::DateTimeTimestamp(Box::new(recv_expr)), Type::Real));
                }
                if method == "astimezone"
                    && call.arguments.args.len() == 1
                    && is_utc_expr(module, &self.loader, &call.arguments.args[0])
                {
                    return Ok((recv_expr, Type::DateTime));
                }
                if method == "replace"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.len() == 1
                    && call.arguments.keywords[0]
                        .arg
                        .as_ref()
                        .is_some_and(|k| k.as_str() == "tzinfo")
                    && is_utc_expr(module, &self.loader, &call.arguments.keywords[0].value)
                {
                    return Ok((recv_expr, Type::DateTime));
                }
            }

            if recv_ty == Type::TimeDelta
                && method == "total_seconds"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty()
            {
                return Ok((Expr::TimeDeltaTotalSeconds(Box::new(recv_expr)), Type::Real));
            }

            if recv_ty == Type::Real
                && method == "to_integral_value"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.len() == 1
                && call.arguments.keywords[0].arg.as_deref() == Some("rounding")
                && self.is_round_ceiling_expr(module, &call.arguments.keywords[0].value)?
            {
                return Ok((
                    Expr::IntToReal(Box::new(Expr::MathCeil(Box::new(recv_expr)))),
                    Type::Real,
                ));
            }

            if let Type::Map(ref k_ty, ref v_ty) = recv_ty {
                if method == "get"
                    && (call.arguments.args.len() == 1 || call.arguments.args.len() == 2)
                    && call.arguments.keywords.is_empty()
                {
                    let (k_e, k_actual) =
                        self.lower_expr(module, &call.arguments.args[0], env, Some(k_ty))?;
                    self.check_dynamic_key(module, line, k_ty, &k_actual)?;
                    let k_e = self.coerce_expr(k_e, &k_actual, k_ty, line)?;
                    if let Expr::Var(ref map_name) = recv_expr
                        && self.total_enum_maps.contains_key(map_name)
                    {
                        let val_call = Expr::Call {
                            callee: map_name.clone(),
                            args: vec![k_e],
                        };
                        if call.arguments.args.len() == 1 {
                            return Ok((
                                Expr::Some(Box::new(val_call)),
                                Type::Option(v_ty.clone()),
                            ));
                        } else {
                            let (def_e, def_ty) =
                                self.lower_expr(module, &call.arguments.args[1], env, Some(v_ty))?;
                            let def_e = self.coerce_expr(def_e, &def_ty, v_ty, line)?;
                            if expr_is_total_trivial(&def_e) {
                                return Ok((val_call, (**v_ty).clone()));
                            }
                            let def_tmp = self.fresh_local_name(env, "default_val");
                            return Ok((
                                Expr::Let {
                                    var: def_tmp,
                                    val: Box::new(def_e),
                                    body: Box::new(val_call),
                                },
                                (**v_ty).clone(),
                            ));
                        }
                    }
                    let get_e = Expr::MapGet {
                        map: Box::new(recv_expr),
                        key: Box::new(k_e),
                    };
                    if call.arguments.args.len() == 1 {
                        return Ok((get_e, Type::Option(v_ty.clone())));
                    } else {
                        let (def_e, def_ty) =
                            self.lower_expr(module, &call.arguments.args[1], env, Some(v_ty))?;
                        let def_e = self.coerce_expr(def_e, &def_ty, v_ty, line)?;
                        if expr_is_total_trivial(&def_e) {
                            return Ok((
                                Expr::OptionOrElse {
                                    opt: Box::new(get_e),
                                    fallback: Box::new(def_e),
                                    empty_str_is_falsy: false,
                                },
                                (**v_ty).clone(),
                            ));
                        }
                        // Python evaluates `dict.get(k, default)` eagerly before branching on key membership.
                        let def_tmp = self.fresh_local_name(env, "default_val");
                        return Ok((
                            Expr::Let {
                                var: def_tmp.clone(),
                                val: Box::new(def_e),
                                body: Box::new(Expr::OptionOrElse {
                                    opt: Box::new(get_e),
                                    fallback: Box::new(Expr::Var(def_tmp)),
                                    empty_str_is_falsy: false,
                                }),
                            },
                            (**v_ty).clone(),
                        ));
                    }
                }
                if method == "keys"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    return Ok((Expr::MapKeys(Box::new(recv_expr)), Type::Set(k_ty.clone())));
                }
                if method == "values"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    let (map_bind, map_ref) = if is_cheap_scrutinee(&recv_expr) {
                        (None, recv_expr)
                    } else {
                        let tmp = self.fresh_local_name(env, "src_map");
                        (Some((tmp.clone(), recv_expr)), Expr::Var(tmp))
                    };
                    let keys_tmp = self.fresh_local_name(env, "map_keys");
                    let idx_var = self.fresh_index_name(env);
                    let mut expr = Expr::Let {
                        var: keys_tmp.clone(),
                        val: Box::new(Expr::MapKeysSeq(Box::new(map_ref.clone()))),
                        body: Box::new(Expr::SeqMap {
                            idx_var: idx_var.clone(),
                            len: Box::new(Expr::Len(Box::new(Expr::Var(keys_tmp.clone())))),
                            body: Box::new(Expr::Index {
                                target: Box::new(map_ref),
                                index: Box::new(Expr::Index {
                                    target: Box::new(Expr::Var(keys_tmp)),
                                    index: Box::new(Expr::Var(idx_var)),
                                }),
                            }),
                        }),
                    };
                    if let Some((var, val)) = map_bind {
                        expr = Expr::Let {
                            var,
                            val: Box::new(val),
                            body: Box::new(expr),
                        };
                    }
                    return Ok((expr, Type::Seq(v_ty.clone())));
                }
                if method == "items"
                    && call.arguments.args.is_empty()
                    && call.arguments.keywords.is_empty()
                {
                    let (map_bind, map_ref) = if is_cheap_scrutinee(&recv_expr) {
                        (None, recv_expr)
                    } else {
                        let tmp = self.fresh_local_name(env, "src_map");
                        (Some((tmp.clone(), recv_expr)), Expr::Var(tmp))
                    };
                    let keys_tmp = self.fresh_local_name(env, "map_keys");
                    let idx_var = self.fresh_index_name(env);
                    let k_at_i = Expr::Index {
                        target: Box::new(Expr::Var(keys_tmp.clone())),
                        index: Box::new(Expr::Var(idx_var.clone())),
                    };
                    let mut expr = Expr::Let {
                        var: keys_tmp.clone(),
                        val: Box::new(Expr::MapKeysSeq(Box::new(map_ref.clone()))),
                        body: Box::new(Expr::SeqMap {
                            idx_var,
                            len: Box::new(Expr::Len(Box::new(Expr::Var(keys_tmp)))),
                            body: Box::new(Expr::TupleLit(vec![
                                k_at_i.clone(),
                                Expr::Index {
                                    target: Box::new(map_ref),
                                    index: Box::new(k_at_i),
                                },
                            ])),
                        }),
                    };
                    if let Some((var, val)) = map_bind {
                        expr = Expr::Let {
                            var,
                            val: Box::new(val),
                            body: Box::new(expr),
                        };
                    }
                    return Ok((
                        expr,
                        Type::Seq(Box::new(Type::Tuple(vec![
                            (**k_ty).clone(),
                            (**v_ty).clone(),
                        ]))),
                    ));
                }
            }

            // Set methods: `issubset`, `issuperset`, `isdisjoint`, `intersection`, `union`, `difference`
            if let Type::Set(ref elem_ty) = recv_ty
                && matches!(
                    method,
                    "issubset"
                        | "issuperset"
                        | "isdisjoint"
                        | "intersection"
                        | "union"
                        | "difference"
                )
                && call.arguments.keywords.is_empty()
                && ((matches!(method, "issubset" | "issuperset" | "isdisjoint")
                    && call.arguments.args.len() == 1)
                    || (matches!(method, "intersection" | "union" | "difference")
                        && !call.arguments.args.is_empty()))
            {
                let mut other_sets = Vec::with_capacity(call.arguments.args.len());
                for arg in &call.arguments.args {
                    let (raw, raw_ty) = self.lower_expr(module, arg, env, None)?;
                    let (other_raw, other_ty) =
                        self.coerce_tuple_to_seq_if_unifiable(raw, raw_ty, line)?;
                    let other_set = match other_ty {
                        Type::Set(ref o_elem) if o_elem == elem_ty => other_raw,
                        Type::Seq(ref o_elem) if o_elem == elem_ty => {
                            Expr::SeqToSet(Box::new(other_raw))
                        }
                        Type::Map(ref k_ty, _) if k_ty == elem_ty => {
                            Expr::MapKeys(Box::new(other_raw))
                        }
                        _ if matches!(&other_raw, Expr::SeqLit(v) if v.is_empty())
                            || matches!(&other_raw, Expr::SetLit(v) if v.is_empty()) =>
                        {
                            Expr::SetLit(Vec::new())
                        }
                        _ => {
                            return Err(self.err_at(
                                module,
                                line,
                                format!(
                                    "`.{method}(...)` argument type `{}` is incompatible with `set<{}>`",
                                    other_ty.dafny_name(),
                                    elem_ty.dafny_name()
                                ),
                            ));
                        }
                    };
                    other_sets.push(other_set);
                }
                match method {
                    "issubset" => {
                        return Ok((
                            Expr::BinOp {
                                op: BinOp::Le,
                                left: Box::new(recv_expr),
                                right: Box::new(other_sets.into_iter().next().unwrap()),
                            },
                            Type::Bool,
                        ));
                    }
                    "issuperset" => {
                        return Ok((
                            Expr::BinOp {
                                op: BinOp::Le,
                                left: Box::new(other_sets.into_iter().next().unwrap()),
                                right: Box::new(recv_expr),
                            },
                            Type::Bool,
                        ));
                    }
                    "isdisjoint" => {
                        return Ok((
                            Expr::BinOp {
                                op: BinOp::Eq,
                                left: Box::new(Expr::BinOp {
                                    op: BinOp::SetInter,
                                    left: Box::new(recv_expr),
                                    right: Box::new(other_sets.into_iter().next().unwrap()),
                                }),
                                right: Box::new(Expr::SetLit(Vec::new())),
                            },
                            Type::Bool,
                        ));
                    }
                    "intersection" | "union" | "difference" => {
                        let op = match method {
                            "intersection" => BinOp::SetInter,
                            "union" => BinOp::SetUnion,
                            _ => BinOp::SetDiff,
                        };
                        let mut acc = recv_expr;
                        for os in other_sets {
                            acc = Expr::BinOp {
                                op,
                                left: Box::new(acc),
                                right: Box::new(os),
                            };
                        }
                        return Ok((acc, Type::Set(elem_ty.clone())));
                    }
                    _ => unreachable!(),
                }
            }

            if let Type::Dataclass(ref dc_name) = recv_ty
                && self
                    .dataclass_meta
                    .get(dc_name)
                    .is_some_and(|m| m.methods.contains_key(method))
            {
                let dc_mod = self.dataclass_meta[dc_name].module.clone();
                let (dafny_m, param_metas, ret_ty) =
                    self.ensure_dataclass_method(dc_name, method)?;
                if self
                    .dataclass_method_is_method
                    .get(&(dc_name.clone(), method.to_string()))
                    .copied()
                    .unwrap_or(false)
                {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "instance method `{dc_name}.{method}` is an imperative method and cannot be called inside a nested expression; bind its result to a local variable"
                        ),
                    ));
                }
                let args = self.lower_bound_call_args(
                    module,
                    &dc_mod,
                    &format!("{dc_name}.{method}"),
                    &param_metas
                        .iter()
                        .map(|p| {
                            (
                                p.py_name.clone(),
                                p.ty.clone(),
                                p.default_expr.clone(),
                                true,
                            )
                        })
                        .collect::<Vec<_>>(),
                    &call.arguments,
                    env,
                    line,
                )?;
                let is_static_m = self.dataclass_meta[dc_name]
                    .methods
                    .get(method)
                    .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod);
                if is_static_m {
                    return Ok((
                        Expr::Call {
                            callee: format!("{dc_name}.{dafny_m}"),
                            args,
                        },
                        ret_ty,
                    ));
                }
                return Ok((
                    Expr::MethodCall {
                        target: Box::new(recv_expr),
                        method: dafny_m,
                        args,
                    },
                    ret_ty,
                ));
            }

            if let Type::Enum(ref enum_name) = recv_ty
                && self
                    .enum_meta
                    .get(enum_name)
                    .is_some_and(|m| m.methods.contains_key(method))
            {
                let enum_mod = self.enum_meta[enum_name].module.clone();
                let (dafny_m, param_metas, ret_ty) = self.ensure_enum_method(enum_name, method)?;
                if self
                    .enum_method_is_method
                    .get(&(enum_name.clone(), method.to_string()))
                    .copied()
                    .unwrap_or(false)
                {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "instance method `{enum_name}.{method}` is an imperative method and cannot be called inside a nested expression; bind its result to a local variable"
                        ),
                    ));
                }
                let args = self.lower_bound_call_args(
                    module,
                    &enum_mod,
                    &format!("{enum_name}.{method}"),
                    &param_metas
                        .iter()
                        .map(|p| {
                            (
                                p.py_name.clone(),
                                p.ty.clone(),
                                p.default_expr.clone(),
                                true,
                            )
                        })
                        .collect::<Vec<_>>(),
                    &call.arguments,
                    env,
                    line,
                )?;
                let is_static_m = self.enum_meta[enum_name]
                    .methods
                    .get(method)
                    .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod);
                if is_static_m {
                    return Ok((
                        Expr::Call {
                            callee: format!("{enum_name}.{dafny_m}"),
                            args,
                        },
                        ret_ty,
                    ));
                }
                return Ok((
                    Expr::MethodCall {
                        target: Box::new(recv_expr),
                        method: dafny_m,
                        args,
                    },
                    ret_ty,
                ));
            }

            return Err(self.err_node(
                module,
                call.range(),
                format!(
                    "unsupported method call `.{method}(...)` on `{}`",
                    recv_ty.dafny_name()
                ),
            ));
        }

        // A checked table lookup carries the same signature as a local
        // callback. Keep the lookup in the Let so its key must be present.
        if self.python_mode
            && (matches!(call.func.as_ref(), py::Expr::Subscript(_))
                || call
                    .func
                    .as_name_expr()
                    .is_some_and(|n| env.vars.contains_key(n.id.as_str())))
        {
            let (callback, ty) = self.lower_expr(module, &call.func, env, None)?;
            if let Type::Callable {
                params,
                result,
                domain,
            } = ty
            {
                if domain != crate::verify::ir::CallbackDomain::Checked {
                    return Err(self.err_at(
                        module,
                        line,
                        "callback has no statically verified implementation",
                    ));
                }
                if !call.arguments.keywords.is_empty() || call.arguments.args.len() != params.len()
                {
                    return Err(self.err_at(
                        module,
                        line,
                        "callback requires exactly its declared positional arguments",
                    ));
                }
                let mut args = Vec::new();
                for (arg, expected) in call.arguments.args.iter().zip(&params) {
                    let (value, actual) = self.lower_expr(module, arg, env, Some(expected))?;
                    if actual != *expected {
                        return Err(self.err_at(module, line, "callback argument type mismatch"));
                    }
                    args.push(value);
                }
                // A Let keeps the function value visible to capture rewriting.
                let var = self.fresh_local_name(env, "checked'callback");
                return Ok((
                    Expr::Let {
                        var: var.clone(),
                        val: Box::new(callback),
                        body: Box::new(Expr::Call { callee: var, args }),
                    },
                    *result,
                ));
            }
            if matches!(ty, Type::Option(inner) if matches!(*inner, Type::Callable { .. })) {
                return Err(self.err_at(module, line, "optional callback requires narrowing"));
            }
        }
        // 2. Named calls (`f(...)`, `Dataclass(...)`, builtins)
        let py::Expr::Name(callee) = call.func.as_ref() else {
            return Err(self.err_node(module, call.range(), "unsupported call target"));
        };
        let callee_name = callee.id.as_str();

        // `cls(...)` inside a `@classmethod` constructs the enclosing dataclass or casts/parses an enum.
        if callee_name == "cls"
            && let Some(ref cls_name) = env.current_cls
        {
            if self.enum_indices.contains_key(cls_name) {
                return self.lower_enum_cast_call(module, cls_name, call, env, line);
            }
            return self.lower_record_ctor(module, line, env, cls_name, &call.arguments);
        }

        // Lifted nested functions (e.g. `normalize` inside `conversation_mode`).
        if let Some((helper_name, param_metas, ret_ty)) = env.local_fns.get(callee_name).cloned() {
            let args = self.lower_bound_call_args(
                module,
                module,
                callee_name,
                &param_metas
                    .iter()
                    .map(|p| {
                        (
                            p.py_name.clone(),
                            p.ty.clone(),
                            p.default_expr.clone(),
                            true,
                        )
                    })
                    .collect::<Vec<_>>(),
                &call.arguments,
                env,
                line,
            )?;
            return Ok((
                Expr::Call {
                    callee: helper_name,
                    args,
                },
                ret_ty,
            ));
        }

        // Builtin calls
        if self.python_mode
            && matches!(
                callee_name,
                "set" | "frozenset" | "tuple" | "list" | "sorted" | "sum"
            )
            && let [arg] = call.arguments.args.as_ref()
            && range::is_range(arg)
        {
            self.check_builtin(module, callee_name, env, line)?;
            if callee_name != "sorted" && !call.arguments.keywords.is_empty() {
                return Err(self.err_at(module, line, "unexpected collection keyword argument"));
            }
        }
        match callee_name {
            "dict" | "frozendict" => {
                if call.arguments.args.is_empty() && call.arguments.keywords.is_empty() {
                    let ty = expected_ty
                        .cloned()
                        .unwrap_or_else(|| Type::Map(Box::new(Type::Str), Box::new(Type::Str)));
                    return Ok((Expr::MapLit(Vec::new()), ty));
                }
                if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() {
                    return self.lower_expr(module, &call.arguments.args[0], env, expected_ty);
                }
                return Err(VerifyError::new(format!(
                    "line {line}: unsupported `frozendict(...)` argument"
                )));
            }
            "frozenset" | "set" => {
                if call.arguments.args.is_empty() {
                    let ty = expected_ty
                        .cloned()
                        .unwrap_or_else(|| Type::Set(Box::new(Type::Int)));
                    return Ok((Expr::SetLit(Vec::new()), ty));
                }
                if call.arguments.args.len() == 1 {
                    let arg = &call.arguments.args[0];
                    let elem_exp = match expected_ty {
                        Some(Type::Set(inner)) => Some(inner.as_ref()),
                        _ => None,
                    };
                    // `frozenset(EnumClass)` -> set of all enum members
                    if let py::Expr::Name(en) = arg
                        && !env.vars.contains_key(en.id.as_str())
                        && let Some(ResolvedSymbol::Class {
                            module: def_mod,
                            stmt_idx,
                        }) = self.loader.resolve_symbol(module, en.id.as_str())?
                    {
                        let ty = self.register_class_type(&def_mod, stmt_idx)?;
                        if let Type::Enum(enum_name) = ty {
                            let eidx = self.enum_indices[&enum_name];
                            let elts: Vec<Expr> = self.enums[eidx]
                                .members
                                .iter()
                                .map(|(m, _)| Expr::EnumLit {
                                    enum_name: enum_name.clone(),
                                    member: m.clone(),
                                })
                                .collect();
                            return Ok((
                                Expr::SetLit(elts),
                                Type::Set(Box::new(Type::Enum(enum_name))),
                            ));
                        }
                    }
                    match arg {
                        py::Expr::Generator(gen_expr) => {
                            if self.python_mode && gen_expr.generators.len() > 1 {
                                self.check_builtin(module, callee_name, env, line)?;
                                if !call.arguments.keywords.is_empty() {
                                    return Err(self.err_at(
                                        module,
                                        line,
                                        "unexpected set keyword",
                                    ));
                                }
                            }
                            return self.lower_set_comp_from_gen(module, gen_expr, env, line);
                        }
                        py::Expr::Set(_) => {
                            return self.lower_expr(
                                module,
                                arg,
                                env,
                                elem_exp.map(|_| expected_ty.unwrap()),
                            );
                        }
                        py::Expr::List(l) => {
                            let mut elts = Vec::with_capacity(l.elts.len());
                            let mut elem_ty = elem_exp.cloned();
                            for e in &l.elts {
                                let (le, lt) = self.lower_expr(module, e, env, elem_ty.as_ref())?;
                                if elem_ty.is_none() {
                                    elem_ty = Some(lt.clone());
                                }
                                elts.push(le);
                            }
                            return Ok((
                                Expr::SetLit(elts),
                                Type::Set(Box::new(elem_ty.unwrap_or(Type::Int))),
                            ));
                        }
                        py::Expr::Tuple(t) => {
                            let mut elts = Vec::with_capacity(t.elts.len());
                            let mut elem_ty = elem_exp.cloned();
                            for e in &t.elts {
                                let (le, lt) = self.lower_expr(module, e, env, elem_ty.as_ref())?;
                                if elem_ty.is_none() {
                                    elem_ty = Some(lt.clone());
                                }
                                elts.push(le);
                            }
                            return Ok((
                                Expr::SetLit(elts),
                                Type::Set(Box::new(elem_ty.unwrap_or(Type::Int))),
                            ));
                        }
                        _ => {
                            let (raw_e, raw_ty) =
                                self.lower_iterable_expr(module, arg, env, expected_ty)?;
                            let (inner_e, inner_ty) =
                                self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_ty, line)?;
                            match inner_ty {
                                Type::Set(_) => return Ok((inner_e, inner_ty)),
                                Type::Seq(elem) => {
                                    return Ok((
                                        Expr::SeqToSet(Box::new(inner_e)),
                                        Type::Set(elem),
                                    ));
                                }
                                Type::Map(k, _) => {
                                    return Ok((Expr::MapKeys(Box::new(inner_e)), Type::Set(k)));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                return Err(VerifyError::new(format!(
                    "line {line}: unsupported `{callee_name}(...)` argument"
                )));
            }
            "reversed" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                let (raw_e, raw_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, None)?;
                let (seq_e, seq_ty) = self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_ty, line)?;
                if !matches!(seq_ty, Type::Seq(_) | Type::Str) {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "`reversed(...)` requires a sequence or string, got `{}`",
                            seq_ty.dafny_name()
                        ),
                    ));
                }
                return Ok((Expr::SeqReversed(Box::new(seq_e)), seq_ty));
            }
            "sorted" if call.arguments.args.len() == 1 => {
                return self.lower_sorted_call(module, call, env, line);
            }
            "str" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                let (arg_expr, arg_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, None)?;
                if self.python_mode && self.contains_dynamic_object(&arg_ty) {
                    return Err(self.err_at(module, line, "cannot stringify an opaque value"));
                }
                return Ok((self.format_value_as_str(arg_expr, &arg_ty), Type::Str));
            }
            "abs" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                let (arg_expr, arg_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, expected_ty)?;
                let zero = match arg_ty {
                    Type::Int | Type::TimeDelta => Expr::IntLit(0),
                    Type::Real => Expr::RealLit("0.0".into()),
                    other => {
                        return Err(VerifyError::new(format!(
                            "line {line}: `abs(...)` requires int, float, or timedelta, got `{}`",
                            other.dafny_name()
                        )));
                    }
                };
                let res = if is_cheap_scrutinee(&arg_expr) {
                    Expr::If {
                        cond: Box::new(Expr::BinOp {
                            op: BinOp::Lt,
                            left: Box::new(arg_expr.clone()),
                            right: Box::new(zero),
                        }),
                        then_br: Box::new(Expr::UnaryOp {
                            op: UnaryOp::Neg,
                            expr: Box::new(arg_expr.clone()),
                        }),
                        else_br: Box::new(arg_expr),
                    }
                } else {
                    let tmp = self.fresh_local_name(env, "x");
                    Expr::Let {
                        var: tmp.clone(),
                        val: Box::new(arg_expr),
                        body: Box::new(Expr::If {
                            cond: Box::new(Expr::BinOp {
                                op: BinOp::Lt,
                                left: Box::new(Expr::Var(tmp.clone())),
                                right: Box::new(zero),
                            }),
                            then_br: Box::new(Expr::UnaryOp {
                                op: UnaryOp::Neg,
                                expr: Box::new(Expr::Var(tmp.clone())),
                            }),
                            else_br: Box::new(Expr::Var(tmp)),
                        }),
                    }
                };
                return Ok((res, arg_ty));
            }
            "bool" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                if self.python_mode {
                    self.check_builtin(module, "bool", env, line)?;
                }
                let b = self.lower_as_bool(module, &call.arguments.args[0], env)?;
                return Ok((b, Type::Bool));
            }
            "tuple" | "list" => {
                if call.arguments.args.is_empty() {
                    let ty = expected_ty
                        .cloned()
                        .unwrap_or_else(|| Type::Seq(Box::new(Type::Int)));
                    return Ok((Expr::SeqLit(Vec::new()), ty));
                }
                if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() {
                    let arg = &call.arguments.args[0];
                    // `list(dict.fromkeys(seq))` / `tuple(dict.fromkeys(seq))`
                    // -> order-preserving deduplication `DedupeSeq(seq)`!
                    if let py::Expr::Call(fk_call) = arg
                        && let py::Expr::Attribute(fk_attr) = fk_call.func.as_ref()
                        && fk_attr.attr.as_str() == "fromkeys"
                        && let py::Expr::Name(dn) = fk_attr.value.as_ref()
                        && dn.id.as_str() == "dict"
                        && !env.vars.contains_key("dict")
                        && fk_call.arguments.args.len() == 1
                        && fk_call.arguments.keywords.is_empty()
                    {
                        let inner_arg = &fk_call.arguments.args[0];
                        let (seq_expr, seq_ty) = if let py::Expr::Generator(gen_expr) = inner_arg {
                            if gen_expr.generators.len() != 1 {
                                return Err(VerifyError::new(format!(
                                    "line {line}: multi-generator `dict.fromkeys(...)` is not supported"
                                )));
                            }
                            self.lower_seq_comp(
                                module,
                                &gen_expr.generators[0],
                                &gen_expr.elt,
                                env,
                                line,
                            )?
                        } else {
                            let (raw_e, raw_t) =
                                self.lower_expr(module, inner_arg, env, expected_ty)?;
                            self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_t, line)?
                        };
                        let (seq_expr, elem_ty) = match seq_ty {
                            Type::Seq(inner) => (seq_expr, *inner),
                            Type::Set(inner) => (Expr::SetToSeq(Box::new(seq_expr)), *inner),
                            other => {
                                return Err(VerifyError::new(format!(
                                    "line {line}: `dict.fromkeys(...)` requires a sequence or set, got `{}`",
                                    other.dafny_name()
                                )));
                            }
                        };
                        return Ok((
                            Expr::DedupeSeq(Box::new(seq_expr)),
                            Type::Seq(Box::new(elem_ty)),
                        ));
                    }
                    if let py::Expr::Generator(gen_expr) = arg {
                        return self.generator_sequence(module, gen_expr, env, line);
                    }
                    let (inner_expr, inner_ty) =
                        self.lower_iterable_expr(module, arg, env, expected_ty)?;
                    if self.python_mode && matches!(inner_ty, Type::Set(_) | Type::Map(_, _)) {
                        self.check_builtin(module, callee_name, env, line)?;
                        return Ok(match inner_ty {
                            Type::Set(t) => (Expr::SetToSeq(Box::new(inner_expr)), Type::Seq(t)),
                            Type::Map(k, _) => {
                                (Expr::MapKeysSeq(Box::new(inner_expr)), Type::Seq(k))
                            }
                            _ => unreachable!(),
                        });
                    }
                    if matches!(inner_ty, Type::Seq(_)) {
                        return Ok((inner_expr, inner_ty));
                    }
                }
                return Err(VerifyError::new(format!(
                    "line {line}: unsupported `{callee_name}(...)` argument"
                )));
            }
            "next"
                if (call.arguments.args.len() == 1 || call.arguments.args.len() == 2)
                    && call.arguments.keywords.is_empty()
                    && let py::Expr::Call(iter_call) = &call.arguments.args[0]
                    && matches!(iter_call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "iter")
                    && iter_call.arguments.args.len() == 1
                    && iter_call.arguments.keywords.is_empty() =>
            {
                if self.python_mode {
                    self.check_builtin(module, "next", env, line)?;
                    self.check_builtin(module, "iter", env, line)?;
                }
                let (raw_e, raw_t) =
                    self.lower_expr(module, &iter_call.arguments.args[0], env, None)?;
                let (iter_e, iter_t) = self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_t, line)?;
                let (seq_e, elem_ty) = match iter_t {
                    Type::Seq(inner) => (iter_e, *inner),
                    Type::Set(inner) => (Expr::SetToSeq(Box::new(iter_e)), *inner),
                    Type::Map(k, _) => (Expr::MapKeysSeq(Box::new(iter_e)), *k),
                    other => {
                        return Err(VerifyError::new(format!(
                            "line {line}: `next(iter(...))` requires sequence, set, or map, got `{}`",
                            other.dafny_name()
                        )));
                    }
                };
                if call.arguments.args.len() == 1 {
                    return Ok((
                        Expr::Index {
                            target: Box::new(seq_e),
                            index: Box::new(Expr::IntLit(0)),
                        },
                        elem_ty,
                    ));
                }
                let (def_e, def_t) =
                    self.lower_expr(module, &call.arguments.args[1], env, expected_ty)?;
                let res_ty = if def_t == Type::NoneOnly && !matches!(elem_ty, Type::Option(_)) {
                    Type::Option(Box::new(elem_ty.clone()))
                } else {
                    elem_ty.clone()
                };
                let tmp = self.fresh_local_name(env, "it");
                let head = self.coerce_expr(
                    Expr::Index {
                        target: Box::new(Expr::Var(tmp.clone())),
                        index: Box::new(Expr::IntLit(0)),
                    },
                    &elem_ty,
                    &res_ty,
                    line,
                )?;
                let def_c = self.coerce_next_default(def_e, &def_t, &res_ty, line)?;
                let select = |fallback| Expr::If {
                    cond: Box::new(Expr::BinOp {
                        op: BinOp::Gt,
                        left: Box::new(Expr::Len(Box::new(Expr::Var(tmp.clone())))),
                        right: Box::new(Expr::IntLit(0)),
                    }),
                    then_br: Box::new(head),
                    else_br: Box::new(fallback),
                };
                // The default is an argument, even when the iterator is nonempty.
                let body = if self.python_mode && def_t != Type::NoneOnly {
                    Expr::Let {
                        var: "next'default".into(),
                        val: Box::new(def_c),
                        body: Box::new(select(Expr::Var("next'default".into()))),
                    }
                } else {
                    select(def_c)
                };
                return Ok((
                    Expr::Let {
                        var: tmp,
                        val: Box::new(seq_e),
                        body: Box::new(body),
                    },
                    res_ty,
                ));
            }
            "next"
                if call.arguments.args.len() == 2
                    && call.arguments.keywords.is_empty()
                    && matches!(call.arguments.args[0], py::Expr::Generator(_)) =>
            {
                let py::Expr::Generator(gen_expr) = &call.arguments.args[0] else {
                    unreachable!()
                };
                return self.lower_next_call(module, gen_expr, &call.arguments.args[1], env, line);
            }
            "sum" if self.python_mode => {
                self.check_builtin(module, callee_name, env, line)?;
                return self.python_sum(module, call, env, line);
            }
            "sum" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                return self.lower_sum_call(module, &call.arguments.args[0], env, line);
            }
            "any" | "all"
                if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() =>
            {
                if self.python_mode {
                    self.check_builtin(module, callee_name, env, line)?;
                }
                let any = callee_name == "any";
                let arg = &call.arguments.args[0];
                if let py::Expr::Generator(generator) = arg {
                    return self.lower_any_all_call(module, generator, any, env, line);
                }
                if self.python_mode {
                    return self.collection_truth(module, arg, any, env, line);
                }
            }
            "ord"
                if self.python_mode
                    && call.arguments.args.len() == 1
                    && call.arguments.keywords.is_empty() =>
            {
                self.check_builtin(module, "ord", env, line)?;
                let (s, ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Str))?;
                let s = self.coerce_expr(s, &ty, &Type::Str, line)?;
                return Ok((
                    Expr::Call {
                        callee: "PyOrd".into(),
                        args: vec![s],
                    },
                    Type::Int,
                ));
            }
            "len" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                if self.python_mode
                    && let Some(n) =
                        self.utf16_length(module, &call.arguments.args[0], env, line)?
                {
                    return Ok((n, Type::Int));
                }
                let (arg_expr, ty) = self.lower_expr(module, &call.arguments.args[0], env, None)?;
                if let Some(length) =
                    self.container_union_cases(&arg_expr, &ty, Some(self.loc_at(module, line)))
                {
                    return Ok((length, Type::Int));
                }
                return Ok((Expr::Len(Box::new(arg_expr)), Type::Int));
            }
            "int" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                let (arg_expr, arg_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, None)?;
                return match arg_ty {
                    Type::Int => Ok((arg_expr, Type::Int)),
                    Type::Real => Ok((Expr::IntFromReal(Box::new(arg_expr)), Type::Int)),
                    Type::Bool => Ok((
                        Expr::If {
                            cond: Box::new(arg_expr),
                            then_br: Box::new(Expr::IntLit(1)),
                            else_br: Box::new(Expr::IntLit(0)),
                        },
                        Type::Int,
                    )),
                    other => Err(VerifyError::new(format!(
                        "line {line}: unsupported `int(...)` conversion from `{}`",
                        other.dafny_name()
                    ))),
                };
            }
            "float" if call.arguments.args.len() == 1 && call.arguments.keywords.is_empty() => {
                let (arg_expr, arg_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, None)?;
                return match arg_ty {
                    Type::Real => Ok((arg_expr, Type::Real)),
                    Type::Int => Ok((Expr::IntToReal(Box::new(arg_expr)), Type::Real)),
                    other => Err(VerifyError::new(format!(
                        "line {line}: unsupported `float(...)` conversion from `{}`",
                        other.dafny_name()
                    ))),
                };
            }
            "zip"
                if call.arguments.args.len() >= 2
                    && call
                        .arguments
                        .keywords
                        .iter()
                        .all(|k| k.arg.as_deref() == Some("strict")) =>
            {
                let mut seq_exprs = Vec::with_capacity(call.arguments.args.len());
                let mut elem_tys = Vec::with_capacity(call.arguments.args.len());
                let mut let_bindings: Vec<(String, Expr)> = Vec::new();
                let mut temp_env = env.clone();
                for (k, arg) in call.arguments.args.iter().enumerate() {
                    let (raw_e, raw_ty) = self.lower_expr(module, arg, env, None)?;
                    let (iter_e, iter_ty) =
                        self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_ty, line)?;
                    let Type::Seq(elem_ty) = iter_ty else {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "`zip(...)` argument {} must be a sequence, got `{}`",
                                k + 1,
                                iter_ty.dafny_name()
                            ),
                        ));
                    };
                    let bound_e = if is_cheap_scrutinee(&iter_e) {
                        iter_e
                    } else {
                        let tmp = self.fresh_local_name(&temp_env, &format!("zip_seq_{k}"));
                        temp_env.insert(tmp.clone(), tmp.clone(), Type::Seq(elem_ty.clone()));
                        let_bindings.push((tmp.clone(), iter_e));
                        Expr::Var(tmp)
                    };
                    seq_exprs.push(bound_e);
                    elem_tys.push(*elem_ty);
                }
                let strict_cond = self.lower_zip_strict_cond(module, call, env)?;
                let idx_var = self.fresh_index_name(&temp_env);
                let mut len_expr = Expr::Len(Box::new(seq_exprs[0].clone()));
                for s in &seq_exprs[1..] {
                    len_expr =
                        Expr::MinInt(Box::new(len_expr), Box::new(Expr::Len(Box::new(s.clone()))));
                }
                let tuple_body = Expr::TupleLit(
                    seq_exprs
                        .iter()
                        .map(|s| Expr::Index {
                            target: Box::new(s.clone()),
                            index: Box::new(Expr::Var(idx_var.clone())),
                        })
                        .collect(),
                );
                let mut res = Expr::SeqMap {
                    idx_var,
                    len: Box::new(len_expr),
                    body: Box::new(tuple_body),
                };
                if let Some(strict_assert) = build_zip_strict_assert(&seq_exprs, strict_cond) {
                    res = Expr::Assert {
                        expr: strict_assert,
                        body: Box::new(res),
                        loc: Some(self.loc_at(module, line)),
                    };
                }
                for (var, val) in let_bindings.into_iter().rev() {
                    res = Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(res),
                    };
                }
                return Ok((res, Type::Seq(Box::new(Type::Tuple(elem_tys)))));
            }
            "enumerate"
                if (call.arguments.args.len() == 1 || call.arguments.args.len() == 2)
                    && call
                        .arguments
                        .keywords
                        .iter()
                        .all(|k| k.arg.as_deref() == Some("start")) =>
            {
                let (raw_e, raw_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, None)?;
                let (iter_e, iter_ty) =
                    self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_ty, line)?;
                let (seq_e, elem_ty) = match iter_ty {
                    Type::Seq(inner) => (iter_e, *inner),
                    Type::Set(inner) => (Expr::SetToSeq(Box::new(iter_e)), *inner),
                    other => {
                        return Err(self.err_at(
                            module,
                            line,
                            format!(
                                "`enumerate(...)` iterable must be a sequence or set, got `{}`",
                                other.dafny_name()
                            ),
                        ));
                    }
                };
                let start_ast = call.arguments.args.get(1).or_else(|| {
                    call.arguments
                        .keywords
                        .iter()
                        .find(|k| k.arg.as_deref() == Some("start"))
                        .map(|k| &k.value)
                });
                let start_expr = if let Some(sa) = start_ast {
                    let (se, st) = self.lower_expr(module, sa, env, Some(&Type::Int))?;
                    self.coerce_expr(se, &st, &Type::Int, line)?
                } else {
                    Expr::IntLit(0)
                };
                let idx_var = self.fresh_index_name(env);
                let idx_val = if matches!(start_expr, Expr::IntLit(0)) {
                    Expr::Var(idx_var.clone())
                } else {
                    Expr::BinOp {
                        op: BinOp::Add,
                        left: Box::new(start_expr),
                        right: Box::new(Expr::Var(idx_var.clone())),
                    }
                };
                let (binding, seq_ref) = if is_cheap_scrutinee(&seq_e) {
                    (None, seq_e)
                } else {
                    let tmp = self.fresh_local_name(env, "enum_seq");
                    (Some((tmp.clone(), seq_e)), Expr::Var(tmp))
                };
                let map_expr = Expr::SeqMap {
                    idx_var: idx_var.clone(),
                    len: Box::new(Expr::Len(Box::new(seq_ref.clone()))),
                    body: Box::new(Expr::TupleLit(vec![
                        idx_val,
                        Expr::Index {
                            target: Box::new(seq_ref),
                            index: Box::new(Expr::Var(idx_var)),
                        },
                    ])),
                };
                let res = match binding {
                    Some((var, val)) => Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(map_expr),
                    },
                    None => map_expr,
                };
                return Ok((
                    res,
                    Type::Seq(Box::new(Type::Tuple(vec![Type::Int, elem_ty]))),
                ));
            }
            "min" | "max"
                if call.arguments.args.len() == 1
                    && call.arguments.keywords.len() == 1
                    && call.arguments.keywords[0]
                        .arg
                        .as_ref()
                        .is_some_and(|k| k.as_str() == "key") =>
            {
                return self.lower_max_by_call(
                    module,
                    &call.arguments.args[0],
                    &call.arguments.keywords[0].value,
                    callee_name == "min",
                    env,
                    line,
                );
            }
            "min" | "max"
                if call.arguments.args.len() == 1
                    && (call.arguments.keywords.is_empty()
                        || (call.arguments.keywords.len() == 1
                            && call.arguments.keywords[0]
                                .arg
                                .as_ref()
                                .is_some_and(|k| k.as_str() == "default"))) =>
            {
                let default_ast = call.arguments.keywords.first().map(|kw| &kw.value);
                return self.lower_min_max_seq_call(
                    module,
                    &call.arguments.args[0],
                    callee_name == "min",
                    default_ast,
                    env,
                    line,
                );
            }
            "min" | "max"
                if call.arguments.args.len() >= 2 && call.arguments.keywords.is_empty() =>
            {
                let is_min = callee_name == "min";
                let mut lowered = Vec::with_capacity(call.arguments.args.len());
                let mut any_real = false;
                let mut first_int_like: Option<Type> = None;
                for arg in &call.arguments.args {
                    let (e, ty) = self.lower_expr(module, arg, env, None)?;
                    match ty {
                        Type::Int | Type::Date | Type::DateTime | Type::TimeDelta => {
                            if first_int_like.is_none() {
                                first_int_like = Some(ty.clone());
                            }
                        }
                        Type::Real => any_real = true,
                        other => {
                            return Err(self.err_at(
                                module,
                                line,
                                format!(
                                    "`{callee_name}(...)` requires int, float, date, datetime, or timedelta, got `{}`",
                                    other.dafny_name()
                                ),
                            ));
                        }
                    }
                    lowered.push((e, ty));
                }
                let res_ty = if any_real {
                    Type::Real
                } else {
                    first_int_like.unwrap_or(Type::Int)
                };
                let mut iter = lowered.into_iter().map(|(e, ty)| {
                    if any_real && ty == Type::Int {
                        Expr::IntToReal(Box::new(e))
                    } else {
                        e
                    }
                });
                let mut acc = iter.next().unwrap();
                for next in iter {
                    acc = match (is_min, any_real) {
                        (true, false) => Expr::MinInt(Box::new(acc), Box::new(next)),
                        (false, false) => Expr::MaxInt(Box::new(acc), Box::new(next)),
                        (true, true) => Expr::MinReal(Box::new(acc), Box::new(next)),
                        (false, true) => Expr::MaxReal(Box::new(acc), Box::new(next)),
                    };
                }
                return Ok((acc, res_ty));
            }
            "isinstance"
                if call.arguments.args.len() == 2 && call.arguments.keywords.is_empty() =>
            {
                if self.python_mode {
                    self.check_builtin(module, "isinstance", env, line)?;
                }
                return self.lower_isinstance(
                    module,
                    &call.arguments.args[0],
                    &call.arguments.args[1],
                    env,
                    line,
                );
            }
            _ => {}
        }

        // Workspace class (dataclass/enum constructor), stdlib function, or workspace function call
        match self.loader.resolve_symbol(module, callee_name)? {
            Some(ResolvedSymbol::Stdlib(fqn)) => {
                if fqn == "types.MappingProxyType"
                    && call.arguments.args.len() == 1
                    && call.arguments.keywords.is_empty()
                {
                    return self.lower_expr(module, &call.arguments.args[0], env, expected_ty);
                }
                if matches!(fqn.as_str(), "math.ceil" | "math.floor") {
                    return self.math_bound(module, call, env, line, fqn == "math.floor");
                }
                if fqn == "dataclasses.replace" {
                    return self.lower_dataclasses_replace(module, call, env, line);
                }
                if fqn == "datetime.timedelta" {
                    return self.lower_timedelta_ctor(module, call, env, line);
                }
                if fqn == "datetime.time" {
                    return self.lower_time_ctor(module, call, env, line);
                }
                if fqn == "decimal.Decimal" {
                    return self.lower_decimal_ctor(module, call, env, line);
                }
                if fqn == "uuid.uuid5" {
                    return self.lower_uuid5_call(module, call, env, line);
                }
                Err(self.err_node(
                    module,
                    call.range(),
                    format!("unsupported stdlib call `{fqn}(...)`"),
                ))
            }
            Some(ResolvedSymbol::Class {
                module: def_mod,
                stmt_idx,
            }) => {
                // Resolve erased generic constructors against the surrounding
                // return annotation only when it selects exactly one variant.
                let candidates = match expected_ty {
                    Some(Type::Union(u)) => self
                        .union_indices
                        .get(u)
                        .map_or(&[] as &[Type], |i| self.unions[*i].member_types.as_slice()),
                    Some(ty) => std::slice::from_ref(ty),
                    None => &[],
                };
                let mut records = candidates.iter().filter(|ty| matches!(ty, Type::Dataclass(name)
                    if self.dataclass_meta.get(name).is_some_and(|dc| dc.module == def_mod && dc.class_stmt_idx == stmt_idx && !dc.type_args.is_empty())));
                let ty = if self.python_mode
                    && let Some(record) = records.next()
                    && records.next().is_none()
                {
                    record.clone()
                } else {
                    self.register_class_type(&def_mod, stmt_idx)?
                };
                if let Type::Enum(enum_name) = ty {
                    return self.lower_enum_cast_call(module, &enum_name, call, env, line);
                }
                let Type::Dataclass(dc_name) = ty else {
                    return Err(VerifyError::new(format!(
                        "line {line}: cannot call non-dataclass type `{callee_name}`"
                    )));
                };
                self.lower_record_ctor(module, line, env, &dc_name, &call.arguments)
            }
            Some(ResolvedSymbol::Function {
                module: def_mod,
                stmt_idx,
            }) => {
                let meta = self.register_fn_sig(&def_mod, callee_name, stmt_idx)?;
                if meta.is_method {
                    return Err(VerifyError::new(format!(
                        "line {line}: method `{callee_name}` cannot be called inside a nested expression; bind its result to a local variable"
                    )));
                }
                let (meta, args) = self.bind_helper(module, callee_name, meta, call, env, line)?;
                Ok((
                    Expr::Call {
                        callee: meta.name,
                        args,
                    },
                    meta.ret_ty,
                ))
            }
            Some(ResolvedSymbol::Constant {
                module: def_mod,
                stmt_idx,
            }) if self.python_mode && !env.vars.contains_key(callee_name) => {
                self.loader.get(module).require_unique(callee_name)?;
                if let Some(base) = self.primitive_newtype(&def_mod, stmt_idx)?
                    && let [arg] = call.arguments.args.as_ref()
                    && call.arguments.keywords.is_empty()
                {
                    let (value, actual) = self.lower_expr(module, arg, env, None)?;
                    if actual == base {
                        return Ok((value, actual));
                    }
                }
                Err(self.err_node(module, call.range(), "unsupported constant or NewType call"))
            }
            _ => Err(VerifyError::new(format!(
                "line {line}: unresolved callable `{callee_name}` in `{module}`"
            ))),
        }
    }

    pub(super) fn check_builtin(
        &self,
        module: &str,
        name: &str,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(), VerifyError> {
        let pm = self.loader.get(module);
        pm.require_unique(name)?;
        if env.vars.contains_key(name)
            || env.local_fns.contains_key(name)
            || pm.functions.contains_key(name)
            || pm.imports.contains_key(name)
            || pm.classes.contains_key(name)
            || pm.constants.contains_key(name)
            || pm.type_aliases.contains_key(name)
            || pm.module_imports.contains_key(name)
        {
            return Err(self.err_at(module, line, format!("shadowed builtin {name}")));
        }
        Ok(())
    }

    fn mapping_class(
        &self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
    ) -> Result<bool, VerifyError> {
        let pm = self.loader.get(module);
        let Some(path) = expr_path(expr) else {
            return Ok(false);
        };
        let base = path.split('.').next().unwrap_or(&path);
        if env.vars.contains_key(base) || env.local_fns.contains_key(base) {
            return Ok(false);
        }
        let imported = pm.imported_call(expr, env, "collections.abc", "Mapping")
            || pm.imported_call(expr, env, "typing", "Mapping")
            || path == "collections.abc.Mapping"
                && pm
                    .module_imports
                    .get(base)
                    .is_some_and(|s| s == "collections.abc");
        if imported {
            pm.require_unique(base)?;
        }
        Ok(imported)
    }

    pub(super) fn check_dynamic_key(
        &self,
        module: &str,
        line: usize,
        key_ty: &Type,
        actual: &Type,
    ) -> Result<(), VerifyError> {
        if self.python_mode
            && matches!(key_ty,Type::Opaque(n) if n=="PyObject")
            && *actual != Type::Str
        {
            return Err(self.err_at(module, line, "opaque mapping lookup requires a string key"));
        }
        Ok(())
    }

    /// Python accepts tuples and PEP 604 unions as classinfo. Keep those
    /// separate from value unions, whose variants must be tested individually.
    fn isinstance_targets(
        &mut self,
        module: &str,
        ty: &py::Expr,
        subject: &Type,
        env: &LocalEnv,
    ) -> Result<Vec<Type>, VerifyError> {
        let mut pending = vec![(ty, false)];
        let mut targets = Vec::new();
        while let Some((node, inside_union)) = pending.pop() {
            match node {
                py::Expr::Tuple(t) if !inside_union => {
                    pending.extend(t.elts.iter().rev().map(|elt| (elt, false)));
                }
                py::Expr::BinOp(b) if b.op == py::Operator::BitOr => {
                    pending.push((&b.right, true));
                    pending.push((&b.left, true));
                }
                py::Expr::NoneLiteral(_) if inside_union => targets.push(Type::NoneOnly),
                py::Expr::Name(n)
                    if self.python_mode
                        && n.id.as_str() == "cls"
                        && let Some(owner) = &env.current_cls =>
                {
                    if env.vars.contains_key("cls")
                        || env.local_fns.contains_key("cls")
                        || self.record_tag(owner).is_none()
                    {
                        return Err(self.err_node(
                            module,
                            node.range(),
                            "unsupported or shadowed classmethod receiver",
                        ));
                    }
                    targets.push(Type::Dataclass(owner.clone()));
                }
                _ if self.python_mode && self.mapping_class(module, node, env)? => {
                    let inner = match subject {
                        Type::Option(t) => t.as_ref(),
                        other => other,
                    };
                    match inner {
                        Type::Opaque(n) if n == "PyObject" => {
                            let obj = Box::new(inner.clone());
                            targets.push(Type::Map(obj.clone(), obj));
                        }
                        Type::Map(..) => targets.push(inner.clone()),
                        Type::Union(name) if self.union_indices.contains_key(name) => {
                            let variants = &self.unions[self.union_indices[name]].member_types;
                            if variants
                                .iter()
                                .any(|ty| matches!(ty, Type::Opaque(_) | Type::Dataclass(_)))
                            {
                                return Err(self.err_node(
                                    module,
                                    node.range(),
                                    "ambiguous Mapping union",
                                ));
                            }
                            targets.extend(
                                variants
                                    .iter()
                                    .filter(|ty| matches!(ty, Type::Map(..)))
                                    .cloned(),
                            );
                        }
                        Type::Bool
                        | Type::Str
                        | Type::Int
                        | Type::Real
                        | Type::Bytes
                        | Type::NoneOnly
                        | Type::Seq(_)
                        | Type::Set(_)
                        | Type::Tuple(_) => {}
                        _ => {
                            return Err(self.err_node(
                                module,
                                node.range(),
                                "unknown Mapping implementation",
                            ));
                        }
                    }
                }
                py::Expr::Name(n)
                    if self.python_mode && matches!(n.id.as_str(), "list" | "dict") =>
                {
                    if self
                        .loader
                        .get(module)
                        .require_unique(n.id.as_str())
                        .is_err()
                        || env.vars.contains_key(n.id.as_str())
                        || env.local_fns.contains_key(n.id.as_str())
                        || self.loader.resolve_symbol(module, n.id.as_str())?.is_some()
                    {
                        return Err(self.err_node(
                            module,
                            node.range(),
                            "shadowed runtime container class",
                        ));
                    }
                    if n.id.as_str() == "dict"
                        && Self::dynamic_object(subject)
                        && matches!(ty, py::Expr::Name(_))
                    {
                        let obj = Box::new(Type::Opaque("PyObject".into()));
                        targets.push(Type::Map(obj.clone(), obj));
                        continue;
                    }
                    if n.id.as_str() == "list" && Self::dynamic_object(subject) {
                        targets.push(Type::Seq(Box::new(Type::Opaque("PyObject".into()))));
                        continue;
                    }
                    let inner = match subject {
                        Type::Option(t) => t.as_ref(),
                        other => other,
                    };
                    let spec = match inner {
                        Type::Union(name) => self.union_indices.get(name).map(|&i| &self.unions[i]),
                        _ => None,
                    };
                    let Some(spec) = spec.filter(|s| s.concrete_containers) else {
                        return Err(self.err_node(module, node.range(),
                            "runtime list/dict test requires a union with explicit list/dict variants"));
                    };
                    targets.extend(
                        spec.member_types
                            .iter()
                            .filter(|t| {
                                matches!(
                                    (n.id.as_str(), t),
                                    ("list", Type::Seq(_)) | ("dict", Type::Map(_, _))
                                )
                            })
                            .cloned(),
                    );
                }
                py::Expr::Name(n)
                    if self.python_mode
                        && (env.vars.contains_key(n.id.as_str())
                            || env.local_fns.contains_key(n.id.as_str())) =>
                {
                    return Err(self.err_node(
                        module,
                        node.range(),
                        "shadowed runtime isinstance target",
                    ));
                }
                _ => {
                    if self.python_mode
                        && let py::Expr::Name(n) = node
                        && matches!(n.id.as_str(), "int" | "str" | "bool" | "float")
                    {
                        self.check_builtin(
                            module,
                            n.id.as_str(),
                            env,
                            self.loader
                                .get(module)
                                .line_index
                                .line_of(n.range().start().to_usize()),
                        )?;
                    }
                    if self.python_mode
                        && let Some(matches) = self.finilei_targets(module, node, subject, env)?
                    {
                        targets.extend(matches);
                        continue;
                    }
                    let target = self.lower_type(module, node)?;
                    if self.python_mode
                        && (!matches!(node, py::Expr::Name(_) | py::Expr::Attribute(_))
                            || (matches!(target, Type::Int | Type::Str | Type::Bool)
                                && !matches!(node, py::Expr::Name(n) if matches!(n.id.as_str(), "int" | "str" | "bool")))
                            || matches!(target, Type::Union(_) | Type::Option(_) | Type::Opaque(_)))
                    {
                        return Err(self.err_node(
                            module,
                            node.range(),
                            "unsupported runtime isinstance target",
                        ));
                    }
                    targets.push(target);
                }
            }
        }
        Ok(targets)
    }

    pub(super) fn lower_isinstance(
        &mut self,
        module: &str,
        obj_ast: &py::Expr,
        ty_ast: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let (obj_expr, obj_ty) = self.lower_expr(module, obj_ast, env, None)?;
        // A Mapping guard projects the payload but the original container
        // still carries the discriminator needed for a later dict test.
        if self.python_mode
            && let py::Expr::Name(n) = ty_ast
            && matches!(n.id.as_str(), "dict" | "list")
            && let Expr::UnionUnwrap {
                target,
                union_name,
                ctor_name,
                ..
            } = &obj_expr
            && union_name == "PyObject"
        {
            self.check_builtin(module, n.id.as_str(), env, line)?;
            self.check_helper_name(module, n.id.as_str(), ty_ast.range())?;
            let test = match (n.id.as_str(), ctor_name.as_str()) {
                ("dict", "PyMapping") => Expr::FieldAccess {
                    target: target.clone(),
                    field: "py_is_dict".into(),
                },
                ("list", "PyList") => Expr::BoolLit(true),
                _ => Expr::BoolLit(false),
            };
            return Ok((test, Type::Bool));
        }
        let target_tys = self.isinstance_targets(module, ty_ast, &obj_ty, env)?;
        // A constant type-test result must not discard constructor checks.
        let narrowed_name = obj_ast
            .as_name_expr()
            .is_some_and(|n| env.narrowed_variant.contains_key(n.id.as_str()));
        let (obj_expr, binding) =
            if self.python_mode && !narrowed_name && !is_cheap_scrutinee(&obj_expr) {
                let name = self.fresh_local_name(env, "checked_subject");
                (Expr::Var(name.clone()), Some((name, obj_expr)))
            } else {
                (obj_expr, None)
            };
        let mut checks = Vec::with_capacity(target_tys.len());
        for tty in target_tys {
            let check = self.build_isinstance_check(&obj_expr, &obj_ty, &tty, line)?;
            checks.push(check);
        }
        let mut iter = checks.into_iter();
        let mut acc = iter.next().unwrap_or(Expr::BoolLit(false));
        for next in iter {
            acc = Expr::BinOp {
                op: BinOp::Or,
                left: Box::new(acc),
                right: Box::new(next),
            };
        }
        // All dicts are mappings. Only the concrete dict check needs the
        // extra discriminator, guarded by presence and the mapping tag.
        if self.python_mode
            && Self::dynamic_object(&obj_ty)
            && matches!(ty_ast, py::Expr::Name(n) if n.id.as_str() == "dict")
        {
            let value = if matches!(obj_ty, Type::Option(_)) {
                Expr::OptionValue(Box::new(obj_expr))
            } else {
                obj_expr
            };
            acc = Expr::BinOp {
                op: BinOp::And,
                left: Box::new(acc),
                right: Box::new(Expr::FieldAccess {
                    target: Box::new(value),
                    field: "py_is_dict".into(),
                }),
            };
        }
        if let Some((var, val)) = binding {
            acc = Expr::Let {
                var,
                val: Box::new(val),
                body: Box::new(acc),
            };
        }
        Ok((acc, Type::Bool))
    }

    pub(super) fn is_python_subtype(&self, sub: &Type, sup: &Type) -> bool {
        if sub == sup {
            return true;
        }
        match (sub, sup) {
            (Type::Bool, Type::Int) => true,
            (Type::DateTime, Type::Date) => true,
            (Type::Enum(name), Type::Str) => self.is_str_enum(name),
            (Type::Enum(name), Type::Int) => self.is_int_enum(name),
            _ => false,
        }
    }

    // The remaining object domain is open. Only emit tags that have an
    // explicit payload in the Python-mode PyObject datatype.
    fn object_tag(&self, target: &Type) -> Option<String> {
        match target {
            Type::Map(key, val)
                if matches!(key.as_ref(), Type::Opaque(n) if n=="PyObject") && key == val =>
            {
                Some("PyMapping".into())
            }
            Type::Str => Some("PyText".into()),
            Type::Bool => Some("PyBool".into()),
            Type::NoneOnly => Some("PyNull".into()),
            Type::Seq(inner) if matches!(inner.as_ref(), Type::Opaque(n) if n == "PyObject") => {
                Some("PyList".into())
            }
            Type::Dataclass(name) => self.record_tag(name),
            _ => None,
        }
    }

    pub(super) fn record_tag(&self, name: &str) -> Option<String> {
        let meta = self.dataclass_meta.get(name)?;
        let pm = self.loader.modules.get(&meta.module)?;
        let py::Stmt::ClassDef(class) = pm.stmts.get(meta.class_stmt_idx)? else {
            return None;
        };
        // One tag represents exactly one concrete, non-generic class.
        // Inheritance and custom metaclasses can make isinstance overlap.
        if class.arguments.is_some() || class.type_params.is_some() || !is_dataclass(class) {
            return None;
        }
        let [decorator] = class.decorator_list.as_slice() else {
            return None;
        };
        let call = decorator.expression.as_call_expr()?;
        let factory = call.func.as_name_expr()?.id.as_str();
        pm.require_unique(factory).ok()?;
        let import = pm.imports.get(factory)?;
        if import.module != "dataclasses"
            || import.name != "dataclass"
            || !call.arguments.keywords.iter().any(|kw| {
                kw.arg.as_deref() == Some("frozen")
                    && matches!(&kw.value, py::Expr::BooleanLiteral(b) if b.value)
            })
        {
            return None;
        }
        Some(format!("PyRecord'{name}"))
    }

    pub(super) fn build_isinstance_check(
        &self,
        obj_expr: &Expr,
        obj_ty: &Type,
        target_ty: &Type,
        _line: usize,
    ) -> Result<Expr, VerifyError> {
        // str includes StrEnum instances. After a string projection the
        // exact class cannot be reconstructed from the text alone.
        if self.python_mode
            && matches!(target_ty, Type::Enum(name) if self.is_str_enum(name))
            && (*obj_ty == Type::Str
                || matches!(obj_ty, Type::Union(u)
                if self.union_indices.get(u).is_some_and(|&i| self.unions[i].member_types.contains(&Type::Str))))
        {
            return Err(VerifyError::new(format!(
                "line {_line}: cannot recover StrEnum identity from text"
            )));
        }
        if self.python_mode && matches!(obj_ty, Type::Callable { .. }) {
            return Err(VerifyError::new(format!(
                "line {_line}: cannot inspect the runtime class of a callback"
            )));
        }
        if self.python_mode && matches!(obj_ty, Type::Opaque(_)) {
            // A bool satisfies isinstance(x, int), but remains a bool.
            // Test both tags without narrowing the value to a plain integer.
            if matches!(obj_ty, Type::Opaque(name) if name == "PyObject") && *target_ty == Type::Int
            {
                let tag = |ctor: &str| {
                    Box::new(Expr::UnionVariantTest {
                        target: Box::new(obj_expr.clone()),
                        union_name: "PyObject".into(),
                        ctor_name: ctor.into(),
                    })
                };
                return Ok(Expr::BinOp {
                    op: BinOp::Or,
                    left: tag("PyInteger"),
                    right: tag("PyBool"),
                });
            }
            if matches!(obj_ty, Type::Opaque(name) if name == "PyObject")
                && let Some(tag) = self.object_tag(target_ty)
            {
                return Ok(Expr::UnionVariantTest {
                    target: Box::new(obj_expr.clone()),
                    union_name: "PyObject".into(),
                    ctor_name: tag,
                });
            }
            return Err(VerifyError::new(format!(
                "line {_line}: cannot determine the runtime class of an opaque value"
            )));
        }
        if matches!(obj_ty, Type::Option(_)) && *target_ty == Type::NoneOnly {
            if self.python_mode && Self::dynamic_object(obj_ty) {
                // dict.get() returns None both for missing keys and for
                // present values that are themselves None.
                return Ok(Expr::BinOp {
                    op: BinOp::Or,
                    left: Box::new(Expr::OptionIsNone(Box::new(obj_expr.clone()))),
                    right: Box::new(Expr::UnionVariantTest {
                        target: Box::new(Expr::OptionValue(Box::new(obj_expr.clone()))),
                        union_name: "PyObject".into(),
                        ctor_name: "PyNull".into(),
                    }),
                });
            }
            return Ok(Expr::OptionIsNone(Box::new(obj_expr.clone())));
        }
        if self.is_python_subtype(obj_ty, target_ty) {
            return Ok(Expr::BoolLit(true));
        }
        match obj_ty {
            Type::Union(union_name) => {
                if let Some(&uidx) = self.union_indices.get(union_name) {
                    if self.python_mode
                        && self.unions[uidx]
                            .member_types
                            .iter()
                            .any(|m| matches!(m, Type::Opaque(_) | Type::Callable { .. }))
                    {
                        return Err(VerifyError::new(format!(
                            "line {_line}: cannot determine the runtime class of an opaque union member"
                        )));
                    }
                    let matching: Vec<Expr> = self.unions[uidx]
                        .member_types
                        .iter()
                        .filter(|m| self.is_python_subtype(m, target_ty))
                        .map(|m| Expr::UnionVariantTest {
                            target: Box::new(obj_expr.clone()),
                            union_name: union_name.clone(),
                            ctor_name: m.union_member_name(),
                        })
                        .collect();
                    if let Some((first, rest)) = matching.split_first() {
                        let mut acc = first.clone();
                        for next in rest {
                            acc = Expr::BinOp {
                                op: BinOp::Or,
                                left: Box::new(acc),
                                right: Box::new(next.clone()),
                            };
                        }
                        return Ok(acc);
                    }
                }
                Ok(Expr::BoolLit(false))
            }
            Type::Option(inner) => {
                let inner_check = self.build_isinstance_check(
                    &Expr::OptionValue(Box::new(obj_expr.clone())),
                    inner,
                    target_ty,
                    _line,
                )?;
                if inner_check == Expr::BoolLit(true) {
                    Ok(Expr::OptionIsSome(Box::new(obj_expr.clone())))
                } else if inner_check == Expr::BoolLit(false) {
                    Ok(Expr::BoolLit(false))
                } else {
                    Ok(Expr::BinOp {
                        op: BinOp::And,
                        left: Box::new(Expr::OptionIsSome(Box::new(obj_expr.clone()))),
                        right: Box::new(inner_check),
                    })
                }
            }
            _ => Ok(Expr::BoolLit(false)),
        }
    }

    // A positive multi-class test closes an otherwise open object domain
    // only inside that branch. Each projection, including the final one,
    // still requires Dafny to prove its PyObject discriminator.
    fn narrow_object_group(
        &mut self,
        subject: Expr,
        ty: Type,
        targets: Vec<Type>,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let mut members = Vec::new();
        for target in targets {
            if !matches!(target, Type::Dataclass(_) | Type::Str | Type::Bool)
                || self.object_tag(&target).is_none()
            {
                return Ok(None);
            }
            if !members.contains(&target) {
                members.push(target);
            }
        }
        if members.len() < 2 {
            return Ok(None);
        }
        let subject = if matches!(ty, Type::Option(_)) {
            Expr::OptionValue(Box::new(subject))
        } else {
            subject
        };
        // Reuse a declared union even when the guard lists classes in a
        // different order. Otherwise construct a narrower, anonymous union.
        let union = if let Some(spec) = self.unions.iter().find(|s| {
            s.member_types.len() == members.len()
                && members.iter().all(|m| s.member_types.contains(m))
        }) {
            Type::Union(spec.name.clone())
        } else {
            self.intern_union(members.clone(), None, false, false)?
        };
        let Type::Union(ref name) = union else {
            return Ok(None);
        };
        let mut result = None;
        for member in members.into_iter().rev() {
            let tag = self.object_tag(&member).expect("checked dynamic tag");
            let payload = Expr::UnionUnwrap {
                target: Box::new(subject.clone()),
                union_name: "PyObject".into(),
                ctor_name: tag.clone(),
                field_name: String::new(),
                is_merged: false,
            };
            let wrapped = Expr::UnionWrap {
                union_name: name.clone(),
                ctor_name: member.union_member_name(),
                qualified: true,
                args: vec![payload],
            };
            result = Some(match result {
                None => wrapped,
                Some(other) => Expr::If {
                    cond: Box::new(Expr::UnionVariantTest {
                        target: Box::new(subject.clone()),
                        union_name: "PyObject".into(),
                        ctor_name: tag,
                    }),
                    then_br: Box::new(wrapped),
                    else_br: Box::new(other),
                },
            });
        }
        Ok(result.map(|expr| (expr, union)))
    }

    pub(super) fn apply_isinstance_narrowing(
        &mut self,
        module: &str,
        test: &py::Expr,
        orig_env: &LocalEnv,
        target_env: &mut LocalEnv,
    ) -> Result<(), VerifyError> {
        match test {
            py::Expr::Call(call)
                if matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "isinstance")
                    && call.arguments.args.len() == 2
                    && call.arguments.keywords.is_empty() =>
            {
                let obj_ast = &call.arguments.args[0];
                let ty_ast = &call.arguments.args[1];
                if let Some(path) = expr_path(obj_ast)
                    && let Ok((obj_expr, obj_ty)) = self.lower_expr(module, obj_ast, orig_env, None)
                    && let Ok(targets) = self.isinstance_targets(module, ty_ast, &obj_ty, orig_env)
                {
                    let [target] = targets.as_slice() else {
                        if self.python_mode
                            && Self::dynamic_object(&obj_ty)
                            && let Some(group) =
                                self.narrow_object_group(obj_expr, obj_ty, targets)?
                        {
                            target_env.narrowed_groups.insert(path, group);
                        }
                        return Ok(());
                    };
                    let target_ty = target.clone();
                    if self.python_mode
                        && Self::dynamic_object(&obj_ty)
                        && let Some(tag) = self.object_tag(target)
                        && *target != Type::NoneOnly
                    {
                        let target_expr = if matches!(obj_ty, Type::Option(_)) {
                            Expr::OptionValue(Box::new(obj_expr))
                        } else {
                            obj_expr
                        };
                        target_env.narrowed_variant.insert(
                            path,
                            VariantNarrowing {
                                target_expr,
                                union_name: "PyObject".into(),
                                ctor_name: tag,
                                variant_ty: target_ty,
                            },
                        );
                        return Ok(());
                    }
                    match obj_ty {
                        Type::Union(union_name) => {
                            if let Some(&uidx) = self.union_indices.get(&union_name) {
                                let matching: Vec<&Type> = self.unions[uidx]
                                    .member_types
                                    .iter()
                                    .filter(|m| self.is_python_subtype(m, &target_ty))
                                    .collect();
                                if matching.len() == 1 && matching[0] == &target_ty {
                                    target_env.narrowed_variant.insert(
                                        path,
                                        VariantNarrowing {
                                            target_expr: obj_expr,
                                            union_name,
                                            ctor_name: target_ty.union_member_name(),
                                            variant_ty: target_ty,
                                        },
                                    );
                                }
                            }
                        }
                        Type::Option(inner) => match inner.as_ref() {
                            Type::Union(union_name) => {
                                if let Some(&uidx) = self.union_indices.get(union_name) {
                                    let matching: Vec<&Type> = self.unions[uidx]
                                        .member_types
                                        .iter()
                                        .filter(|m| self.is_python_subtype(m, &target_ty))
                                        .collect();
                                    if matching.len() == 1 && matching[0] == &target_ty {
                                        target_env.narrowed_variant.insert(
                                            path,
                                            VariantNarrowing {
                                                target_expr: Expr::OptionValue(Box::new(obj_expr)),
                                                union_name: union_name.clone(),
                                                ctor_name: target_ty.union_member_name(),
                                                variant_ty: target_ty,
                                            },
                                        );
                                    }
                                }
                            }
                            other if self.is_python_subtype(other, &target_ty) => {
                                target_env.narrowed_some.insert(path);
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                }
            }
            py::Expr::Compare(c)
                if c.ops.len() == 1
                    && c.operands.len() == 2
                    && matches!(c.ops[0], py::CmpOp::Is | py::CmpOp::Eq) =>
            {
                if let Some(p) = expr_path(&c.operands[0])
                    && let Ok((_, Type::Option(_))) =
                        self.lower_expr(module, &c.operands[0], orig_env, None)
                    && let Ok((_, rhs_ty)) = self.lower_expr(module, &c.operands[1], orig_env, None)
                    && !matches!(rhs_ty, Type::Option(_) | Type::NoneOnly)
                {
                    target_env.narrowed_some.insert(p);
                } else if let Some(p) = expr_path(&c.operands[1])
                    && let Ok((_, Type::Option(_))) =
                        self.lower_expr(module, &c.operands[1], orig_env, None)
                    && let Ok((_, lhs_ty)) = self.lower_expr(module, &c.operands[0], orig_env, None)
                    && !matches!(lhs_ty, Type::Option(_) | Type::NoneOnly)
                {
                    target_env.narrowed_some.insert(p);
                }
            }
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => {
                self.apply_negative_isinstance_narrowing(module, &u.operand, orig_env, target_env)?;
            }
            py::Expr::BoolOp(b) if b.op == py::BoolOp::And => {
                for v in &b.values {
                    self.apply_isinstance_narrowing(module, v, orig_env, target_env)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn apply_negative_isinstance_narrowing(
        &mut self,
        module: &str,
        test: &py::Expr,
        orig_env: &LocalEnv,
        target_env: &mut LocalEnv,
    ) -> Result<(), VerifyError> {
        match test {
            py::Expr::Call(call)
                if matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "isinstance")
                    && call.arguments.args.len() == 2
                    && call.arguments.keywords.is_empty() =>
            {
                let obj_ast = &call.arguments.args[0];
                let ty_ast = &call.arguments.args[1];
                if let Some(path) = expr_path(obj_ast)
                    && let Ok((obj_expr, obj_ty)) = self.lower_expr(module, obj_ast, orig_env, None)
                    && let Ok(target_tys) =
                        self.isinstance_targets(module, ty_ast, &obj_ty, orig_env)
                {
                    match obj_ty {
                        Type::Union(union_name) => {
                            if let Some(&uidx) = self.union_indices.get(&union_name) {
                                target_env
                                    .excluded_variants
                                    .entry(path.clone())
                                    .or_default()
                                    .extend(target_tys);
                                let excluded = &target_env.excluded_variants[&path];
                                let remaining: Vec<Type> = self.unions[uidx]
                                    .member_types
                                    .iter()
                                    .filter(|m| !excluded.contains(*m))
                                    .cloned()
                                    .collect();
                                if remaining.len() == 1 {
                                    let rem_ty = remaining.into_iter().next().unwrap();
                                    target_env.narrowed_variant.insert(
                                        path,
                                        VariantNarrowing {
                                            target_expr: obj_expr,
                                            union_name,
                                            ctor_name: rem_ty.union_member_name(),
                                            variant_ty: rem_ty,
                                        },
                                    );
                                }
                            }
                        }
                        Type::Option(inner) => {
                            if let Type::Union(union_name) = inner.as_ref()
                                && self.union_indices.contains_key(union_name)
                            {
                                target_env
                                    .excluded_variants
                                    .entry(path)
                                    .or_default()
                                    .extend(target_tys);
                            }
                        }
                        _ => {}
                    }
                }
            }
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => {
                self.apply_isinstance_narrowing(module, &u.operand, orig_env, target_env)?;
            }
            py::Expr::BoolOp(b) if b.op == py::BoolOp::Or => {
                for v in &b.values {
                    self.apply_negative_isinstance_narrowing(module, v, orig_env, target_env)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    // Compile the portable numeric subset to slices of one ISO rendering.
    // Avoid host locale, libc-specific flags and repeated receiver evaluation.
    fn numeric_date_format(format: &str, iso: &str) -> Option<Expr> {
        let mut chars = format.chars();
        let mut literal = String::new();
        let mut parts = Vec::new();
        while let Some(c) = chars.next() {
            if !c.is_ascii() || c.is_ascii_control() {
                return None;
            }
            if c != '%' {
                literal.push(c);
                continue;
            }
            let (start, end) = match chars.next()? {
                '%' => {
                    literal.push('%');
                    continue;
                }
                'Y' => (0, 4),
                'y' => (2, 4),
                'm' => (5, 7),
                'd' => (8, 10),
                _ => return None,
            };
            if !literal.is_empty() {
                parts.push(Expr::StrLit(std::mem::take(&mut literal)));
            }
            parts.push(Expr::Slice {
                target: Box::new(Expr::Var(iso.to_owned())),
                start: Some(Box::new(Expr::IntLit(start))),
                end: Some(Box::new(Expr::IntLit(end))),
            });
        }
        if !literal.is_empty() || parts.is_empty() {
            parts.push(Expr::StrLit(literal));
        }
        parts.into_iter().reduce(|left, right| Expr::BinOp {
            op: BinOp::Add,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    pub(super) fn format_value_as_str(&self, expr: Expr, ty: &Type) -> Expr {
        match ty {
            Type::Str => expr,
            Type::Int => Expr::IntToString(Box::new(expr)),
            Type::Real => Expr::RealToString(Box::new(expr)),
            Type::Uuid => Expr::UuidToString(Box::new(expr)),
            Type::Date => Expr::FormatDateIso(Box::new(expr)),
            Type::DateTime => Expr::IntToString(Box::new(expr)),
            Type::Enum(enum_name) => Expr::EnumValue {
                enum_name: enum_name.clone(),
                expr: Box::new(expr),
            },
            Type::Bool => Expr::If {
                cond: Box::new(expr),
                then_br: Box::new(Expr::StrLit("True".into())),
                else_br: Box::new(Expr::StrLit("False".into())),
            },
            Type::NoneOnly => Expr::StrLit("None".into()),
            Type::Option(inner) => {
                let inner_str =
                    self.format_value_as_str(Expr::OptionValue(Box::new(expr.clone())), inner);
                Expr::If {
                    cond: Box::new(Expr::OptionIsSome(Box::new(expr))),
                    then_br: Box::new(inner_str),
                    else_br: Box::new(Expr::StrLit("None".into())),
                }
            }
            _ => Expr::StrLit(String::new()),
        }
    }

    pub(super) fn lower_fstring(
        &mut self,
        module: &str,
        fs: &py::ExprFString,
        env: &LocalEnv,
        _line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let mut parts: Vec<Expr> = Vec::new();
        for part in fs.value.iter() {
            match part {
                py::FStringPartRef::Literal(lit) => {
                    let s = lit.as_str();
                    if !s.is_empty() {
                        parts.push(Expr::StrLit(s.to_string()));
                    }
                }
                py::FStringPartRef::FString(fstr) => {
                    for elem in &fstr.elements {
                        match elem {
                            py::InterpolatedStringElement::Literal(lit) => {
                                let s = &lit.value;
                                if !s.is_empty() {
                                    parts.push(Expr::StrLit(s.to_string()));
                                }
                            }
                            py::InterpolatedStringElement::Interpolation(interp) => {
                                let (e, ty) =
                                    self.lower_expr(module, &interp.expression, env, None)?;
                                if self.python_mode
                                    && matches!(ty, Type::Date | Type::DateTime)
                                    && interp.conversion == py::ConversionFlag::None
                                    && interp.debug_text.is_none()
                                    && let Some(spec) = &interp.format_spec
                                    && let [py::InterpolatedStringElement::Literal(lit)] =
                                        &spec.elements[..]
                                {
                                    let var = self.fresh_local_name(env, "iso_date");
                                    let body = Self::numeric_date_format(&lit.value, &var)
                                        .ok_or_else(|| {
                                            self.err_at(
                                                module,
                                                _line,
                                                "unsupported numeric date format",
                                            )
                                        })?;
                                    let day = if ty == Type::Date {
                                        e
                                    } else {
                                        Expr::Call {
                                            callee: "PyUtcDay".into(),
                                            args: vec![e],
                                        }
                                    };
                                    parts.push(Expr::Let {
                                        var,
                                        val: Box::new(Expr::FormatDateIso(Box::new(day))),
                                        body: Box::new(body),
                                    });
                                    continue;
                                }
                                let base_type = match &ty {
                                    Type::Option(inner) => inner.as_ref(),
                                    ty => ty,
                                };
                                if self.python_mode
                                    && matches!(base_type, Type::Date | Type::DateTime)
                                    && (*base_type == Type::DateTime
                                        || interp.format_spec.is_some()
                                        || interp.debug_text.is_some()
                                        || !matches!(
                                            interp.conversion,
                                            py::ConversionFlag::None | py::ConversionFlag::Str
                                        ))
                                {
                                    return Err(self.err_at(
                                        module,
                                        _line,
                                        "unsupported date interpolation",
                                    ));
                                }
                                if self.python_mode && self.contains_dynamic_object(&ty) {
                                    return Err(self.err_at(
                                        module,
                                        _line,
                                        "cannot stringify an opaque value",
                                    ));
                                }
                                parts.push(self.format_value_as_str(e, &ty));
                            }
                        }
                    }
                }
            }
        }
        let mut iter = parts.into_iter();
        let Some(first) = iter.next() else {
            return Ok((Expr::StrLit(String::new()), Type::Str));
        };
        let acc = iter.fold(first, |left, right| Expr::BinOp {
            op: BinOp::Add,
            left: Box::new(left),
            right: Box::new(right),
        });
        Ok((acc, Type::Str))
    }

    fn check_duration_arguments(call: &py::ExprCall, line: usize) -> Result<(), VerifyError> {
        let names = [
            "days",
            "seconds",
            "microseconds",
            "milliseconds",
            "minutes",
            "hours",
            "weeks",
        ];
        let mut bound: std::collections::HashSet<_> =
            names.into_iter().take(call.arguments.args.len()).collect();
        for kw in &call.arguments.keywords {
            if let Some(name) = kw.arg.as_deref()
                && !bound.insert(name)
            {
                return Err(VerifyError::new(format!(
                    "line {line}: duplicate timedelta argument {name}"
                )));
            }
        }
        Ok(())
    }

    pub(super) fn try_lower_timedelta_for(
        &mut self,
        module: &str,
        expr: &py::Expr,
        target_ty: &Type,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<Expr>, VerifyError> {
        let py::Expr::Call(call) = expr else {
            return Ok(None);
        };
        let is_timedelta = match call.func.as_ref() {
            py::Expr::Name(n) => {
                !env.vars.contains_key(n.id.as_str())
                    && matches!(
                        self.loader.resolve_symbol(module, n.id.as_str())?,
                        Some(ResolvedSymbol::Stdlib(ref fqn)) if fqn == "datetime.timedelta"
                    )
            }
            py::Expr::Attribute(a) if a.attr.as_str() == "timedelta" => true,
            _ => false,
        };
        if !is_timedelta {
            return Ok(None);
        }

        let mut days: Option<Expr> = None;
        let mut seconds: Option<Expr> = None;
        let mut minutes: Option<Expr> = None;
        let mut hours: Option<Expr> = None;
        let mut weeks: Option<Expr> = None;

        Self::check_duration_arguments(call, line)?;
        // Positional args: timedelta(days=0, seconds=0, microseconds=0, milliseconds=0, minutes=0, hours=0, weeks=0)
        for (idx, arg) in call.arguments.args.iter().enumerate() {
            let (e, ty) = self.lower_bound_value(module, arg, env, Some(&Type::Int), None)?;
            let e = self.coerce_expr(e, &ty, &Type::Int, line)?;
            match idx {
                0 => days = Some(e),
                1 => seconds = Some(e),
                4 => minutes = Some(e),
                5 => hours = Some(e),
                6 => weeks = Some(e),
                _ => {
                    return Err(VerifyError::new(format!(
                        "line {line}: unsupported positional argument {idx} to `timedelta`"
                    )));
                }
            }
        }
        for kw in &call.arguments.keywords {
            let Some(arg_name) = kw.arg.as_ref() else {
                return Err(VerifyError::new(format!(
                    "line {line}: `**kwargs` in `timedelta(...)` is not supported"
                )));
            };
            let (e, ty) = self.lower_bound_value(module, &kw.value, env, Some(&Type::Int), None)?;
            let e = self.coerce_expr(e, &ty, &Type::Int, line)?;
            match arg_name.as_str() {
                "days" => days = Some(e),
                "seconds" => seconds = Some(e),
                "minutes" => minutes = Some(e),
                "hours" => hours = Some(e),
                "weeks" => weeks = Some(e),
                other => {
                    return Err(VerifyError::new(format!(
                        "line {line}: unsupported keyword argument `{other}` to `timedelta`"
                    )));
                }
            }
        }

        let scale_add = |acc: Option<Expr>,
                         val: Option<Expr>,
                         factor: i64|
         -> Result<Option<Expr>, VerifyError> {
            let Some(v) = val else {
                return Ok(acc);
            };
            let term = match (v, factor) {
                (Expr::IntLit(n), f) => {
                    let prod = n.checked_mul(f).ok_or_else(|| {
                        VerifyError::new(format!("line {line}: `timedelta` literal overflows"))
                    })?;
                    Expr::IntLit(prod)
                }
                (e, 1) => e,
                (e, f) => Expr::BinOp {
                    op: BinOp::Mul,
                    left: Box::new(e),
                    right: Box::new(Expr::IntLit(f)),
                },
            };
            Ok(Some(match acc {
                None => term,
                Some(Expr::IntLit(a)) if matches!(term, Expr::IntLit(_)) => {
                    let Expr::IntLit(b) = term else {
                        unreachable!()
                    };
                    let sum = a.checked_add(b).ok_or_else(|| {
                        VerifyError::new(format!("line {line}: `timedelta` literal overflows"))
                    })?;
                    Expr::IntLit(sum)
                }
                Some(prev) => Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(prev),
                    right: Box::new(term),
                },
            }))
        };

        let result = match target_ty {
            Type::Date => {
                if seconds.is_some() || minutes.is_some() || hours.is_some() {
                    return Err(VerifyError::new(format!(
                        "line {line}: sub-day `timedelta` cannot be applied to `date`"
                    )));
                }
                let mut acc = None;
                acc = scale_add(acc, weeks, 7)?;
                acc = scale_add(acc, days, 1)?;
                acc.unwrap_or(Expr::IntLit(0))
            }
            // `DateTime` always lowers via `Expr::TimeDeltaCtor` so `time_unit_us` scaling
            // (seconds vs microseconds) is respected uniformly across the module.
            _ => return Ok(None),
        };
        Ok(Some(result))
    }

    pub(super) fn lower_zip_strict_cond(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
    ) -> Result<ZipStrictMode, VerifyError> {
        let mut mode = ZipStrictMode::False;
        for kw in &call.arguments.keywords {
            if kw.arg.as_deref() == Some("strict") {
                mode = match &kw.value {
                    py::Expr::BooleanLiteral(b) => {
                        if b.value {
                            ZipStrictMode::True
                        } else {
                            ZipStrictMode::False
                        }
                    }
                    other => ZipStrictMode::Dynamic(self.lower_as_bool(module, other, env)?),
                };
            }
        }
        Ok(mode)
    }

    pub(super) fn lower_filter_none_strs(
        &mut self,
        module: &str,
        arg: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        let elts: Option<&[py::Expr]> = match arg {
            py::Expr::Tuple(t) => Some(&t.elts),
            py::Expr::List(l) => Some(&l.elts),
            _ => None,
        };
        if let Some(items) = elts {
            let mut parts: Vec<Expr> = Vec::new();
            for item in items {
                let (e, ty) = self.lower_expr(module, item, env, None)?;
                let piece = match ty {
                    Type::Str => Expr::If {
                        cond: Box::new(Expr::BinOp {
                            op: BinOp::Gt,
                            left: Box::new(Expr::Len(Box::new(e.clone()))),
                            right: Box::new(Expr::IntLit(0)),
                        }),
                        then_br: Box::new(Expr::SeqLit(vec![e])),
                        else_br: Box::new(Expr::SeqLit(Vec::new())),
                    },
                    Type::Option(inner) if *inner == Type::Str => Expr::If {
                        cond: Box::new(Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(Expr::OptionIsSome(Box::new(e.clone()))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Gt,
                                left: Box::new(Expr::Len(Box::new(Expr::OptionValue(Box::new(
                                    e.clone(),
                                ))))),
                                right: Box::new(Expr::IntLit(0)),
                            }),
                        }),
                        then_br: Box::new(Expr::SeqLit(vec![Expr::OptionValue(Box::new(e))])),
                        else_br: Box::new(Expr::SeqLit(Vec::new())),
                    },
                    Type::NoneOnly => continue,
                    other => {
                        return Err(VerifyError::new(format!(
                            "line {line}: `filter(None, ...)` element must be `str` or `str | None`, got `{}`",
                            other.dafny_name()
                        )));
                    }
                };
                parts.push(piece);
            }
            let mut iter = parts.into_iter();
            let Some(first) = iter.next() else {
                return Ok(Expr::SeqLit(Vec::new()));
            };
            return Ok(iter.fold(first, |left, right| Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(left),
                right: Box::new(right),
            }));
        }
        Err(VerifyError::new(format!(
            "line {line}: `filter(None, ...)` requires a tuple or list literal of strings"
        )))
    }

    pub(super) fn lower_sorted_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let arg0 = &call.arguments.args[0];
        let (iter_expr, iter_ty) = if let py::Expr::Generator(gen_expr) = arg0 {
            if gen_expr.generators.len() != 1 {
                return Err(VerifyError::new(format!(
                    "line {line}: multi-generator `sorted(...)` is not supported"
                )));
            }
            self.lower_seq_comp(module, &gen_expr.generators[0], &gen_expr.elt, env, line)?
        } else {
            self.lower_iterable_expr(module, arg0, env, None)?
        };
        if self.python_mode {
            let (iter_expr, iter_ty) =
                self.coerce_tuple_to_seq_if_unifiable(iter_expr, iter_ty, line)?;
            let (values, elem) = match iter_ty {
                Type::Seq(t) => (iter_expr, *t),
                Type::Set(t) => (Expr::SetToSeq(Box::new(iter_expr)), *t),
                Type::Map(t, _) => (Expr::MapKeysSeq(Box::new(iter_expr)), *t),
                _ => return Err(self.err_at(module, line, "unsupported sorted input")),
            };
            return self.python_sort(module, call, env, line, values, elem);
        }
        let (elem_ty, input_is_set) = match iter_ty {
            Type::Seq(inner) => (*inner, false),
            Type::Set(inner) => (*inner, true),
            other => {
                return Err(VerifyError::new(format!(
                    "line {line}: `sorted(...)` requires a sequence or set iterable, got `{}`",
                    other.dafny_name()
                )));
            }
        };

        enum SortReverse {
            Const(bool),
            Dynamic(Expr),
        }
        let mut rev_mode = SortReverse::Const(false);
        let mut key_ast: Option<&py::Expr> = None;
        for kw in &call.arguments.keywords {
            match kw.arg.as_deref() {
                Some("key") => {
                    if matches!(kw.value, py::Expr::NoneLiteral(_)) {
                        key_ast = None;
                    } else {
                        key_ast = Some(&kw.value);
                    }
                }
                Some("reverse") => match &kw.value {
                    py::Expr::BooleanLiteral(b) => rev_mode = SortReverse::Const(b.value),
                    other => {
                        let rev_e = self.lower_as_bool(module, other, env)?;
                        rev_mode = SortReverse::Dynamic(rev_e);
                    }
                },
                Some(other) => {
                    return Err(self.err_at(
                        module,
                        line,
                        format!("unsupported keyword argument `{other}` in `sorted(...)`"),
                    ));
                }
                None => {
                    return Err(self.err_at(
                        module,
                        line,
                        "`**kwargs` in `sorted(...)` is not supported",
                    ));
                }
            }
        }

        let helper_name = self.alloc_helper_name("sorted");
        let ret_ty = Type::Seq(Box::new(elem_ty.clone()));
        let input_ty = if input_is_set {
            Type::Set(Box::new(elem_ty.clone()))
        } else {
            ret_ty.clone()
        };

        let mut extra_params: Vec<Param> = Vec::new();
        let mut extra_args: Vec<Expr> = Vec::new();
        let mut used_binders: HashSet<String> = HashSet::new();
        used_binders.insert("result".to_string());

        // Pre-lower ordered lambda key (if any) so we know all captured parameter names
        // before choosing quantifier / parameter binder names.
        let mut key_order_info: Option<(String, Expr)> = None;
        if let Some(key_expr) = key_ast
            && let py::Expr::Lambda(lam) = key_expr
            && let Some(params) = lam.parameters.as_deref()
            && params.args.len() == 1
        {
            let param_py = params.args[0].parameter.name.as_str().to_string();
            let param_dafny = sanitize_ident(&param_py);
            let primary_ast = match lam.body.as_ref() {
                py::Expr::Tuple(t) if !t.elts.is_empty() => &t.elts[0],
                other => other,
            };
            let mut key_env = env.clone();
            key_env.insert(param_py, param_dafny.clone(), elem_ty.clone());
            if let Ok((k_expr, k_ty)) = self.lower_expr(module, primary_ast, &key_env, None)
                && matches!(
                    k_ty,
                    Type::Int | Type::Date | Type::DateTime | Type::TimeDelta | Type::Real
                )
            {
                let (mut cap_params, cap_args, narrowed_vars, self_param) =
                    self.collect_helper_captures(&[&k_expr], &param_dafny, env);
                let mut k_clean = rewrite_captures(&k_expr, &narrowed_vars, self_param.as_deref());
                collect_binder_names(&k_clean, &mut used_binders);
                // Avoid any captured parameter colliding with Dafny's named return `result`.
                if let Some(pos) = cap_params.iter().position(|p| p.name == "result") {
                    let fresh_res = pick_non_colliding_name_avoiding(
                        "cap_result",
                        &cap_params,
                        &param_dafny,
                        &used_binders,
                    );
                    cap_params[pos].name = fresh_res.clone();
                    k_clean = subst_expr(&k_clean, "result", &Expr::Var(fresh_res));
                }
                extra_params = cap_params;
                extra_args = cap_args;
                key_order_info = Some((param_dafny, k_clean));
            }
        }

        let key_param_avoid = key_order_info
            .as_ref()
            .map(|(p, _)| p.as_str())
            .unwrap_or("");
        let xs_name =
            pick_non_colliding_name_avoiding("xs", &extra_params, key_param_avoid, &used_binders);
        used_binders.insert(xs_name.clone());
        let elem_x =
            pick_non_colliding_name_avoiding("x", &extra_params, key_param_avoid, &used_binders);
        used_binders.insert(elem_x.clone());
        let ord_i = pick_non_colliding_name_avoiding(
            "ord_i",
            &extra_params,
            key_param_avoid,
            &used_binders,
        );
        used_binders.insert(ord_i.clone());
        let ord_j = pick_non_colliding_name_avoiding(
            "ord_j",
            &extra_params,
            key_param_avoid,
            &used_binders,
        );
        used_binders.insert(ord_j.clone());

        let (rev_param_name, static_reverse): (Option<String>, bool) = match rev_mode {
            SortReverse::Const(b) => (None, b),
            SortReverse::Dynamic(rev_e) => {
                let rp = pick_non_colliding_name_avoiding(
                    "rev",
                    &extra_params,
                    key_param_avoid,
                    &used_binders,
                );
                used_binders.insert(rp.clone());
                extra_params.push(Param {
                    name: rp.clone(),
                    py_name: rp.clone(),
                    ty: Type::Bool,
                    default: None,
                });
                extra_args.push(rev_e);
                (Some(rp), false)
            }
        };

        let mut ensures = vec![
            format!("|result| == |{xs_name}|"),
            format!("multiset(result) == multiset({xs_name})"),
            format!("forall {elem_x} :: {elem_x} in result <==> {elem_x} in {xs_name}"),
        ];
        if input_is_set {
            ensures.push(format!(
                "forall {ord_i}, {ord_j} :: 0 <= {ord_i} < {ord_j} < |result| ==> result[{ord_i}] != result[{ord_j}]"
            ));
        }

        let wrap_dir = |asc: String, desc: String| -> String {
            if let Some(ref rp) = rev_param_name {
                format!("(if {rp} then ({desc}) else ({asc}))")
            } else if static_reverse {
                desc
            } else {
                asc
            }
        };

        if let Some((param_dafny, k_clean)) = key_order_info {
            let res_i = Expr::Index {
                target: Box::new(Expr::Var("result".into())),
                index: Box::new(Expr::Var(ord_i.clone())),
            };
            let res_j = Expr::Index {
                target: Box::new(Expr::Var("result".into())),
                index: Box::new(Expr::Var(ord_j.clone())),
            };
            let ki = format_expr_for_spec(&subst_expr(&k_clean, &param_dafny, &res_i));
            let kj = format_expr_for_spec(&subst_expr(&k_clean, &param_dafny, &res_j));
            let cmp = wrap_dir(format!("{ki} <= {kj}"), format!("{ki} >= {kj}"));
            ensures.push(format!(
                "forall {ord_i}, {ord_j} :: 0 <= {ord_i} < {ord_j} < |result| ==> {cmp}"
            ));
        } else if key_ast.is_none()
            && matches!(
                elem_ty,
                Type::Int | Type::Date | Type::DateTime | Type::TimeDelta | Type::Real
            )
        {
            let cmp = wrap_dir(
                format!("result[{ord_i}] <= result[{ord_j}]"),
                format!("result[{ord_i}] >= result[{ord_j}]"),
            );
            ensures.push(format!(
                "forall {ord_i}, {ord_j} :: 0 <= {ord_i} < {ord_j} < |result| ==> {cmp}"
            ));
        } else if key_ast.is_none() && elem_ty == Type::Str {
            let asc = format!(
                "result[{ord_i}] == result[{ord_j}] || StrLt(result[{ord_i}], result[{ord_j}])"
            );
            let desc = format!(
                "result[{ord_i}] == result[{ord_j}] || StrLt(result[{ord_j}], result[{ord_i}])"
            );
            let cmp = wrap_dir(asc, desc);
            ensures.push(format!(
                "forall {ord_i}, {ord_j} :: 0 <= {ord_i} < {ord_j} < |result| ==> ({cmp})"
            ));
        } else if key_ast.is_none()
            && let Type::Tuple(ref field_tys) = elem_ty
            && !field_tys.is_empty()
            && field_tys.iter().all(|ft| {
                matches!(
                    ft,
                    Type::Int
                        | Type::Date
                        | Type::DateTime
                        | Type::TimeDelta
                        | Type::Real
                        | Type::Str
                        | Type::Uuid
                )
            })
        {
            let build_lex = |rev: bool| -> String {
                let fmt_lt = |a: &str, b: &str, ty: &Type| -> String {
                    let (lhs, rhs) = if rev { (b, a) } else { (a, b) };
                    match ty {
                        Type::Str => format!("StrLt({lhs}, {rhs})"),
                        Type::Uuid => format!("UuidLt({lhs}, {rhs})"),
                        _ => format!("{lhs} < {rhs}"),
                    }
                };
                let fmt_le = |a: &str, b: &str, ty: &Type| -> String {
                    let (lhs, rhs) = if rev { (b, a) } else { (a, b) };
                    match ty {
                        Type::Str => format!("({lhs} == {rhs} || StrLt({lhs}, {rhs}))"),
                        Type::Uuid => format!("({lhs} == {rhs} || UuidLt({lhs}, {rhs}))"),
                        _ => format!("{lhs} <= {rhs}"),
                    }
                };
                let n = field_tys.len();
                let last_a = format!("result[{ord_i}].{}", n - 1);
                let last_b = format!("result[{ord_j}].{}", n - 1);
                let mut lex = fmt_le(&last_a, &last_b, &field_tys[n - 1]);
                for k in (0..n - 1).rev() {
                    let ka = format!("result[{ord_i}].{k}");
                    let kb = format!("result[{ord_j}].{k}");
                    let lt_k = fmt_lt(&ka, &kb, &field_tys[k]);
                    lex = format!("({lt_k} || ({ka} == {kb} && {lex}))");
                }
                lex
            };
            let cmp = if rev_param_name.is_some() {
                wrap_dir(build_lex(false), build_lex(true))
            } else {
                build_lex(static_reverse)
            };
            ensures.push(format!(
                "forall {ord_i}, {ord_j} :: 0 <= {ord_i} < {ord_j} < |result| ==> {cmp}"
            ));
        }

        let mut params = vec![Param {
            name: xs_name.clone(),
            py_name: xs_name,
            ty: input_ty,
            default: None,
        }];
        params.extend(extra_params);

        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: ret_ty.clone(),
            requires: Vec::new(),
            requires_locs: Vec::new(),
            ensures,
            ensures_locs: Vec::new(),
            decreases: Vec::new(),
            decreases_locs: Vec::new(),
            assume_pure: true,
            is_method: false,
            is_static: false,
            body: None,
            loc: Some(self.loc_at(module, line)),
        });

        let mut call_args = vec![iter_expr];
        call_args.extend(extra_args);
        Ok((
            Expr::Call {
                callee: helper_name,
                args: call_args,
            },
            ret_ty,
        ))
    }

    pub(super) fn lower_starred_seq_literal(
        &mut self,
        module: &str,
        elts: &[py::Expr],
        env: &LocalEnv,
        expected_elem: Option<&Type>,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let mut elem_ty: Option<Type> = expected_elem.cloned();
        let mut chunks: Vec<Expr> = Vec::new();
        let mut pending: Vec<Expr> = Vec::new();

        for elt in elts {
            if let py::Expr::Starred(starred) = elt {
                if !pending.is_empty() {
                    chunks.push(Expr::SeqLit(std::mem::take(&mut pending)));
                }
                let seq_exp = elem_ty.as_ref().map(|t| Type::Seq(Box::new(t.clone())));
                let (raw_e, raw_t) = if let py::Expr::Generator(gen_expr) = starred.value.as_ref() {
                    if gen_expr.generators.len() != 1 {
                        return Err(VerifyError::new(format!(
                            "line {line}: multi-generator starred expression is not supported"
                        )));
                    }
                    self.lower_seq_comp(module, &gen_expr.generators[0], &gen_expr.elt, env, line)?
                } else {
                    let (e, t) = self.lower_expr(module, &starred.value, env, seq_exp.as_ref())?;
                    self.coerce_tuple_to_seq_if_unifiable(e, t, line)?
                };
                let (chunk_e, chunk_elem) = match raw_t {
                    Type::Seq(inner) => (raw_e, *inner),
                    Type::Set(inner) => (Expr::SetToSeq(Box::new(raw_e)), *inner),
                    other => {
                        return Err(VerifyError::new(format!(
                            "line {line}: starred unpacking requires a sequence or set, got `{}`",
                            other.dafny_name()
                        )));
                    }
                };
                if elem_ty.is_none() {
                    elem_ty = Some(chunk_elem.clone());
                } else if let Some(ref et) = elem_ty
                    && et != &chunk_elem
                {
                    let target_seq = Type::Seq(Box::new(et.clone()));
                    let coerced = self.coerce_expr(
                        chunk_e,
                        &Type::Seq(Box::new(chunk_elem)),
                        &target_seq,
                        line,
                    )?;
                    chunks.push(coerced);
                    continue;
                }
                chunks.push(chunk_e);
            } else {
                let (le, lt) = self.lower_expr(module, elt, env, elem_ty.as_ref())?;
                if elem_ty.is_none() {
                    elem_ty = Some(lt.clone());
                }
                let le = if let Some(ref et) = elem_ty {
                    self.coerce_expr(le, &lt, et, line)?
                } else {
                    le
                };
                pending.push(le);
            }
        }
        if !pending.is_empty() {
            chunks.push(Expr::SeqLit(pending));
        }

        let res_ty = Type::Seq(Box::new(elem_ty.unwrap_or(Type::Int)));
        let mut iter = chunks.into_iter();
        let Some(mut acc) = iter.next() else {
            return Ok((Expr::SeqLit(Vec::new()), res_ty));
        };
        for chunk in iter {
            acc = Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(acc),
                right: Box::new(chunk),
            };
        }
        Ok((acc, res_ty))
    }

    pub(super) fn lower_uuid5_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let mut ns_ast: Option<&py::Expr> = None;
        let mut name_ast: Option<&py::Expr> = None;
        if call.arguments.args.len() == 2 && call.arguments.keywords.is_empty() {
            ns_ast = Some(&call.arguments.args[0]);
            name_ast = Some(&call.arguments.args[1]);
        } else if call.arguments.args.len() + call.arguments.keywords.len() == 2 {
            if let Some(a0) = call.arguments.args.first() {
                ns_ast = Some(a0);
            }
            for kw in &call.arguments.keywords {
                match kw.arg.as_deref() {
                    Some("namespace") => ns_ast = Some(&kw.value),
                    Some("name") => name_ast = Some(&kw.value),
                    _ => {}
                }
            }
        }
        let (Some(ns_a), Some(name_a)) = (ns_ast, name_ast) else {
            return Err(VerifyError::new(format!(
                "line {line}: `uuid5(...)` expects `(namespace, name)`"
            )));
        };
        let (ns_e, ns_t) = self.lower_expr(module, ns_a, env, Some(&Type::Uuid))?;
        let ns_e = self.coerce_expr(ns_e, &ns_t, &Type::Uuid, line)?;
        let (name_e, name_t) = self.lower_expr(module, name_a, env, Some(&Type::Str))?;
        let name_e = self.coerce_expr(name_e, &name_t, &Type::Str, line)?;
        Ok((
            Expr::Uuid5 {
                ns: Box::new(ns_e),
                name: Box::new(name_e),
            },
            Type::Uuid,
        ))
    }

    fn lower_record_ctor(
        &mut self,
        module: &str,
        line: usize,
        env: &LocalEnv,
        name: &str,
        arguments: &py::Arguments,
    ) -> Result<(Expr, Type), VerifyError> {
        let meta = self.dataclass_meta[name].clone();
        if self.python_mode
            && arguments.keywords.iter().any(|kw| {
                meta.fields
                    .iter()
                    .take(arguments.args.len())
                    .any(|field| Some(field.py_name.as_str()) == kw.arg.as_deref())
            })
        {
            return Err(self.err_at(module, line, "duplicate dataclass constructor argument"));
        }
        let args = self.lower_bound_call_args(
            module,
            &meta.module,
            name,
            &meta
                .fields
                .iter()
                .map(|f| {
                    (
                        f.py_name.clone(),
                        f.ty.clone(),
                        f.default_expr.clone(),
                        f.init,
                    )
                })
                .collect::<Vec<_>>(),
            arguments,
            env,
            line,
        )?;
        let value = Expr::DataclassCtor {
            type_name: name.to_string(),
            qualified: false,
            args,
        };
        Ok((
            self.checked_construction(module, line, env, name, value)?,
            Type::Dataclass(name.to_string()),
        ))
    }

    pub(super) fn lower_dataclasses_replace(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if call.arguments.args.len() != 1 {
            return Err(self.err_node(
                module,
                call.range(),
                "`dataclasses.replace(...)` expects 1 positional dataclass argument plus keyword field updates",
            ));
        }
        let (target_expr, target_ty) =
            self.lower_expr(module, &call.arguments.args[0], env, None)?;
        let variants = match &target_ty {
            Type::Dataclass(_) => vec![target_ty.clone()],
            Type::Union(name) if self.python_mode => {
                self.unions[self.union_indices[name]].member_types.clone()
            }
            _ => Vec::new(),
        };
        let mut records = Vec::new();
        for variant in &variants {
            if let Type::Dataclass(name) = variant
                && let Some(meta) = self.dataclass_meta.get(name)
            {
                records.push((name, meta.clone()));
            }
        }
        let Some((dc_name, meta)) = records.first().filter(|_| records.len() == variants.len())
        else {
            return Err(self.err_at(
                module,
                line,
                format!(
                    "`dataclasses.replace(...)` target must be a dataclass, got `{}`",
                    target_ty.dafny_name()
                ),
            ));
        };
        let mut updates = Vec::with_capacity(call.arguments.keywords.len());
        for kw in &call.arguments.keywords {
            let Some(field_py) = kw.arg.as_deref() else {
                return Err(self.err_at(
                    module,
                    line,
                    "`**kwargs` in `dataclasses.replace(...)` is not supported",
                ));
            };
            let Some(field_meta) = meta.fields.iter().find(|f| f.py_name == field_py) else {
                return Err(self.err_at(
                    module,
                    line,
                    format!("dataclass `{dc_name}` has no field `{field_py}`"),
                ));
            };
            if records.iter().skip(1).any(|(_, other)| {
                !other.fields.iter().any(|f| {
                    f.py_name == field_py && f.ty == field_meta.ty && f.name == field_meta.name
                })
            }) {
                return Err(self.err_at(module, line, format!(
                    "`dataclasses.replace` requires a common field `{field_py}` of the same type on every variant"
                )));
            }
            let (val_e, val_ty) = self.lower_expr(module, &kw.value, env, Some(&field_meta.ty))?;
            let val_e = self.coerce_expr(val_e, &val_ty, &field_meta.ty, line)?;
            updates.push((field_meta.name.clone(), val_e));
        }
        let Type::Union(union_name) = &target_ty else {
            let value = Expr::DatatypeUpdate {
                target: Box::new(target_expr),
                updates,
            };
            return Ok((
                self.checked_construction(module, line, env, dc_name, value)?,
                target_ty,
            ));
        };
        // Dispatch by the original variant and re-run its constructor checks.
        // The target is evaluated once, and only the selected update executes.
        let mut name = self.fresh_local_name(env, "replacement_source");
        let mut vars = Vec::new();
        let mut uses_this = false;
        for (_, value) in &updates {
            collect_free_vars(value, &HashSet::new(), &mut vars, &mut uses_this);
        }
        while vars.contains(&name) {
            name.push('_');
        }
        let mut chain = None;
        for (dc, _) in records.into_iter().rev() {
            let original = Expr::UnionUnwrap {
                target: Box::new(Expr::Var(name.clone())),
                union_name: union_name.clone(),
                ctor_name: dc.clone(),
                field_name: String::new(),
                is_merged: false,
            };
            let value = Expr::DatatypeUpdate {
                target: Box::new(original),
                updates: updates.clone(),
            };
            let checked = self.checked_construction(module, line, env, dc, value)?;
            let result =
                self.coerce_expr(checked, &Type::Dataclass(dc.clone()), &target_ty, line)?;
            chain = Some(match chain {
                None => result,
                Some(other) => Expr::If {
                    cond: Box::new(Expr::UnionVariantTest {
                        target: Box::new(Expr::Var(name.clone())),
                        union_name: union_name.clone(),
                        ctor_name: dc.clone(),
                    }),
                    then_br: Box::new(result),
                    else_br: Box::new(other),
                },
            });
        }
        Ok((
            Expr::Let {
                var: name,
                val: Box::new(target_expr),
                body: Box::new(chain.expect("nonempty dataclass union")),
            },
            target_ty,
        ))
    }

    pub(super) fn lower_enum_cast_call(
        &mut self,
        module: &str,
        enum_name: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if call.arguments.args.len() != 1 || !call.arguments.keywords.is_empty() {
            return Err(VerifyError::new(format!(
                "line {line}: enum constructor `{enum_name}` expects 1 argument"
            )));
        }
        let arg = &call.arguments.args[0];
        let mut parser = None;
        let (arg_e, arg_ty) =
            if self.python_mode && env.bound_arguments == Some(call.arguments.range()) {
                let (expr, ty) = self.lower_bound_expression(module, arg, env, None)?;
                match ty {
                    // The string enum conversion itself returns Result. Pass
                    // through a compatible error without running the conversion.
                    Type::Result(ok, err)
                        if *ok == Type::Str
                            && self.enum_meta[enum_name].boolean.is_none()
                            && *err == self.register_error_type("ValueError") =>
                    {
                        let name = format!("text'{}", arg.range().start().to_usize());
                        parser = Some((expr, name.clone()));
                        (Expr::Var(name), *ok)
                    }
                    Type::Result(ok, _) => (self.checked_result_value(module, arg, expr), *ok),
                    _ => (expr, ty),
                }
            } else {
                self.lower_expr(module, arg, env, None)?
            };
        // Idempotent cast `Enum(enum_val)` returns `enum_val` directly.
        if arg_ty == Type::Enum(enum_name.to_string()) {
            return Ok((arg_e, Type::Enum(enum_name.to_string())));
        }
        if let Some(boolean) = &self.enum_meta[enum_name].boolean {
            let value = boolean
                .construct(enum_name, arg_e, &arg_ty)
                .ok_or_else(|| {
                    self.err_at(
                        module,
                        line,
                        "unsupported boolean enum constructor argument",
                    )
                })?;
            return Ok((value, Type::Enum(enum_name.to_string())));
        }
        let eidx = self.enum_indices[enum_name];
        self.enums[eidx].emit_parse_fn = true;
        let arg_e = self.coerce_expr(arg_e, &arg_ty, &Type::Str, line)?;
        let err_ty = self.register_error_type("ValueError");
        let v_name = self.fresh_local_name(env, "parsed");
        let parsed = Expr::Match {
            scrutinee: Box::new(Expr::EnumParse {
                enum_name: enum_name.to_string(),
                expr: Box::new(arg_e),
            }),
            arms: vec![
                (
                    MatchPattern::CtorBind("Some".into(), v_name.clone()),
                    Expr::Ok(Box::new(Expr::Var(v_name))),
                ),
                (
                    MatchPattern::Ctor("None".into()),
                    self.value_error(
                        "builtins.ValueError".into(),
                        Some(Expr::StrLit(format!("invalid {enum_name}"))),
                        Vec::new(),
                    ),
                ),
            ],
        };
        let parsed = if let Some((source, name)) = parser {
            let error = format!("error'{}", arg.range().start().to_usize());
            Expr::Match {
                scrutinee: Box::new(source),
                arms: vec![
                    (
                        MatchPattern::CtorBind("Err".into(), error.clone()),
                        Expr::Err(Box::new(Expr::Var(error))),
                    ),
                    (MatchPattern::CtorBind("Ok".into(), name), parsed),
                ],
            }
        } else {
            parsed
        };
        Ok((
            parsed,
            Type::Result(
                Box::new(Type::Enum(enum_name.to_string())),
                Box::new(err_ty),
            ),
        ))
    }

    pub(super) fn lower_time_ctor(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let mut hour: Option<Box<Expr>> = None;
        let mut minute: Option<Box<Expr>> = None;
        let mut second: Option<Box<Expr>> = None;
        let mut microsecond: Option<Box<Expr>> = None;

        let pos_names = ["hour", "minute", "second", "microsecond"];
        if call.arguments.args.len() > pos_names.len() {
            return Err(self.err_at(module, line, "too many positional arguments to `time(...)`"));
        }
        for (i, arg) in call.arguments.args.iter().enumerate() {
            let (e, ty) = self.lower_expr(module, arg, env, Some(&Type::Int))?;
            let e = self.coerce_expr(e, &ty, &Type::Int, line)?;
            match pos_names[i] {
                "hour" => hour = Some(Box::new(e)),
                "minute" => minute = Some(Box::new(e)),
                "second" => second = Some(Box::new(e)),
                "microsecond" => microsecond = Some(Box::new(e)),
                _ => {}
            }
        }
        for kw in &call.arguments.keywords {
            let Some(kname) = kw.arg.as_deref() else {
                return Err(self.err_at(
                    module,
                    line,
                    "`**kwargs` in `time(...)` is not supported",
                ));
            };
            if kname == "tzinfo" {
                continue;
            }
            let (e, ty) = self.lower_expr(module, &kw.value, env, Some(&Type::Int))?;
            let e = self.coerce_expr(e, &ty, &Type::Int, line)?;
            match kname {
                "hour" => hour = Some(Box::new(e)),
                "minute" => minute = Some(Box::new(e)),
                "second" => second = Some(Box::new(e)),
                "microsecond" => microsecond = Some(Box::new(e)),
                other => {
                    return Err(self.err_at(
                        module,
                        line,
                        format!("unsupported `time(...)` keyword argument `{other}`"),
                    ));
                }
            }
        }
        Ok((
            Expr::TimeCtor {
                hour,
                minute,
                second,
                microsecond,
            },
            Type::Time,
        ))
    }

    pub(super) fn lower_timedelta_ctor(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let mut weeks: Option<TimeDeltaArg> = None;
        let mut days: Option<TimeDeltaArg> = None;
        let mut hours: Option<TimeDeltaArg> = None;
        let mut minutes: Option<TimeDeltaArg> = None;
        let mut seconds: Option<TimeDeltaArg> = None;
        let mut milliseconds: Option<TimeDeltaArg> = None;
        let mut microseconds: Option<TimeDeltaArg> = None;

        let lower_num = |this: &mut Self, expr: &py::Expr| -> Result<TimeDeltaArg, VerifyError> {
            let (e, ty) = this.lower_bound_value(module, expr, env, None, None)?;
            match ty {
                Type::Int => Ok(TimeDeltaArg {
                    expr: Box::new(e),
                    is_real: false,
                }),
                Type::Real => Ok(TimeDeltaArg {
                    expr: Box::new(e),
                    is_real: true,
                }),
                other => Err(this.err_at(
                    module,
                    line,
                    format!(
                        "`timedelta(...)` argument must be `int` or `float`, got `{}`",
                        other.dafny_name()
                    ),
                )),
            }
        };

        Self::check_duration_arguments(call, line)?;
        // Positional order: timedelta(days=0, seconds=0, microseconds=0, milliseconds=0, minutes=0, hours=0, weeks=0)
        for (idx, arg) in call.arguments.args.iter().enumerate() {
            let td_arg = lower_num(self, arg)?;
            match idx {
                0 => days = Some(td_arg),
                1 => seconds = Some(td_arg),
                2 => microseconds = Some(td_arg),
                3 => milliseconds = Some(td_arg),
                4 => minutes = Some(td_arg),
                5 => hours = Some(td_arg),
                6 => weeks = Some(td_arg),
                _ => {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "too many positional arguments ({}) to `timedelta(...)`",
                            idx + 1
                        ),
                    ));
                }
            }
        }
        for kw in &call.arguments.keywords {
            let Some(arg_name) = kw.arg.as_deref() else {
                return Err(self.err_at(
                    module,
                    line,
                    "`**kwargs` in `timedelta(...)` is not supported",
                ));
            };
            let td_arg = lower_num(self, &kw.value)?;
            match arg_name {
                "weeks" => weeks = Some(td_arg),
                "days" => days = Some(td_arg),
                "hours" => hours = Some(td_arg),
                "minutes" => minutes = Some(td_arg),
                "seconds" => seconds = Some(td_arg),
                "milliseconds" => milliseconds = Some(td_arg),
                "microseconds" => microseconds = Some(td_arg),
                other => {
                    return Err(self.err_at(
                        module,
                        line,
                        format!("unsupported keyword argument `{other}` to `timedelta(...)`"),
                    ));
                }
            }
        }

        // Validate constant integer timedelta literals against overflow (Python's
        // timedelta.max is 999_999_999 days, 86_399 seconds, 999_999 microseconds).
        const MAX_TD_US: i128 = 999_999_999_i128 * 86_400_000_000 + 86_399_999_999;
        let const_entries: [(&Option<TimeDeltaArg>, i128); 7] = [
            (&weeks, 7 * 86_400_000_000),
            (&days, 86_400_000_000),
            (&hours, 3_600_000_000),
            (&minutes, 60_000_000),
            (&seconds, 1_000_000),
            (&milliseconds, 1_000),
            (&microseconds, 1),
        ];
        let mut const_total_us: i128 = 0;
        let mut all_const_int = true;
        for (opt_arg, factor) in const_entries {
            let Some(arg) = opt_arg else {
                continue;
            };
            if !arg.is_real
                && let Expr::IntLit(n) = arg.expr.as_ref()
            {
                let Some(prod) = (*n as i128).checked_mul(factor) else {
                    return Err(self.err_at(
                        module,
                        line,
                        "`timedelta(...)` literal overflows supported range",
                    ));
                };
                let Some(sum) = const_total_us.checked_add(prod) else {
                    return Err(self.err_at(
                        module,
                        line,
                        "`timedelta(...)` literal overflows supported range",
                    ));
                };
                const_total_us = sum;
            } else {
                all_const_int = false;
            }
        }
        if all_const_int && const_total_us.abs() > MAX_TD_US {
            return Err(self.err_at(
                module,
                line,
                "`timedelta(...)` literal overflows Python's supported range (|days| > 999999999)",
            ));
        }

        Ok((
            Expr::TimeDeltaCtor {
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            },
            Type::TimeDelta,
        ))
    }

    pub(super) fn lower_decimal_ctor(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if !call.arguments.keywords.is_empty() || call.arguments.args.len() > 1 {
            return Err(self.err_node(
                module,
                call.range(),
                "`Decimal(...)` expects 0 or 1 positional argument",
            ));
        }
        if call.arguments.args.is_empty() {
            return Ok((Expr::RealLit("0.0".into()), Type::Real));
        }
        let arg = &call.arguments.args[0];
        if let py::Expr::StringLiteral(s) = arg {
            let raw = s.value.to_str().trim();
            let (neg, unsigned) = match raw.strip_prefix('-') {
                Some(rest) => (true, rest),
                None => (false, raw.strip_prefix('+').unwrap_or(raw)),
            };
            if unsigned.is_empty() {
                return Err(self.err_at(module, line, "empty string passed to `Decimal(...)`"));
            }
            let dafny_lit = if let Some((whole, frac)) = unsigned.split_once('.') {
                if (!whole.is_empty() && !whole.bytes().all(|b| b.is_ascii_digit()))
                    || (!frac.is_empty() && !frac.bytes().all(|b| b.is_ascii_digit()))
                    || (whole.is_empty() && frac.is_empty())
                {
                    return Err(self.err_at(
                        module,
                        line,
                        format!("unsupported decimal string literal `Decimal(\"{raw}\")`"),
                    ));
                }
                let w = if whole.is_empty() { "0" } else { whole };
                let f = if frac.is_empty() { "0" } else { frac };
                format!("{w}.{f}")
            } else if unsigned.bytes().all(|b| b.is_ascii_digit()) {
                format!("{unsigned}.0")
            } else {
                return Err(self.err_at(
                    module,
                    line,
                    format!("unsupported decimal string literal `Decimal(\"{raw}\")`"),
                ));
            };
            let lit = Expr::RealLit(dafny_lit);
            let expr = if neg {
                Expr::UnaryOp {
                    op: UnaryOp::Neg,
                    expr: Box::new(lit),
                }
            } else {
                lit
            };
            return Ok((expr, Type::Real));
        }
        let (e, ty) = self.lower_expr(module, arg, env, None)?;
        match ty {
            Type::Real => Ok((e, Type::Real)),
            Type::Int => {
                if let Expr::IntLit(n) = e {
                    if n >= 0 {
                        Ok((Expr::RealLit(format!("{n}.0")), Type::Real))
                    } else {
                        Ok((
                            Expr::UnaryOp {
                                op: UnaryOp::Neg,
                                expr: Box::new(Expr::RealLit(format!("{}.0", -n))),
                            },
                            Type::Real,
                        ))
                    }
                } else {
                    Ok((Expr::IntToReal(Box::new(e)), Type::Real))
                }
            }
            other => Err(self.err_at(
                module,
                line,
                format!(
                    "unsupported `Decimal(...)` argument type `{}`",
                    other.dafny_name()
                ),
            )),
        }
    }

    pub(super) fn is_round_ceiling_expr(
        &mut self,
        module: &str,
        expr: &py::Expr,
    ) -> Result<bool, VerifyError> {
        match expr {
            py::Expr::Name(n) => Ok(matches!(
                self.loader.resolve_symbol(module, n.id.as_str())?,
                Some(ResolvedSymbol::Stdlib(ref fqn)) if fqn == "decimal.ROUND_CEILING"
            )),
            py::Expr::Attribute(_) => Ok(self
                .resolve_qualified_attr_fqn(module, expr)
                .is_some_and(|(m, a)| m == "decimal" && a == "ROUND_CEILING")),
            _ => Ok(false),
        }
    }

    pub(super) fn lower_min_max_seq_call(
        &mut self,
        module: &str,
        iter_ast: &py::Expr,
        is_min: bool,
        default_ast: Option<&py::Expr>,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode {
            self.check_builtin(module, if is_min { "min" } else { "max" }, env, line)?;
        }
        let (iter_expr, iter_ty) = if let py::Expr::Generator(gen_expr) = iter_ast {
            if !self.python_mode && gen_expr.generators.len() != 1 {
                return Err(self.err_at(
                    module,
                    line,
                    "multi-generator `min/max(...)` is not supported",
                ));
            }
            self.generator_sequence(module, gen_expr, env, line)?
        } else {
            let (raw, raw_ty) = self.lower_expr(module, iter_ast, env, None)?;
            match raw_ty {
                Type::Set(inner) => (Expr::SetToSeq(Box::new(raw)), Type::Seq(inner)),
                other => self.coerce_tuple_to_seq_if_unifiable(raw, other, line)?,
            }
        };
        let Type::Seq(elem_ty) = iter_ty else {
            return Err(self.err_at(
                module,
                line,
                format!(
                    "`{}(...)` requires a sequence iterable, got `{}`",
                    if is_min { "min" } else { "max" },
                    iter_ty.dafny_name()
                ),
            ));
        };
        let is_real = match elem_ty.as_ref() {
            Type::Int | Type::Date | Type::DateTime | Type::TimeDelta => false,
            Type::Real => true,
            other => {
                return Err(self.err_at(
                    module,
                    line,
                    format!(
                        "`{}(...)` requires ordered elements, got `{}`",
                        if is_min { "min" } else { "max" },
                        other.dafny_name()
                    ),
                ));
            }
        };

        let prefix = if is_min { "min_seq" } else { "max_seq" };
        let helper_name = self.alloc_helper_name(prefix);
        let xs_name = "xs".to_string();
        let xs_var = Expr::Var(xs_name.clone());
        let xs0 = Expr::Index {
            target: Box::new(xs_var.clone()),
            index: Box::new(Expr::IntLit(0)),
        };
        let tail = Expr::Slice {
            target: Box::new(xs_var.clone()),
            start: Some(Box::new(Expr::IntLit(1))),
            end: None,
        };
        let rec = Expr::Call {
            callee: helper_name.clone(),
            args: vec![tail],
        };
        let combined = match (is_min, is_real) {
            (true, false) => Expr::MinInt(Box::new(xs0.clone()), Box::new(rec)),
            (false, false) => Expr::MaxInt(Box::new(xs0.clone()), Box::new(rec)),
            (true, true) => Expr::MinReal(Box::new(xs0.clone()), Box::new(rec)),
            (false, true) => Expr::MaxReal(Box::new(xs0.clone()), Box::new(rec)),
        };
        let body = Expr::If {
            cond: Box::new(Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(Expr::Len(Box::new(xs_var))),
                right: Box::new(Expr::IntLit(1)),
            }),
            then_br: Box::new(xs0),
            else_br: Box::new(combined),
        };
        let spec_cmp = if is_min { ">=" } else { "<=" };
        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params: vec![Param {
                name: xs_name.clone(),
                py_name: xs_name.clone(),
                ty: Type::Seq(elem_ty.clone()),
                default: None,
            }],
            ret_ty: (*elem_ty).clone(),
            requires: vec![format!("|{xs_name}| > 0")],
            requires_locs: Vec::new(),
            ensures: vec![
                format!("result in {xs_name}"),
                format!("forall i :: 0 <= i < |{xs_name}| ==> {xs_name}[i] {spec_cmp} result"),
            ],
            ensures_locs: Vec::new(),
            decreases: vec![format!("|{xs_name}|")],
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });

        // Handle `default=None` (returns `Option<T>`) or `default=<val>` (returns `T` or `Option<T>`).
        if let Some(def_ast) = default_ast {
            let (def_expr, def_ty) = self.lower_bound_value(module, def_ast, env, None, None)?;
            let is_opt = def_ty == Type::NoneOnly
                || matches!(&def_ty, Type::Option(inner) if inner == &elem_ty);
            let res_ty = if is_opt {
                Type::Option(elem_ty.clone())
            } else {
                (*elem_ty).clone()
            };
            let def_coerced = self.coerce_expr(def_expr, &def_ty, &res_ty, line)?;
            let ys_var = self.fresh_local_name(env, "mm_seq");
            let empty_cond = Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(Expr::Len(Box::new(Expr::Var(ys_var.clone())))),
                right: Box::new(Expr::IntLit(0)),
            };
            let call_res = Expr::Call {
                callee: helper_name,
                args: vec![Expr::Var(ys_var.clone())],
            };
            let nonempty_expr = if let Expr::SeqMap { idx_var, len, body } = &iter_expr {
                let res_var = self.fresh_local_name(env, "mm_res");
                let len_str = format_expr_for_spec(len);
                let body_str = format_expr_for_spec(body);
                let assert_text = format!(
                    "forall {idx_var} :: 0 <= {idx_var} < {len_str} ==> {body_str} {spec_cmp} {res_var} by {{ forall {idx_var} | 0 <= {idx_var} < {len_str} ensures {body_str} {spec_cmp} {res_var} {{ assert {ys_var}[{idx_var}] == {body_str}; assert {ys_var}[{idx_var}] {spec_cmp} {res_var}; }} }}"
                );
                let final_val = if is_opt {
                    Expr::Some(Box::new(Expr::Var(res_var.clone())))
                } else {
                    Expr::Var(res_var.clone())
                };
                Expr::Let {
                    var: res_var,
                    val: Box::new(call_res),
                    body: Box::new(Expr::Assert {
                        expr: assert_text,
                        body: Box::new(final_val),
                        loc: Some(self.loc_at(module, line)),
                    }),
                }
            } else if is_opt {
                Expr::Some(Box::new(call_res))
            } else {
                call_res
            };
            let select = |default| Expr::If {
                cond: Box::new(empty_cond),
                then_br: Box::new(default),
                else_br: Box::new(nonempty_expr),
            };
            // Python evaluates a default argument even for a nonempty input.
            let body = if self.python_mode {
                let name = self.fresh_local_name(env, "mm_default");
                Expr::Let {
                    var: name.clone(),
                    val: Box::new(def_coerced),
                    body: Box::new(select(Expr::Var(name))),
                }
            } else {
                select(def_coerced)
            };
            return Ok((
                Expr::Let {
                    var: ys_var,
                    val: Box::new(iter_expr),
                    body: Box::new(body),
                },
                res_ty,
            ));
        }

        // When `min`/`max` is called on a direct comprehension (`seq(len, i => body)`),
        // bind the sequence and emit an automatic elementwise bound proof so callers can
        // immediately reason about `body <= result` without triggering on an anonymous `seq(...)`.
        if let Expr::SeqMap { idx_var, len, body } = &iter_expr {
            let ys_var = self.fresh_local_name(env, "mm_seq");
            let res_var = self.fresh_local_name(env, "mm_res");
            let len_str = format_expr_for_spec(len);
            let body_str = format_expr_for_spec(body);
            let assert_text = format!(
                "forall {idx_var} :: 0 <= {idx_var} < {len_str} ==> {body_str} {spec_cmp} {res_var} by {{ forall {idx_var} | 0 <= {idx_var} < {len_str} ensures {body_str} {spec_cmp} {res_var} {{ assert {ys_var}[{idx_var}] == {body_str}; assert {ys_var}[{idx_var}] {spec_cmp} {res_var}; }} }}"
            );
            return Ok((
                Expr::Let {
                    var: ys_var.clone(),
                    val: Box::new(iter_expr),
                    body: Box::new(Expr::Let {
                        var: res_var.clone(),
                        val: Box::new(Expr::Call {
                            callee: helper_name,
                            args: vec![Expr::Var(ys_var)],
                        }),
                        body: Box::new(Expr::Assert {
                            expr: assert_text,
                            body: Box::new(Expr::Var(res_var)),
                            loc: Some(self.loc_at(module, line)),
                        }),
                    }),
                },
                *elem_ty,
            ));
        }
        Ok((
            Expr::Call {
                callee: helper_name,
                args: vec![iter_expr],
            },
            *elem_ty,
        ))
    }

    pub(super) fn lower_max_by_call(
        &mut self,
        module: &str,
        iter_ast: &py::Expr,
        key_ast: &py::Expr,
        is_min: bool,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let nested = matches!(iter_ast, py::Expr::Generator(g) if g.generators.len() > 1);
        if self.python_mode {
            self.check_builtin(module, if is_min { "min" } else { "max" }, env, line)?;
        }
        let (iter_expr, iter_ty) = if let py::Expr::Generator(gen_expr) = iter_ast {
            if nested
                && !(self.python_mode
                    && matches!(key_ast, py::Expr::Lambda(lam)
                if lam.parameters.as_deref().is_some_and(|p| p.args.len() == 1
                    && p.args[0].default.is_none() && p.posonlyargs.is_empty()
                    && p.kwonlyargs.is_empty() && p.vararg.is_none() && p.kwarg.is_none())))
            {
                return Err(self.err_at(
                    module,
                    line,
                    "nested min/max requires a simple key lambda",
                ));
            }
            self.generator_sequence(module, gen_expr, env, line)?
        } else {
            self.lower_expr(module, iter_ast, env, None)?
        };
        let Type::Seq(elem_ty) = iter_ty else {
            return Err(VerifyError::new(format!(
                "line {line}: `max/min(..., key=...)` requires a sequence iterable"
            )));
        };

        let (key_param, key_expr, key_ty, cache_tag) = match key_ast {
            py::Expr::Name(n) => {
                let sym = self.loader.resolve_symbol(module, n.id.as_str())?;
                let Some(ResolvedSymbol::Function {
                    module: def_mod,
                    stmt_idx,
                }) = sym
                else {
                    return Err(VerifyError::new(format!(
                        "line {line}: unsupported `key={}` in `max/min`",
                        n.id.as_str()
                    )));
                };
                let fn_meta = self.register_fn_sig(&def_mod, n.id.as_str(), stmt_idx)?;
                let callee_dafny = fn_meta.name;
                let ret_ty = fn_meta.ret_ty;
                let p = "x".to_string();
                let call = Expr::Call {
                    callee: callee_dafny.clone(),
                    args: vec![Expr::Var(p.clone())],
                };
                (p, call, ret_ty, Some(callee_dafny))
            }
            py::Expr::Lambda(lam)
                if lam
                    .parameters
                    .as_deref()
                    .is_some_and(|ps| ps.args.len() == 1) =>
            {
                let param_py = lam.parameters.as_deref().unwrap().args[0]
                    .parameter
                    .name
                    .as_str()
                    .to_string();
                let param_dafny = sanitize_ident(&param_py);
                let mut key_env = env.clone();
                key_env.insert(param_py, param_dafny.clone(), (*elem_ty).clone());
                let (k_expr, k_ty) = self.lower_expr(module, &lam.body, &key_env, None)?;
                (param_dafny, k_expr, k_ty, None)
            }
            _ => {
                return Err(VerifyError::new(format!(
                    "line {line}: unsupported `key=` expression in `max/min`"
                )));
            }
        };

        // A recursive comparison may skip the singleton key or recompute
        // the winning key. Only total, side-effect-free projections qualify.
        if nested
            && !matches!(&key_expr, Expr::IntLit(_) | Expr::RealLit(_))
            && !matches!(&key_expr, Expr::Var(name) if name == &key_param)
            && !matches!(&key_expr, Expr::FieldAccess { target, .. } | Expr::TupleIndex { target, .. }
                if matches!(target.as_ref(), Expr::Var(name) if name == &key_param))
        {
            return Err(self.err_at(
                module,
                line,
                "nested min/max requires a total key projection",
            ));
        }

        if !matches!(
            key_ty,
            Type::Int | Type::Date | Type::DateTime | Type::TimeDelta | Type::Real
        ) {
            return Err(self.err_at(
                module,
                line,
                format!(
                    "`max/min` key must be ordered, got `{}`",
                    key_ty.dafny_name()
                ),
            ));
        }

        let (cap_params, cap_args, narrowed_vars, self_param) =
            self.collect_helper_captures(&[&key_expr], &key_param, env);
        let key_clean = rewrite_captures(&key_expr, &narrowed_vars, self_param.as_deref());

        let prefix = if is_min { "min_by" } else { "max_by" };
        if cap_params.is_empty()
            && let Some(ref tag) = cache_tag
        {
            let cache_key = ((*elem_ty).clone(), tag.clone(), is_min);
            if let Some(existing) = self.max_by_helpers.get(&cache_key) {
                return Ok((
                    Expr::Call {
                        callee: existing.clone(),
                        args: vec![iter_expr],
                    },
                    *elem_ty,
                ));
            }
        }

        let helper_name = if cap_params.is_empty()
            && let Some(ref tag) = cache_tag
        {
            let cand = format!("{prefix}_{tag}");
            let name = if self.used_helper_names.insert(cand.clone()) {
                cand
            } else {
                self.alloc_helper_name(prefix)
            };
            self.max_by_helpers
                .insert(((*elem_ty).clone(), tag.clone(), is_min), name.clone());
            name
        } else {
            self.alloc_helper_name(prefix)
        };

        let xs_name = pick_non_colliding_name("xs", &cap_params, &key_param);
        let rest_name = pick_non_colliding_name("rest", &cap_params, &key_param);
        let i_name = pick_non_colliding_name("i", &cap_params, &key_param);

        let mut params = vec![Param {
            name: xs_name.clone(),
            py_name: xs_name.clone(),
            ty: Type::Seq(elem_ty.clone()),
            default: None,
        }];
        params.extend(cap_params);

        let xs_var = Expr::Var(xs_name.clone());
        let xs0 = Expr::Index {
            target: Box::new(xs_var.clone()),
            index: Box::new(Expr::IntLit(0)),
        };
        let tail = Expr::Slice {
            target: Box::new(xs_var.clone()),
            start: Some(Box::new(Expr::IntLit(1))),
            end: None,
        };
        let mut rec_args = vec![tail];
        for p in &params[1..] {
            rec_args.push(Expr::Var(p.name.clone()));
        }

        let rest_var = Expr::Var(rest_name.clone());
        let key_xs0 = subst_expr(&key_clean, &key_param, &xs0);
        let key_rest = subst_expr(&key_clean, &key_param, &rest_var);
        let cmp_op = if is_min { BinOp::Le } else { BinOp::Ge };

        let body = Expr::If {
            cond: Box::new(Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                right: Box::new(Expr::IntLit(1)),
            }),
            then_br: Box::new(xs0.clone()),
            else_br: Box::new(Expr::Let {
                var: rest_name,
                val: Box::new(Expr::Call {
                    callee: helper_name.clone(),
                    args: rec_args,
                }),
                body: Box::new(Expr::If {
                    cond: Box::new(Expr::BinOp {
                        op: cmp_op,
                        left: Box::new(key_xs0),
                        right: Box::new(key_rest),
                    }),
                    then_br: Box::new(xs0),
                    else_br: Box::new(rest_var),
                }),
            }),
        };

        let xs_i = Expr::Index {
            target: Box::new(xs_var),
            index: Box::new(Expr::Var(i_name.clone())),
        };
        let key_i_str = format_expr_for_spec(&subst_expr(&key_clean, &key_param, &xs_i));
        let key_res_str = format_expr_for_spec(&subst_expr(
            &key_clean,
            &key_param,
            &Expr::Var("result".into()),
        ));
        let spec_cmp = if is_min { ">=" } else { "<=" };

        let order = if nested && matches!(key_expr, Expr::IntLit(_) | Expr::RealLit(_)) {
            // Constant keys make the comparison tautological. Prove the
            // stronger first-wins result without a triggerless quantifier.
            format!("result == {xs_name}[0]")
        } else {
            format!(
                "forall {i_name} :: 0 <= {i_name} < |{xs_name}| ==> {key_i_str} {spec_cmp} {key_res_str}"
            )
        };
        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: (*elem_ty).clone(),
            requires: vec![format!("|{xs_name}| > 0")],
            requires_locs: Vec::new(),
            ensures: vec![format!("result in {xs_name}"), order],
            ensures_locs: Vec::new(),
            decreases: vec![format!("|{xs_name}|")],
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });

        let mut call_args = vec![iter_expr];
        call_args.extend(cap_args);
        Ok((
            Expr::Call {
                callee: helper_name,
                args: call_args,
            },
            *elem_ty,
        ))
    }
}
