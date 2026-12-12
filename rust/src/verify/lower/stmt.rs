//! Functional statement lowering and `match` expression lowering.

use super::*;

mod declarations;
mod handlers;
mod walrus;

pub(super) type LoweredMatchPattern = (Option<Expr>, LocalEnv, Vec<(String, Expr)>);

fn filter_branch_asserts(
    inline_asserts: &[(usize, String)],
    branch_start: usize,
    branch_end: usize,
    outer_end: usize,
    include_rest: bool,
) -> Vec<(usize, String)> {
    inline_asserts
        .iter()
        .filter(|(line, _)| {
            (*line > branch_start && *line <= branch_end) || (include_rest && *line > outer_end)
        })
        .cloned()
        .collect()
}

fn filter_after_asserts(
    inline_asserts: &[(usize, String)],
    outer_end: usize,
) -> Vec<(usize, String)> {
    inline_asserts
        .iter()
        .filter(|(line, _)| *line > outer_end)
        .cloned()
        .collect()
}

impl Lowerer {
    /// Lower a pure dict-filter/diff loop (`res = {}; for k, v in src.items(): ... if cond: res[k] = val; return res`)
    /// directly into a Dafny `map k | k in src && ... :: ...` comprehension.
    pub(super) fn lower_pure_map_diff(
        &mut self,
        module: &str,
        stmts: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
    ) -> Result<Expr, VerifyError> {
        let py::Stmt::For(for_stmt) = stmts[1] else {
            unreachable!()
        };
        let py::Expr::Call(iter_call) = for_stmt.iter.as_ref() else {
            unreachable!()
        };
        let py::Expr::Attribute(iter_attr) = iter_call.func.as_ref() else {
            unreachable!()
        };
        let py::Expr::Tuple(target_tup) = for_stmt.target.as_ref() else {
            unreachable!()
        };
        let py::Expr::Name(k_name) = &target_tup.elts[0] else {
            unreachable!()
        };
        let py::Expr::Name(v_name) = &target_tup.elts[1] else {
            unreachable!()
        };

        let (src_expr, src_ty) = self.lower_expr(module, &iter_attr.value, env, None)?;
        let Type::Map(k_ty, v_ty) = src_ty else {
            return Err(VerifyError::new(
                "dict-filter `.items()` loop requires a map source",
            ));
        };
        let expected_v_ty = match ret_ty {
            Type::Map(_, rv) => Some(rv.as_ref()),
            _ => None,
        };

        let k_py = k_name.id.as_str().to_string();
        let v_py = v_name.id.as_str().to_string();
        let k_dafny = sanitize_ident(&k_py);
        let v_dafny = sanitize_ident(&v_py);

        let mut inner_env = env.clone();
        inner_env.insert(k_py.clone(), k_dafny.clone(), (*k_ty).clone());
        inner_env.insert(v_py.clone(), v_dafny.clone(), (*v_ty).clone());

        let mut bindings: Vec<(String, Expr)> = vec![(
            v_dafny.clone(),
            Expr::Index {
                target: Box::new(src_expr.clone()),
                index: Box::new(Expr::Var(k_dafny.clone())),
            },
        )];

        // Process optional local `Assign` statements before the final `if cond: res[k] = val`.
        let body_len = for_stmt.body.len();
        for stmt in &for_stmt.body[..body_len - 1] {
            if let py::Stmt::Assign(a) = stmt
                && let py::Expr::Name(n) = &a.targets[0]
            {
                let (e, ty) = self.lower_expr(module, &a.value, &inner_env, None)?;
                let dn = sanitize_ident(n.id.as_str());
                inner_env.insert(n.id.as_str().to_string(), dn.clone(), ty);
                bindings.push((dn, e));
            }
        }

        let py::Stmt::If(if_stmt) = &for_stmt.body[body_len - 1] else {
            unreachable!()
        };
        let mut cond_expr = self.lower_as_bool(module, &if_stmt.test, &inner_env)?;
        let mut val_env = inner_env.with_narrowed(&extract_positive_some(&if_stmt.test));
        self.apply_isinstance_narrowing(module, &if_stmt.test, &inner_env, &mut val_env)?;

        let py::Stmt::Assign(set_assign) = &if_stmt.body[0] else {
            unreachable!()
        };
        let (mut val_expr, val_ty) =
            self.lower_expr(module, &set_assign.value, &val_env, expected_v_ty)?;
        if let Some(ev) = expected_v_ty {
            val_expr = self.coerce_expr(val_expr, &val_ty, ev, 0)?;
        }

        // Wrap `cond_expr` with the local let-bindings (from innermost to outermost).
        for (var, val) in bindings.iter().rev() {
            cond_expr = Expr::Let {
                var: var.clone(),
                val: Box::new(val.clone()),
                body: Box::new(cond_expr),
            };
        }
        // Substitute `v_dafny` in `val_expr` directly with `src[k]` (or wrap bindings if needed).
        let src_at_k = Expr::Index {
            target: Box::new(src_expr.clone()),
            index: Box::new(Expr::Var(k_dafny.clone())),
        };
        if val_expr == Expr::Var(v_dafny.clone()) {
            val_expr = src_at_k;
        } else {
            for (var, val) in bindings.iter().rev() {
                val_expr = Expr::Let {
                    var: var.clone(),
                    val: Box::new(val.clone()),
                    body: Box::new(val_expr),
                };
            }
        }

        Ok(Expr::MapComp {
            var: k_dafny,
            map: Box::new(src_expr),
            cond: Some(Box::new(cond_expr)),
            val: Box::new(val_expr),
        })
    }

    // -------------------------------------------------------------------------
    // Pure function statement lowering (`FnBody::Expr`)
    // -------------------------------------------------------------------------

    pub(super) fn lower_stmts(
        &mut self,
        module: &str,
        stmts: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        prev_line: usize,
    ) -> Result<Expr, VerifyError> {
        let Some((first, rest)) = stmts.split_first() else {
            if env.post_init {
                return Ok(Expr::Var(env.vars["self"].0.clone()));
            }
            if matches!(ret_ty, Type::Result(ok, _) if **ok == Type::Unit) {
                return Ok(Expr::Ok(Box::new(Expr::UnitLit)));
            }
            if *ret_ty == Type::Unit {
                return Ok(Expr::UnitLit);
            }
            return Err(VerifyError::new(
                "control flow reaches end of function without returning a value",
            ));
        };

        let stmt_line = self
            .loader
            .get(module)
            .line_index
            .line_of(first.range().start().to_usize());

        // Collect any `#@ assert` directives placed between `prev_line` and `stmt_line`.
        let leading_asserts: Vec<(usize, String)> = inline_asserts
            .iter()
            .filter(|(line, _)| *line > prev_line && *line < stmt_line)
            .cloned()
            .collect();

        let inner = self
            .lower_stmt_core(module, first, rest, env, ret_ty, inline_asserts, stmt_line)
            .map_err(|e| self.enrich_err(module, e))?;

        let assert_ctx = if leading_asserts.is_empty() {
            None
        } else {
            Some(self.build_spec_ctx_from_env(env, ret_ty))
        };
        let mut wrapped = inner;
        for (aline, a) in leading_asserts.into_iter().rev() {
            let desugared = match &assert_ctx {
                Some(ctx) => self.desugar_inline_spec(&a, env, ctx),
                None => a,
            };
            wrapped = Expr::Assert {
                expr: desugared,
                body: Box::new(wrapped),
                loc: Some(self.loc_at(module, aline)),
            };
        }
        Ok(wrapped)
    }

    pub(super) fn lower_raise_expr(
        &mut self,
        module: &str,
        raise_stmt: &py::StmtRaise,
        env: &LocalEnv,
        ret_ty: &Type,
        stmt_line: usize,
    ) -> Result<Expr, VerifyError> {
        let Type::Result(_, err_ty) = ret_ty else {
            return Err(VerifyError::new(format!(
                "line {stmt_line}: `raise` inside function without Result return type"
            )));
        };
        let err_dc_name = match err_ty.as_ref() {
            Type::Dataclass(n) => n.clone(),
            other => other.dafny_name(),
        };
        if self.python_mode
            && let Some(error) = self.python_exception(module, raise_stmt, env, &err_dc_name)?
        {
            return Ok(error);
        }
        let msg_expr = match raise_stmt.exc.as_deref() {
            Some(py::Expr::Call(c)) if !c.arguments.args.is_empty() => {
                let (e, ty) =
                    self.lower_expr(module, &c.arguments.args[0], env, Some(&Type::Str))?;
                if self.python_mode && self.contains_dynamic_object(&ty) {
                    return Err(self.err_at(module, stmt_line, "cannot stringify an opaque value"));
                }
                self.format_value_as_str(e, &ty)
            }
            _ => Expr::StrLit(String::new()),
        };
        Ok(Expr::Err(Box::new(Expr::DataclassCtor {
            type_name: err_dc_name,
            qualified: false,
            args: vec![msg_expr],
        })))
    }

    pub(super) fn lower_return_value(
        &mut self,
        module: &str,
        value: Option<&py::Expr>,
        env: &LocalEnv,
        ret_ty: &Type,
        stmt_line: usize,
    ) -> Result<Expr, VerifyError> {
        match value {
            None => {
                if matches!(ret_ty, Type::Result(ok, _) if **ok == Type::Unit) {
                    Ok(Expr::Ok(Box::new(Expr::UnitLit)))
                } else if *ret_ty == Type::Unit {
                    Ok(Expr::UnitLit)
                } else {
                    Err(VerifyError::new(format!(
                        "line {stmt_line}: bare `return` is not supported"
                    )))
                }
            }
            Some(val_ast) => {
                if let Type::Result(ok_ty, _) = ret_ty {
                    if matches!(val_ast, py::Expr::NoneLiteral(_)) && **ok_ty == Type::Unit {
                        return Ok(Expr::Ok(Box::new(Expr::UnitLit)));
                    }
                    let (expr, ty) =
                        self.lower_bound_value(module, val_ast, env, Some(ok_ty), Some(ret_ty))?;
                    self.check_sequence_return(module, env, val_ast, &expr, stmt_line)?;
                    if &ty == ret_ty {
                        return Ok(expr);
                    }
                    let coerced =
                        self.coerce_expr_with_env(expr, &ty, ok_ty, Some(val_ast), env, stmt_line)?;
                    Ok(Expr::Ok(Box::new(coerced)))
                } else {
                    let (expr, ty) =
                        self.lower_bound_value(module, val_ast, env, Some(ret_ty), None)?;
                    self.check_sequence_return(module, env, val_ast, &expr, stmt_line)?;
                    self.coerce_expr_with_env(expr, &ty, ret_ty, Some(val_ast), env, stmt_line)
                }
            }
        }
    }

    pub(super) fn is_uuid_ctor_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
    ) -> Result<bool, VerifyError> {
        if call.arguments.args.len() != 1 || !call.arguments.keywords.is_empty() {
            return Ok(false);
        }
        match call.func.as_ref() {
            py::Expr::Name(n) => {
                if env.vars.contains_key(n.id.as_str()) || env.local_fns.contains_key(n.id.as_str())
                {
                    return Ok(false);
                }
                Ok(matches!(
                    self.loader.resolve_symbol(module, n.id.as_str())?,
                    Some(ResolvedSymbol::Stdlib(ref fqn)) if fqn == "uuid.UUID"
                ))
            }
            py::Expr::Attribute(attr)
                if attr.value.as_name_expr().is_some_and(|n| {
                    !env.vars.contains_key(n.id.as_str())
                        && !env.local_fns.contains_key(n.id.as_str())
                }) =>
            {
                Ok(self.resolve_qualified_attr_fqn(module, &call.func)
                    == Some(("uuid".to_string(), "UUID".to_string())))
            }
            _ => Ok(false),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_try_stmt(
        &mut self,
        module: &str,
        try_stmt: &py::StmtTry,
        rest: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        stmt_line: usize,
    ) -> Result<Expr, VerifyError> {
        self.check_value_handler(module, try_stmt, env, stmt_line)?;
        if !try_stmt.finalbody.is_empty() {
            return Err(VerifyError::new(format!(
                "line {stmt_line}: `try ... finally` is not supported"
            )));
        }
        if !try_stmt.orelse.is_empty() {
            return Err(VerifyError::new(format!(
                "line {stmt_line}: `try ... else` is not supported"
            )));
        }
        if self.python_mode
            && let Some(value) = self.try_workspace_result(
                module,
                try_stmt,
                rest,
                env,
                ret_ty,
                inline_asserts,
                stmt_line,
            )?
        {
            return Ok(value);
        }
        // Support:
        // 1. `try: return UUID(expr) except ValueError: <fallback>`
        // 2. `try: x = UUID(expr) except ValueError: <fallback>` (and `x: UUID = UUID(expr)`)
        if try_stmt.body.len() == 1 && try_stmt.handlers.len() == 1 {
            let uuid_pattern: Option<(Option<String>, &py::Expr)> = match &try_stmt.body[0] {
                py::Stmt::Return(py::StmtReturn {
                    value: Some(ret_val),
                    ..
                }) => match ret_val.as_ref() {
                    py::Expr::Call(call) if self.is_uuid_ctor_call(module, call, env)? => {
                        Some((None, &call.arguments.args[0]))
                    }
                    _ => None,
                },
                py::Stmt::Assign(a) if a.targets.len() == 1 => {
                    match (&a.targets[0], a.value.as_ref()) {
                        (py::Expr::Name(tn), py::Expr::Call(call))
                            if self.is_uuid_ctor_call(module, call, env)? =>
                        {
                            Some((Some(tn.id.as_str().to_string()), &call.arguments.args[0]))
                        }
                        _ => None,
                    }
                }
                py::Stmt::AnnAssign(a) => match (a.target.as_ref(), a.value.as_deref()) {
                    (py::Expr::Name(tn), Some(py::Expr::Call(call)))
                        if self.is_uuid_ctor_call(module, call, env)? =>
                    {
                        Some((Some(tn.id.as_str().to_string()), &call.arguments.args[0]))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((bind_py_name, arg_ast)) = uuid_pattern {
                let (arg_e, arg_ty) = self.lower_expr(module, arg_ast, env, None)?;
                let parse_expr = if arg_ty == Type::Uuid {
                    Expr::Some(Box::new(arg_e))
                } else {
                    let arg_s = self.coerce_expr(arg_e, &arg_ty, &Type::Str, stmt_line)?;
                    Expr::ParseUuid(Box::new(arg_s))
                };
                let py::ExceptHandler::ExceptHandler(handler) = &try_stmt.handlers[0];
                let handler_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(handler.range().start().to_usize());
                let try_end_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(try_stmt.range().end().to_usize());
                let handler_stmts: Vec<&py::Stmt> = handler.body.iter().collect();
                let handler_returns = branch_definitely_returns(&handler_stmts);
                let mut combined_handler = handler_stmts;
                if !handler_returns {
                    combined_handler.extend_from_slice(rest);
                }
                let handler_asserts = filter_branch_asserts(
                    inline_asserts,
                    handler_line,
                    try_end_line,
                    try_end_line,
                    !handler_returns,
                );
                let fallback_expr = self.lower_stmts(
                    module,
                    &combined_handler,
                    env,
                    ret_ty,
                    &handler_asserts,
                    handler_line,
                )?;
                match bind_py_name {
                    None => {
                        if fallback_expr == Expr::NoneLit
                            && *ret_ty == Type::Option(Box::new(Type::Uuid))
                            && matches!(parse_expr, Expr::ParseUuid(_))
                        {
                            return Ok(parse_expr);
                        }
                        let v_name = self.fresh_local_name(env, "parsed_uuid");
                        let some_body = self.coerce_expr(
                            Expr::Var(v_name.clone()),
                            &Type::Uuid,
                            ret_ty,
                            stmt_line,
                        )?;
                        return Ok(Expr::Match {
                            scrutinee: Box::new(parse_expr),
                            arms: vec![
                                (MatchPattern::CtorBind("Some".into(), v_name), some_body),
                                (MatchPattern::Ctor("None".into()), fallback_expr),
                            ],
                        });
                    }
                    Some(py_var) => {
                        let dafny_var = if py_var == "_" {
                            self.fresh_local_name(env, "parsed_uuid")
                        } else {
                            self.fresh_local_name(env, &sanitize_ident(&py_var))
                        };
                        let mut next_env = env.clone();
                        if py_var != "_" {
                            next_env.insert(py_var, dafny_var.clone(), Type::Uuid);
                        }
                        let after_asserts = filter_after_asserts(inline_asserts, try_end_line);
                        let some_body = self.lower_stmts(
                            module,
                            rest,
                            &next_env,
                            ret_ty,
                            &after_asserts,
                            try_end_line,
                        )?;
                        return Ok(Expr::Match {
                            scrutinee: Box::new(parse_expr),
                            arms: vec![
                                (MatchPattern::CtorBind("Some".into(), dafny_var), some_body),
                                (MatchPattern::Ctor("None".into()), fallback_expr),
                            ],
                        });
                    }
                }
            }
        }
        // Support `try: return EnumType(raw) except ValueError: return fallback`
        // and `try: return cls(raw) except ValueError: return fallback` inside StrEnum @classmethods.
        if try_stmt.body.len() == 1
            && try_stmt.handlers.len() == 1
            && let py::Stmt::Return(py::StmtReturn {
                value: Some(ret_val),
                ..
            }) = &try_stmt.body[0]
            && let py::Expr::Call(call) = ret_val.as_ref()
            && let py::Expr::Name(enum_cls) = call.func.as_ref()
            && !env.vars.contains_key(enum_cls.id.as_str())
            && !env.local_fns.contains_key(enum_cls.id.as_str())
            && call.arguments.args.len() == 1
            && call.arguments.keywords.is_empty()
        {
            let resolved_enum_name: Option<String> = if enum_cls.id.as_str() == "cls" {
                env.current_cls
                    .as_ref()
                    .filter(|c| self.enum_indices.contains_key(*c))
                    .cloned()
            } else if let Some(ResolvedSymbol::Class {
                module: def_mod,
                stmt_idx,
            }) = self.loader.resolve_symbol(module, enum_cls.id.as_str())?
            {
                match self.register_class_type(&def_mod, stmt_idx)? {
                    Type::Enum(en) => Some(en),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(enum_name) = resolved_enum_name {
                let (arg_e, arg_ty) =
                    self.lower_expr(module, &call.arguments.args[0], env, None)?;
                if arg_ty == Type::Enum(enum_name.clone()) {
                    return self.coerce_expr(arg_e, &arg_ty, ret_ty, stmt_line);
                }
                let eidx = self.enum_indices[&enum_name];
                self.enums[eidx].emit_parse_fn = true;
                let arg_e = self.coerce_expr(arg_e, &arg_ty, &Type::Str, stmt_line)?;
                let parse_expr = Expr::EnumParse {
                    enum_name: enum_name.clone(),
                    expr: Box::new(arg_e),
                };
                let py::ExceptHandler::ExceptHandler(handler) = &try_stmt.handlers[0];
                let handler_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(handler.range().start().to_usize());
                let try_end_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(try_stmt.range().end().to_usize());
                let handler_stmts: Vec<&py::Stmt> = handler.body.iter().collect();
                let handler_returns = branch_definitely_returns(&handler_stmts);
                let mut combined_handler = handler_stmts;
                if !handler_returns {
                    combined_handler.extend_from_slice(rest);
                }
                let handler_asserts = filter_branch_asserts(
                    inline_asserts,
                    handler_line,
                    try_end_line,
                    try_end_line,
                    !handler_returns,
                );
                let fallback_expr = self.lower_stmts(
                    module,
                    &combined_handler,
                    env,
                    ret_ty,
                    &handler_asserts,
                    handler_line,
                )?;
                if fallback_expr == Expr::NoneLit
                    && *ret_ty == Type::Option(Box::new(Type::Enum(enum_name.clone())))
                {
                    return Ok(parse_expr);
                }
                let v_name = self.fresh_local_name(env, "parsed");
                let some_body = self.coerce_expr(
                    Expr::Var(v_name.clone()),
                    &Type::Enum(enum_name),
                    ret_ty,
                    stmt_line,
                )?;
                return Ok(Expr::Match {
                    scrutinee: Box::new(parse_expr),
                    arms: vec![
                        (MatchPattern::CtorBind("Some".into(), v_name), some_body),
                        (MatchPattern::Ctor("None".into()), fallback_expr),
                    ],
                });
            }
        }
        Err(VerifyError::new(format!(
            "line {stmt_line}: unsupported `try`/`except` pattern in pure function lowering"
        )))
    }

    /// Lift a nested `def helper(...) -> R:` inside a function into a module-level pure `function`
    /// (also lifting tail-updating `while` loops inside the helper to a tail-recursive `function`).
    pub(super) fn lift_nested_fn(
        &mut self,
        module: &str,
        nested: &py::StmtFunctionDef,
        env: &mut LocalEnv,
        stmt_line: usize,
    ) -> Result<(), VerifyError> {
        let py_name = nested.name.as_str().to_string();
        let mut param_metas = Vec::new();
        let all_params = nested
            .parameters
            .posonlyargs
            .iter()
            .chain(nested.parameters.args.iter())
            .chain(nested.parameters.kwonlyargs.iter());
        for p in all_params {
            let p_py_name = p.parameter.name.as_str().to_string();
            let ann = p.parameter.annotation.as_deref().ok_or_else(|| {
                VerifyError::new(format!(
                    "line {stmt_line}: parameter `{p_py_name}` of nested `{py_name}` is missing a type annotation"
                ))
            })?;
            let ty = self.lower_type(module, ann)?;
            param_metas.push(FnParamMeta {
                name: sanitize_ident(&p_py_name),
                py_name: p_py_name,
                ty,
                default_expr: p.default.as_deref().cloned(),
            });
        }
        let ret_ann = nested.returns.as_deref().ok_or_else(|| {
            VerifyError::new(format!(
                "line {stmt_line}: nested function `{py_name}` is missing a return type annotation"
            ))
        })?;
        let ret_ty = self.lower_type(module, ret_ann)?;
        let helper_name = self.alloc_helper_name(&sanitize_ident(&py_name));
        let params = self.lower_params(module, &param_metas)?;

        let mut inner_env = LocalEnv::default();
        for p in &param_metas {
            inner_env.insert(p.py_name.clone(), p.name.clone(), p.ty.clone());
        }
        let exec_stmts: Vec<&py::Stmt> = nested
            .body
            .iter()
            .enumerate()
            .filter(|(i, s)| !(*i == 0 && is_docstring_stmt(s)))
            .map(|(_, s)| s)
            .collect();

        let body_expr = self.lower_nested_stmts(
            module,
            &exec_stmts,
            &inner_env,
            &ret_ty,
            &helper_name,
            stmt_line,
        )?;

        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: ret_ty.clone(),
            requires: Vec::new(),
            requires_locs: Vec::new(),
            ensures: Vec::new(),
            ensures_locs: Vec::new(),
            decreases: Vec::new(),
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body_expr)),
            loc: Some(self.loc_at(module, stmt_line)),
        });

        env.local_fns
            .insert(py_name, (helper_name, param_metas, ret_ty));
        Ok(())
    }

    pub(super) fn lower_nested_stmts(
        &mut self,
        module: &str,
        stmts: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        prefix_name: &str,
        stmt_line: usize,
    ) -> Result<Expr, VerifyError> {
        let Some((first, rest)) = stmts.split_first() else {
            return Err(VerifyError::new(format!(
                "line {stmt_line}: nested function reaches end without returning"
            )));
        };
        match first {
            py::Stmt::While(while_stmt) => {
                // Support tail-updating single-variable while loop:
                //   while cond: var = expr
                //   return ret_expr
                if while_stmt.body.len() == 1
                    && let py::Stmt::Assign(a) = &while_stmt.body[0]
                    && a.targets.len() == 1
                    && let py::Expr::Name(target_n) = &a.targets[0]
                    && let Some((cur_dafny, var_ty)) = env.vars.get(target_n.id.as_str()).cloned()
                {
                    let loop_fn_name = self.alloc_helper_name(&format!("{prefix_name}_loop"));
                    let param_name = sanitize_ident(target_n.id.as_str());
                    let mut loop_env = env.clone();
                    loop_env.insert(
                        target_n.id.as_str().to_string(),
                        param_name.clone(),
                        var_ty.clone(),
                    );
                    let cond = self.lower_as_bool(module, &while_stmt.test, &loop_env)?;
                    let (step_e, step_ty) =
                        self.lower_expr(module, &a.value, &loop_env, Some(&var_ty))?;
                    let step_e = self.coerce_expr(step_e, &step_ty, &var_ty, stmt_line)?;
                    let after_expr =
                        self.lower_stmts(module, rest, &loop_env, ret_ty, &[], stmt_line)?;

                    let decreases = match &var_ty {
                        Type::Str | Type::Seq(_) | Type::Set(_) => vec![format!("|{param_name}|")],
                        Type::Int => vec![param_name.clone()],
                        _ => Vec::new(),
                    };

                    let loop_body = Expr::If {
                        cond: Box::new(cond),
                        then_br: Box::new(Expr::Call {
                            callee: loop_fn_name.clone(),
                            args: vec![step_e],
                        }),
                        else_br: Box::new(after_expr),
                    };

                    self.helper_functions.push(FunctionDecl {
                        name: loop_fn_name.clone(),
                        params: vec![Param {
                            name: param_name.clone(),
                            py_name: target_n.id.as_str().to_string(),
                            ty: var_ty,
                            default: None,
                        }],
                        ret_ty: ret_ty.clone(),
                        requires: Vec::new(),
                        requires_locs: Vec::new(),
                        ensures: Vec::new(),
                        ensures_locs: Vec::new(),
                        decreases,
                        decreases_locs: Vec::new(),
                        assume_pure: false,
                        is_method: false,
                        is_static: false,
                        body: Some(FnBody::Expr(loop_body)),
                        loc: Some(self.loc_at(module, stmt_line)),
                    });

                    return Ok(Expr::Call {
                        callee: loop_fn_name,
                        args: vec![Expr::Var(cur_dafny)],
                    });
                }
                Err(VerifyError::new(format!(
                    "line {stmt_line}: unsupported `while` loop in nested pure function"
                )))
            }
            py::Stmt::Assign(a) if a.targets.len() == 1 => {
                if let py::Expr::Name(n) = &a.targets[0] {
                    let target_py = n.id.as_str();
                    let (val_e, val_ty) = self.lower_expr(module, &a.value, env, None)?;
                    let dafny_var = self.fresh_local_name(env, &sanitize_ident(target_py));
                    let mut next_env = env.clone();
                    next_env.insert(target_py.to_string(), dafny_var.clone(), val_ty);
                    let body = self.lower_nested_stmts(
                        module,
                        rest,
                        &next_env,
                        ret_ty,
                        prefix_name,
                        stmt_line,
                    )?;
                    return Ok(Expr::Let {
                        var: dafny_var,
                        val: Box::new(val_e),
                        body: Box::new(body),
                    });
                }
                self.lower_stmts(module, stmts, env, ret_ty, &[], 0)
            }
            _ => self.lower_stmts(module, stmts, env, ret_ty, &[], 0),
        }
    }

    /// The empty indexing expression is polymorphic and carries its own
    /// impossible bounds check. It cannot provide an assumed return value.
    fn impossible_branch(&self, module: &str, line: usize) -> Expr {
        Expr::Assert {
            expr: "false".into(),
            body: Box::new(Expr::Index {
                target: Box::new(Expr::SeqLit(Vec::new())),
                index: Box::new(Expr::IntLit(0)),
            }),
            loc: Some(self.loc_at(module, line)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_stmt_core(
        &mut self,
        module: &str,
        stmt: &py::Stmt,
        rest: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        stmt_line: usize,
    ) -> Result<Expr, VerifyError> {
        if self.python_mode
            && let py::Stmt::Assign(assign) = stmt
            && pop::candidate(&assign.value)
        {
            let mut next = env.clone();
            let mut bindings = Vec::new();
            if let Some(rewritten) = self.lower_pop(
                module,
                assign,
                &mut next,
                pop::Bindings::Function(&mut bindings),
                stmt_line,
            )? {
                let mut body = self.lower_stmt_core(
                    module,
                    &py::Stmt::Assign(rewritten),
                    rest,
                    &next,
                    ret_ty,
                    inline_asserts,
                    stmt_line,
                )?;
                for (var, value) in bindings.into_iter().rev() {
                    body = Expr::Let {
                        var,
                        val: Box::new(value),
                        body: Box::new(body),
                    };
                }
                return Ok(body);
            }
        }
        if let Some((assignment, branch)) = self.split_walrus(module, stmt, env)? {
            let mut continuation = vec![&branch];
            continuation.extend_from_slice(rest);
            return self.lower_stmt_core(
                module,
                &assignment,
                &continuation,
                env,
                ret_ty,
                inline_asserts,
                stmt_line,
            );
        }
        if self.is_assert_never_stmt(module, stmt, env)
            || matches!(stmt, py::Stmt::Assert(a)
                if matches!(a.test.as_ref(), py::Expr::BooleanLiteral(b) if !b.value))
        {
            return Ok(self.impossible_branch(module, stmt_line));
        }
        if env.post_init {
            match stmt {
                py::Stmt::Return(r)
                    if r.value
                        .as_deref()
                        .is_none_or(|v| matches!(v, py::Expr::NoneLiteral(_))) =>
                {
                    return Ok(Expr::Var(env.vars["self"].0.clone()));
                }
                py::Stmt::Return(_) => {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "unexpected post-init return value",
                    ));
                }
                py::Stmt::Raise(_) => return Ok(self.impossible_branch(module, stmt_line)),
                py::Stmt::Expr(e) if let py::Expr::Call(call) = e.value.as_ref() => {
                    let mut next = env.clone();
                    let (var, value) =
                        self.hook_call(module, call, &e.value, &mut next, stmt_line)?;
                    let body =
                        self.lower_stmts(module, rest, &next, ret_ty, inline_asserts, stmt_line)?;
                    return Ok(Expr::Let {
                        var,
                        val: Box::new(value),
                        body: Box::new(body),
                    });
                }
                _ => {}
            }
        }
        match stmt {
            py::Stmt::Assert(a) => {
                let (condition, next) = self.lower_python_assert(module, &a.test, env)?;
                let name = self.fresh_local_name(env, &format!("assert_test_{stmt_line}"));
                let body =
                    self.lower_stmts(module, rest, &next, ret_ty, inline_asserts, stmt_line)?;
                Ok(Expr::Let {
                    var: name.clone(),
                    val: Box::new(condition),
                    body: Box::new(Expr::Assert {
                        expr: name,
                        body: Box::new(body),
                        loc: Some(self.loc_at(module, stmt_line)),
                    }),
                })
            }
            py::Stmt::Return(ret) => {
                self.lower_return_value(module, ret.value.as_deref(), env, ret_ty, stmt_line)
            }
            py::Stmt::Raise(raise_stmt) => {
                self.lower_raise_expr(module, raise_stmt, env, ret_ty, stmt_line)
            }
            py::Stmt::Try(try_stmt) => self.lower_try_stmt(
                module,
                try_stmt,
                rest,
                env,
                ret_ty,
                inline_asserts,
                stmt_line,
            ),
            py::Stmt::FunctionDef(nested) => {
                let nested_end = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(nested.range().end().to_usize());
                let mut next_env = env.clone();
                self.lift_nested_fn(module, nested, &mut next_env, stmt_line)?;
                let after_asserts = filter_after_asserts(inline_asserts, nested_end);
                self.lower_stmts(module, rest, &next_env, ret_ty, &after_asserts, nested_end)
            }
            py::Stmt::Assign(assign) => {
                if assign.targets.len() != 1 {
                    return Err(VerifyError::new(format!(
                        "line {stmt_line}: chained assignments are not supported"
                    )));
                }
                match &assign.targets[0] {
                    py::Expr::Name(target_name) => {
                        let target_py = target_name.id.as_str();
                        if target_py == "_" {
                            let (val_expr, val_ty) = self.lower_bound_value(
                                module,
                                &assign.value,
                                env,
                                None,
                                Some(ret_ty),
                            )?;
                            // Propagate Result Err even when binding is discarded (`_ = check(...)`).
                            if let (Type::Result(_, rhs_err), Type::Result(_, fn_err)) =
                                (&val_ty, ret_ty)
                                && rhs_err == fn_err
                            {
                                let err_var = self.fresh_local_name(env, "err");
                                let ok_var = self.fresh_local_name(env, "discard");
                                let body = self.lower_stmts(
                                    module,
                                    rest,
                                    env,
                                    ret_ty,
                                    inline_asserts,
                                    stmt_line,
                                )?;
                                return Ok(Expr::Match {
                                    scrutinee: Box::new(val_expr),
                                    arms: vec![
                                        (
                                            MatchPattern::CtorBind("Err".into(), err_var.clone()),
                                            Expr::Err(Box::new(Expr::Var(err_var))),
                                        ),
                                        (MatchPattern::CtorBind("Ok".into(), ok_var), body),
                                    ],
                                });
                            }
                            let body = self.lower_stmts(
                                module,
                                rest,
                                env,
                                ret_ty,
                                inline_asserts,
                                stmt_line,
                            )?;
                            if expr_is_total_trivial(&val_expr) {
                                return Ok(body);
                            }
                            let discard_var = self.fresh_local_name(env, "discard");
                            return Ok(Expr::Let {
                                var: discard_var,
                                val: Box::new(val_expr),
                                body: Box::new(body),
                            });
                        }
                        let (val_expr, val_ty) =
                            self.lower_bound_value(module, &assign.value, env, None, Some(ret_ty))?;
                        let base_dafny = sanitize_ident(target_py);
                        let dafny_var = self.fresh_local_name(env, &base_dafny);
                        // Monadic Result bind when RHS produces Result<OkTy, ErrTy> inside Result<_, ErrTy> fn.
                        if let (Type::Result(ok_ty, rhs_err), Type::Result(_, fn_err)) =
                            (&val_ty, ret_ty)
                            && rhs_err == fn_err
                        {
                            let err_var = self.fresh_local_name(env, "err");
                            let mut next_env = env.clone();
                            next_env.insert(
                                target_py.to_string(),
                                dafny_var.clone(),
                                (**ok_ty).clone(),
                            );
                            let body = self.lower_stmts(
                                module,
                                rest,
                                &next_env,
                                ret_ty,
                                inline_asserts,
                                stmt_line,
                            )?;
                            return Ok(Expr::Match {
                                scrutinee: Box::new(val_expr),
                                arms: vec![
                                    (
                                        MatchPattern::CtorBind("Err".into(), err_var.clone()),
                                        Expr::Err(Box::new(Expr::Var(err_var))),
                                    ),
                                    (MatchPattern::CtorBind("Ok".into(), dafny_var), body),
                                ],
                            });
                        }
                        let mut next_env = env.clone();
                        next_env.insert(target_py.to_string(), dafny_var.clone(), val_ty);
                        self.track_sequence(
                            module,
                            env,
                            &mut next_env,
                            target_py,
                            &assign.value,
                            &val_expr,
                        );
                        let body = self.lower_stmts(
                            module,
                            rest,
                            &next_env,
                            ret_ty,
                            inline_asserts,
                            stmt_line,
                        )?;
                        Ok(Expr::Let {
                            var: dafny_var,
                            val: Box::new(val_expr),
                            body: Box::new(body),
                        })
                    }
                    py::Expr::Tuple(t) => {
                        let (val_expr, val_ty) =
                            self.lower_expr(module, &assign.value, env, None)?;
                        let (elem_tys, sequence) = match val_ty {
                            Type::Tuple(types) => (types, false),
                            Type::Seq(elem) if self.python_mode => {
                                (vec![*elem; t.elts.len()], true)
                            }
                            _ => {
                                return Err(VerifyError::new(format!(
                                    "line {stmt_line}: tuple unpacking requires a tuple value"
                                )));
                            }
                        };
                        if elem_tys.len() != t.elts.len() {
                            return Err(VerifyError::new(format!(
                                "line {stmt_line}: tuple unpacking arity mismatch"
                            )));
                        }
                        let tmp = self.fresh_local_name(env, "tup");
                        let mut next_env = env.clone();
                        let mut bindings = Vec::new();
                        for (idx, elt) in t.elts.iter().enumerate() {
                            let py::Expr::Name(n) = elt else {
                                return Err(VerifyError::new(format!(
                                    "line {stmt_line}: nested tuple unpacking is not supported"
                                )));
                            };
                            let py_n = n.id.as_str();
                            if py_n != "_" {
                                let dafny_n =
                                    self.fresh_local_name(&next_env, &sanitize_ident(py_n));
                                next_env.insert(
                                    py_n.to_string(),
                                    dafny_n.clone(),
                                    elem_tys[idx].clone(),
                                );
                                // All right-hand expressions see the original bindings, even in a swap.
                                if let (py::Expr::Tuple(rhs), Expr::TupleLit(values)) =
                                    (assign.value.as_ref(), &val_expr)
                                    && rhs.elts.len() == values.len()
                                    && values.len() == elem_tys.len()
                                {
                                    self.track_sequence(
                                        module,
                                        env,
                                        &mut next_env,
                                        py_n,
                                        &rhs.elts[idx],
                                        &values[idx],
                                    );
                                }
                                bindings.push((dafny_n, idx));
                            }
                        }
                        let mut body = self.lower_stmts(
                            module,
                            rest,
                            &next_env,
                            ret_ty,
                            inline_asserts,
                            stmt_line,
                        )?;
                        for (dafny_n, idx) in bindings.into_iter().rev() {
                            body = Expr::Let {
                                var: dafny_n,
                                val: Box::new(if sequence {
                                    Expr::Index {
                                        target: Box::new(Expr::Var(tmp.clone())),
                                        index: Box::new(Expr::IntLit(idx as i64)),
                                    }
                                } else {
                                    Expr::TupleIndex {
                                        target: Box::new(Expr::Var(tmp.clone())),
                                        index: idx,
                                    }
                                }),
                                body: Box::new(body),
                            };
                        }
                        if sequence {
                            body = Expr::Assert {
                                expr: format!("|{tmp}| == {}", t.elts.len()),
                                body: Box::new(body),
                                loc: Some(self.loc_at(module, stmt_line)),
                            };
                        }
                        Ok(Expr::Let {
                            var: tmp,
                            val: Box::new(val_expr),
                            body: Box::new(body),
                        })
                    }
                    _ => Err(VerifyError::new(format!(
                        "line {stmt_line}: only simple local variable or tuple assignments are supported"
                    ))),
                }
            }
            py::Stmt::AnnAssign(ann) => {
                let py::Expr::Name(target_name) = ann.target.as_ref() else {
                    return Err(VerifyError::new(format!(
                        "line {stmt_line}: only simple annotated local bindings are supported"
                    )));
                };
                let Some(val_ast) = ann.value.as_deref() else {
                    if let Some((next, tail)) = rest.split_first()
                        && let Some(initialized) = self.initialize_local(module, ann, next, env)
                    {
                        let mut continuation = vec![&initialized];
                        continuation.extend_from_slice(tail);
                        return self.lower_stmts(
                            module,
                            &continuation,
                            env,
                            ret_ty,
                            inline_asserts,
                            stmt_line,
                        );
                    }
                    return Err(VerifyError::new(format!(
                        "line {stmt_line}: uninitialized variable declaration is not supported"
                    )));
                };
                let decl_ty = self.lower_type(module, &ann.annotation)?;
                let (val_expr, val_ty) =
                    self.lower_bound_value(module, val_ast, env, Some(&decl_ty), None)?;
                // A local annotated object retains the concrete type of its initializer.
                let decl_ty = if self.python_mode
                    && matches!(&decl_ty,Type::Opaque(n) if n=="PyObject")
                    && matches!(
                        val_ty,
                        Type::Union(_)
                            | Type::Dataclass(_)
                            | Type::Enum(_)
                            | Type::Str
                            | Type::Bool
                            | Type::Int
                    ) {
                    val_ty.clone()
                } else {
                    decl_ty
                };
                let val_expr = self.coerce_expr(val_expr, &val_ty, &decl_ty, stmt_line)?;
                // Dafny cannot infer an empty map's value type from a
                // subsequent dynamic tag test on a lookup.
                let val_expr = if self.python_mode
                    && matches!(&val_expr, Expr::MapLit(entries) if entries.is_empty())
                    && let Type::Map(key, value) = &decl_ty
                {
                    Expr::EmptyMap {
                        key: key.as_ref().clone(),
                        value: value.as_ref().clone(),
                    }
                } else {
                    val_expr
                };
                let target_py = target_name.id.as_str();
                if target_py == "_" {
                    let body =
                        self.lower_stmts(module, rest, env, ret_ty, inline_asserts, stmt_line)?;
                    if expr_is_total_trivial(&val_expr) {
                        return Ok(body);
                    }
                    let discard_var = self.fresh_local_name(env, "discard");
                    return Ok(Expr::Let {
                        var: discard_var,
                        val: Box::new(val_expr),
                        body: Box::new(body),
                    });
                }
                let dafny_var = self.fresh_local_name(env, &sanitize_ident(target_py));
                let mut next_env = env.clone();
                next_env.insert(target_py.to_string(), dafny_var.clone(), decl_ty);
                self.track_sequence(module, env, &mut next_env, target_py, val_ast, &val_expr);
                let body =
                    self.lower_stmts(module, rest, &next_env, ret_ty, inline_asserts, stmt_line)?;
                Ok(Expr::Let {
                    var: dafny_var,
                    val: Box::new(val_expr),
                    body: Box::new(body),
                })
            }
            py::Stmt::If(if_stmt) => self.lower_if_stmt(
                module,
                if_stmt,
                rest,
                env,
                ret_ty,
                inline_asserts,
                stmt_line,
            ),
            py::Stmt::Match(match_stmt) => self.lower_match_expr(
                module,
                match_stmt,
                rest,
                env,
                ret_ty,
                inline_asserts,
                stmt_line,
            ),
            py::Stmt::Pass(_) => {
                self.lower_stmts(module, rest, env, ret_ty, inline_asserts, stmt_line)
            }
            py::Stmt::Expr(e) if matches!(e.value.as_ref(), py::Expr::StringLiteral(_)) => {
                self.lower_stmts(module, rest, env, ret_ty, inline_asserts, stmt_line)
            }
            py::Stmt::Expr(e) if matches!(e.value.as_ref(), py::Expr::Call(_)) => {
                let py::Expr::Call(call) = e.value.as_ref() else {
                    unreachable!()
                };
                // Straight-line local list `.append(item)` in pure functions -> immutable `var xs := xs + [item];`
                if let py::Expr::Attribute(attr) = call.func.as_ref()
                    && matches!(attr.attr.as_str(), "append" | "extend")
                    && call.arguments.args.len() == 1
                    && call.arguments.keywords.is_empty()
                    && let py::Expr::Name(list_name) = attr.value.as_ref()
                    && let Some((dafny_list, Type::Seq(elem_ty))) =
                        env.vars.get(list_name.id.as_str()).cloned()
                {
                    let items = self.list_items(module, call, env, &elem_ty, stmt_line)?;
                    let new_var = self.fresh_local_name(env, &dafny_list);
                    let mut next_env = env.clone();
                    next_env.insert(
                        list_name.id.as_str().to_string(),
                        new_var.clone(),
                        Type::Seq(elem_ty),
                    );
                    let body = self.lower_stmts(
                        module,
                        rest,
                        &next_env,
                        ret_ty,
                        inline_asserts,
                        stmt_line,
                    )?;
                    return Ok(Expr::Let {
                        var: new_var,
                        val: Box::new(Expr::BinOp {
                            op: BinOp::Add,
                            left: Box::new(Expr::Var(dafny_list)),
                            right: Box::new(items),
                        }),
                        body: Box::new(body),
                    });
                }
                // Bare validator/guard call statement (`foo(...)`):
                // - `Result<Unit, E>` -> early-return error propagation
                // - `Unit` -> keep the call to check its preconditions
                let (call_expr, call_ty) = self.lower_expr(module, &e.value, env, None)?;
                match call_ty {
                    Type::Result(ref ok_ty, ref err)
                        if **ok_ty == Type::Unit
                            || self.python_mode
                                && matches!(ret_ty, Type::Result(out, caller_err)
                                    if **out == Type::Unit && err == caller_err) =>
                    {
                        if rest.is_empty() && &call_ty == ret_ty {
                            return Ok(call_expr);
                        }
                        if !matches!(ret_ty, Type::Result(_, _)) {
                            return Err(self.err_node(
                                module,
                                stmt.range(),
                                format!(
                                    "validator call returns `{}`, but enclosing function returns `{}`",
                                    call_ty.dafny_name(),
                                    ret_ty.dafny_name()
                                ),
                            ));
                        }
                        let r_var = self.fresh_local_name(env, "guard_r");
                        let mut next_env = env.clone();
                        next_env.insert(r_var.clone(), r_var.clone(), call_ty.clone());
                        let else_br = if rest.is_empty() {
                            Expr::Ok(Box::new(Expr::UnitLit))
                        } else {
                            self.lower_stmts(
                                module,
                                rest,
                                &next_env,
                                ret_ty,
                                inline_asserts,
                                stmt_line,
                            )?
                        };
                        Ok(Expr::Let {
                            var: r_var.clone(),
                            val: Box::new(call_expr),
                            body: Box::new(Expr::If {
                                cond: Box::new(Expr::FieldAccess {
                                    target: Box::new(Expr::Var(r_var.clone())),
                                    field: "Err?".into(),
                                }),
                                then_br: Box::new(Expr::Err(Box::new(Expr::FieldAccess {
                                    target: Box::new(Expr::Var(r_var)),
                                    field: "error".into(),
                                }))),
                                else_br: Box::new(else_br),
                            }),
                        })
                    }
                    Type::Unit => {
                        if rest.is_empty() && *ret_ty == Type::Unit {
                            return Ok(call_expr);
                        }
                        let body = self.lower_stmts(module, rest, env, ret_ty, inline_asserts, stmt_line)?;
                        Ok(Expr::Let {
                            var: self.fresh_local_name(env, "unit_r"),
                            val: Box::new(call_expr),
                            body: Box::new(body),
                        })
                    }
                    other => Err(self.err_node(
                        module,
                        stmt.range(),
                        format!(
                            "unsupported bare call expression statement returning `{}` in pure function lowering",
                            other.dafny_name()
                        ),
                    )),
                }
            }
            _ => Err(self.err_node(
                module,
                stmt.range(),
                "unsupported Python statement in pure function lowering",
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_if_stmt(
        &mut self,
        module: &str,
        if_stmt: &py::StmtIf,
        rest: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        stmt_line: usize,
    ) -> Result<Expr, VerifyError> {
        let cond_expr = self.lower_as_bool(module, &if_stmt.test, env)?;
        let pos_some = extract_positive_some(&if_stmt.test);
        let neg_some = extract_negative_some(&if_stmt.test);

        let mut then_env = env.with_narrowed(&pos_some);
        self.apply_isinstance_narrowing(module, &if_stmt.test, env, &mut then_env)?;
        let mut else_env = env.with_narrowed(&neg_some);
        self.apply_negative_isinstance_narrowing(module, &if_stmt.test, env, &mut else_env)?;

        let if_end_line = self
            .loader
            .get(module)
            .line_index
            .line_of(if_stmt.range().end().to_usize());

        // Linear-size lowering for straight-line `if cond: acc.append(val)` in pure functions
        // (avoids exponential branch duplication of `rest` across sequential appends).
        if if_stmt.elif_else_clauses.is_empty()
            && if_stmt.body.len() == 1
            && let py::Stmt::Expr(py::StmtExpr { value, .. }) = &if_stmt.body[0]
            && let py::Expr::Call(call) = value.as_ref()
            && let py::Expr::Attribute(attr) = call.func.as_ref()
            && matches!(attr.attr.as_str(), "append" | "extend")
            && call.arguments.args.len() == 1
            && call.arguments.keywords.is_empty()
            && let py::Expr::Name(list_name) = attr.value.as_ref()
            && let Some((dafny_list, Type::Seq(elem_ty))) =
                env.vars.get(list_name.id.as_str()).cloned()
        {
            let items = self.list_items(module, call, &then_env, &elem_ty, stmt_line)?;
            let new_var = self.fresh_local_name(env, &dafny_list);
            let mut next_env = env.clone();
            next_env.insert(
                list_name.id.as_str().to_string(),
                new_var.clone(),
                Type::Seq(elem_ty),
            );
            let after_asserts = filter_after_asserts(inline_asserts, if_end_line);
            let body =
                self.lower_stmts(module, rest, &next_env, ret_ty, &after_asserts, if_end_line)?;
            return Ok(Expr::Let {
                var: new_var,
                val: Box::new(Expr::If {
                    cond: Box::new(cond_expr),
                    then_br: Box::new(Expr::BinOp {
                        op: BinOp::Add,
                        left: Box::new(Expr::Var(dafny_list.clone())),
                        right: Box::new(items),
                    }),
                    else_br: Box::new(Expr::Var(dafny_list)),
                }),
                body: Box::new(body),
            });
        }

        let then_end_line = if_stmt
            .elif_else_clauses
            .first()
            .map(|c| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(c.range().start().to_usize())
                    .saturating_sub(1)
            })
            .unwrap_or(if_end_line);

        let then_stmts: Vec<&py::Stmt> = if_stmt.body.iter().collect();
        let then_returns = branch_definitely_returns(&then_stmts);
        let then_asserts = filter_branch_asserts(
            inline_asserts,
            stmt_line,
            then_end_line,
            if_end_line,
            !then_returns,
        );

        let known = self
            .python_mode
            .then(|| specialize::known_bool(&cond_expr))
            .flatten();
        if known == Some(false) {
            return self.lower_elif_else(
                module,
                &if_stmt.elif_else_clauses,
                rest,
                &else_env,
                ret_ty,
                inline_asserts,
                if_end_line,
            );
        }
        let then_br = if then_returns {
            self.lower_stmts(
                module,
                &then_stmts,
                &then_env,
                ret_ty,
                &then_asserts,
                stmt_line,
            )?
        } else {
            let mut combined = then_stmts;
            combined.extend_from_slice(rest);
            self.lower_stmts(
                module,
                &combined,
                &then_env,
                ret_ty,
                &then_asserts,
                stmt_line,
            )?
        };

        if known == Some(true) {
            return Ok(then_br);
        }
        let else_br = self.lower_elif_else(
            module,
            &if_stmt.elif_else_clauses,
            rest,
            &else_env,
            ret_ty,
            inline_asserts,
            if_end_line,
        )?;

        Ok(Expr::If {
            cond: Box::new(cond_expr),
            then_br: Box::new(then_br),
            else_br: Box::new(else_br),
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_elif_else(
        &mut self,
        module: &str,
        clauses: &[py::ElifElseClause],
        rest: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        if_end_line: usize,
    ) -> Result<Expr, VerifyError> {
        let Some((first, tail)) = clauses.split_first() else {
            let after_asserts = filter_after_asserts(inline_asserts, if_end_line);
            return self.lower_stmts(module, rest, env, ret_ty, &after_asserts, if_end_line);
        };
        let clause_line = self
            .loader
            .get(module)
            .line_index
            .line_of(first.range().start().to_usize());
        let clause_end_line = tail
            .first()
            .map(|c| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(c.range().start().to_usize())
                    .saturating_sub(1)
            })
            .unwrap_or(if_end_line);
        let body_stmts: Vec<&py::Stmt> = first.body.iter().collect();
        let clause_returns = branch_definitely_returns(&body_stmts);
        let clause_asserts = filter_branch_asserts(
            inline_asserts,
            clause_line,
            clause_end_line,
            if_end_line,
            !clause_returns,
        );

        if let Some(test) = &first.test {
            let cond_expr = self.lower_as_bool(module, test, env)?;
            let pos_some = extract_positive_some(test);
            let neg_some = extract_negative_some(test);
            let mut then_env = env.with_narrowed(&pos_some);
            self.apply_isinstance_narrowing(module, test, env, &mut then_env)?;
            let mut next_env = env.with_narrowed(&neg_some);
            self.apply_negative_isinstance_narrowing(module, test, env, &mut next_env)?;

            let known = self
                .python_mode
                .then(|| specialize::known_bool(&cond_expr))
                .flatten();
            if known == Some(false) {
                return self.lower_elif_else(
                    module,
                    tail,
                    rest,
                    &next_env,
                    ret_ty,
                    inline_asserts,
                    if_end_line,
                );
            }
            let then_br = if clause_returns {
                self.lower_stmts(
                    module,
                    &body_stmts,
                    &then_env,
                    ret_ty,
                    &clause_asserts,
                    clause_line,
                )?
            } else {
                let mut combined = body_stmts;
                combined.extend_from_slice(rest);
                self.lower_stmts(
                    module,
                    &combined,
                    &then_env,
                    ret_ty,
                    &clause_asserts,
                    clause_line,
                )?
            };
            if known == Some(true) {
                return Ok(then_br);
            }
            let else_br = self.lower_elif_else(
                module,
                tail,
                rest,
                &next_env,
                ret_ty,
                inline_asserts,
                if_end_line,
            )?;
            Ok(Expr::If {
                cond: Box::new(cond_expr),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
            })
        } else if clause_returns {
            self.lower_stmts(
                module,
                &body_stmts,
                env,
                ret_ty,
                &clause_asserts,
                clause_line,
            )
        } else {
            let mut combined = body_stmts;
            combined.extend_from_slice(rest);
            self.lower_stmts(module, &combined, env, ret_ty, &clause_asserts, clause_line)
        }
    }

    // -------------------------------------------------------------------------
    // Match/case lowering (pure `Expr` and imperative `Stmt`)
    // -------------------------------------------------------------------------

    fn must_prove_match(&self, rest: &[&py::Stmt], ret_ty: &Type) -> bool {
        let result = match ret_ty {
            Type::Result(ok, _) => ok.as_ref(),
            other => other,
        };
        self.verified_profile
            || self.python_mode
                && rest.is_empty()
                && !matches!(result, Type::Unit | Type::Option(_))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_match_expr(
        &mut self,
        module: &str,
        match_stmt: &py::StmtMatch,
        rest: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        _stmt_line: usize,
    ) -> Result<Expr, VerifyError> {
        let (subj_expr, subj_ty) =
            self.lower_bound_value(module, &match_stmt.subject, env, None, None)?;
        let subj_path = expr_path(&match_stmt.subject);
        let match_end_line = self
            .loader
            .get(module)
            .line_index
            .line_of(match_stmt.range().end().to_usize());
        // A terminal match returning a value must not fall through. Emit the
        // individual conditions, including any guards, and let Dafny prove it.
        let prove_exhaustive = self.must_prove_match(rest, ret_ty);

        // Clean Dafny `match` when matching an Enum with unguarded enum member patterns.
        if !prove_exhaustive
            && let Type::Enum(ref enum_name) = subj_ty
            && self.can_lower_as_enum_match(module, enum_name, &match_stmt.cases)?
        {
            let mut arms = Vec::new();
            for (cidx, case) in match_stmt.cases.iter().enumerate() {
                let case_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(case.range().start().to_usize());
                let case_end_line = match_stmt
                    .cases
                    .get(cidx + 1)
                    .map(|c| {
                        self.loader
                            .get(module)
                            .line_index
                            .line_of(c.range().start().to_usize())
                            .saturating_sub(1)
                    })
                    .unwrap_or(match_end_line);
                let body_stmts: Vec<&py::Stmt> = case.body.iter().collect();
                // Dafny checks exhaustiveness of native matches and rejects
                // redundant wildcards. Retain the obligation for partial matches.
                if is_wildcard_pattern(&case.pattern)
                    && body_stmts.len() == 1
                    && self.is_assert_never_stmt(module, body_stmts[0], env)
                    && arms.len() == self.enums[self.enum_indices[enum_name]].members.len()
                {
                    continue;
                }
                let pats = self.lower_enum_match_patterns(enum_name, &case.pattern)?;
                let case_returns = branch_definitely_returns(&body_stmts);
                let case_asserts = filter_branch_asserts(
                    inline_asserts,
                    case_line,
                    case_end_line,
                    match_end_line,
                    !case_returns,
                );
                let body = if case_returns {
                    self.lower_stmts(module, &body_stmts, env, ret_ty, &case_asserts, case_line)?
                } else {
                    let mut combined = body_stmts;
                    combined.extend_from_slice(rest);
                    self.lower_stmts(module, &combined, env, ret_ty, &case_asserts, case_line)?
                };
                for pat in pats {
                    arms.push((pat, body.clone()));
                }
            }
            return Ok(Expr::Match {
                scrutinee: Box::new(subj_expr),
                arms,
            });
        }

        // Clean native Dafny `match` on `Option<Enum>` (`case None => ... case Some(A) => ...`).
        if !prove_exhaustive
            && let Type::Option(ref inner) = subj_ty
            && let Type::Enum(ref enum_name) = **inner
            && self.can_lower_as_option_enum_match(module, enum_name, &match_stmt.cases)?
        {
            let mut arms = Vec::new();
            for (cidx, case) in match_stmt.cases.iter().enumerate() {
                let case_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(case.range().start().to_usize());
                let case_end_line = match_stmt
                    .cases
                    .get(cidx + 1)
                    .map(|c| {
                        self.loader
                            .get(module)
                            .line_index
                            .line_of(c.range().start().to_usize())
                            .saturating_sub(1)
                    })
                    .unwrap_or(match_end_line);
                let body_stmts: Vec<&py::Stmt> = case.body.iter().collect();
                // Dafny checks exhaustiveness of native matches and rejects
                // redundant wildcards. Retain the obligation for partial matches.
                if is_wildcard_pattern(&case.pattern)
                    && body_stmts.len() == 1
                    && self.is_assert_never_stmt(module, body_stmts[0], env)
                    && arms.len() == self.enums[self.enum_indices[enum_name]].members.len() + 1
                {
                    continue;
                }
                let pats = self.lower_option_enum_match_patterns(enum_name, &case.pattern)?;
                let all_some = !pats.is_empty()
                    && pats
                        .iter()
                        .all(|p| matches!(p, MatchPattern::CtorBind(c, _) if c == "Some"));
                let arm_env = if all_some && let Some(ref p) = subj_path {
                    let mut s = HashSet::new();
                    s.insert(p.clone());
                    env.with_narrowed(&s)
                } else {
                    env.clone()
                };
                let case_returns = branch_definitely_returns(&body_stmts);
                let case_asserts = filter_branch_asserts(
                    inline_asserts,
                    case_line,
                    case_end_line,
                    match_end_line,
                    !case_returns,
                );
                let body = if case_returns {
                    self.lower_stmts(
                        module,
                        &body_stmts,
                        &arm_env,
                        ret_ty,
                        &case_asserts,
                        case_line,
                    )?
                } else {
                    let mut combined = body_stmts;
                    combined.extend_from_slice(rest);
                    self.lower_stmts(
                        module,
                        &combined,
                        &arm_env,
                        ret_ty,
                        &case_asserts,
                        case_line,
                    )?
                };
                for pat in pats {
                    arms.push((pat, body.clone()));
                }
            }
            return Ok(Expr::Match {
                scrutinee: Box::new(subj_expr),
                arms,
            });
        }

        // General pattern matching (class patterns, guards, literals, None, wildcards).
        let (scrut_expr, bind_scrut) = if is_cheap_scrutinee(&subj_expr) {
            (subj_expr, None)
        } else {
            let tmp = self.fresh_local_name(env, "scrut");
            (Expr::Var(tmp.clone()), Some((tmp, subj_expr)))
        };

        let exhaustive_union = if !prove_exhaustive
            && let Type::Union(ref u_name) = subj_ty
            && let Some(&uidx) = self.union_indices.get(u_name)
        {
            let mut covered: HashSet<String> = HashSet::new();
            for c in &match_stmt.cases {
                if c.guard.is_none() {
                    collect_unconstrained_class_patterns(&c.pattern, &mut covered);
                }
            }
            self.unions[uidx]
                .member_types
                .iter()
                .all(|m| matches!(m, Type::Dataclass(dc) if covered.contains(dc)))
        } else {
            false
        };

        let body = self.lower_match_cases_expr(
            module,
            &scrut_expr,
            &subj_ty,
            subj_path.as_deref(),
            &match_stmt.cases,
            rest,
            env,
            ret_ty,
            inline_asserts,
            match_end_line,
            exhaustive_union,
        )?;

        if let Some((tmp, init)) = bind_scrut {
            Ok(Expr::Let {
                var: tmp,
                val: Box::new(init),
                body: Box::new(body),
            })
        } else {
            Ok(body)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_match_cases_expr(
        &mut self,
        module: &str,
        scrut_expr: &Expr,
        subj_ty: &Type,
        subj_path: Option<&str>,
        cases: &[py::MatchCase],
        rest: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        match_end_line: usize,
        exhaustive_union: bool,
    ) -> Result<Expr, VerifyError> {
        let Some((first, tail)) = cases.split_first() else {
            if self.must_prove_match(rest, ret_ty) {
                return Ok(self.impossible_branch(module, match_end_line));
            }
            let after_asserts = filter_after_asserts(inline_asserts, match_end_line);
            return self.lower_stmts(module, rest, env, ret_ty, &after_asserts, match_end_line);
        };
        let case_line = self
            .loader
            .get(module)
            .line_index
            .line_of(first.range().start().to_usize());
        let case_end_line = tail
            .first()
            .map(|c| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(c.range().start().to_usize())
                    .saturating_sub(1)
            })
            .unwrap_or(match_end_line);

        // Wildcard / capture-only arm
        if is_wildcard_pattern(&first.pattern) && first.guard.is_none() {
            let mut branch_env = env.clone();
            let mut wrap_let = None;
            if let py::Pattern::MatchAs(ma) = &first.pattern
                && let Some(name) = &ma.name
            {
                let dafny_n = sanitize_ident(name.as_str());
                branch_env.insert(name.as_str().to_string(), dafny_n.clone(), subj_ty.clone());
                wrap_let = Some(dafny_n);
            }
            let body_stmts: Vec<&py::Stmt> = first.body.iter().collect();
            let case_returns = branch_definitely_returns(&body_stmts);
            let case_asserts = filter_branch_asserts(
                inline_asserts,
                case_line,
                case_end_line,
                match_end_line,
                !case_returns,
            );
            let body = if case_returns {
                self.lower_stmts(
                    module,
                    &body_stmts,
                    &branch_env,
                    ret_ty,
                    &case_asserts,
                    case_line,
                )?
            } else {
                let mut combined = body_stmts;
                combined.extend_from_slice(rest);
                self.lower_stmts(
                    module,
                    &combined,
                    &branch_env,
                    ret_ty,
                    &case_asserts,
                    case_line,
                )?
            };
            return Ok(if let Some(var) = wrap_let {
                Expr::Let {
                    var,
                    val: Box::new(scrut_expr.clone()),
                    body: Box::new(body),
                }
            } else {
                body
            });
        }

        // Collapse consecutive guarded arms for the same class pattern when terminated
        // by an unguarded arm for that same class (e.g. `evaluate_mutation_authorization`).
        if let Some(cls_name) = simple_empty_class_pattern_name(&first.pattern)
            && first.guard.is_some()
        {
            let mut group_end = 1;
            let mut has_unguarded_same = false;
            while group_end < cases.len() {
                if simple_empty_class_pattern_name(&cases[group_end].pattern).as_deref()
                    == Some(cls_name.as_str())
                {
                    let is_unguarded = cases[group_end].guard.is_none();
                    group_end += 1;
                    if is_unguarded {
                        has_unguarded_same = true;
                        break;
                    }
                } else {
                    break;
                }
            }
            if has_unguarded_same
                && group_end >= 2
                && let py::Pattern::MatchClass(mc) = &first.pattern
            {
                let (variant_test, narrowed_env, _) = self.build_class_pattern_match(
                    module, &mc.cls, scrut_expr, subj_ty, subj_path, env, case_line,
                )?;
                let group = &cases[..group_end];
                let after_group = &cases[group_end..];
                let group_end_line = after_group
                    .first()
                    .map(|c| {
                        self.loader
                            .get(module)
                            .line_index
                            .line_of(c.range().start().to_usize())
                            .saturating_sub(1)
                    })
                    .unwrap_or(match_end_line);
                let inner_expr = self.lower_guarded_group_expr(
                    module,
                    group,
                    rest,
                    &narrowed_env,
                    ret_ty,
                    inline_asserts,
                    group_end_line,
                    match_end_line,
                )?;
                if after_group.is_empty() && rest.is_empty() && exhaustive_union {
                    return Ok(inner_expr);
                }
                let else_expr = self.lower_match_cases_expr(
                    module,
                    scrut_expr,
                    subj_ty,
                    subj_path,
                    after_group,
                    rest,
                    env,
                    ret_ty,
                    inline_asserts,
                    match_end_line,
                    exhaustive_union,
                )?;
                return Ok(Expr::If {
                    cond: Box::new(variant_test),
                    then_br: Box::new(inner_expr),
                    else_br: Box::new(else_expr),
                });
            }
        }

        // A trailing assert_never is a proof obligation, not evidence that
        // this arm is exhaustive.
        let tail_is_unreachable = tail.is_empty() && rest.is_empty() && exhaustive_union;

        let (pat_cond, branch_env, pat_bindings) = self.lower_match_pattern(
            module,
            &first.pattern,
            scrut_expr,
            subj_ty,
            subj_path,
            env,
            case_line,
        )?;

        let full_cond = if let Some(guard) = &first.guard {
            let mut guard_expr = self.lower_as_bool(module, guard, &branch_env)?;
            for (var, val) in pat_bindings.iter().rev() {
                guard_expr = subst_expr(&guard_expr, var, val);
            }
            match pat_cond {
                Some(pc) => Some(Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(pc),
                    right: Box::new(guard_expr),
                }),
                None => Some(guard_expr),
            }
        } else {
            pat_cond
        };

        let body_stmts: Vec<&py::Stmt> = first.body.iter().collect();
        let case_returns = branch_definitely_returns(&body_stmts);
        let case_asserts = filter_branch_asserts(
            inline_asserts,
            case_line,
            case_end_line,
            match_end_line,
            !case_returns,
        );
        let mut arm_body = if case_returns {
            self.lower_stmts(
                module,
                &body_stmts,
                &branch_env,
                ret_ty,
                &case_asserts,
                case_line,
            )?
        } else {
            let mut combined = body_stmts;
            combined.extend_from_slice(rest);
            self.lower_stmts(
                module,
                &combined,
                &branch_env,
                ret_ty,
                &case_asserts,
                case_line,
            )?
        };
        for (var, val) in pat_bindings.into_iter().rev() {
            arm_body = Expr::Let {
                var,
                val: Box::new(val),
                body: Box::new(arm_body),
            };
        }

        if tail_is_unreachable && first.guard.is_none() {
            return Ok(arm_body);
        }

        match full_cond {
            None => Ok(arm_body),
            Some(cond) => {
                let else_br = self.lower_match_cases_expr(
                    module,
                    scrut_expr,
                    subj_ty,
                    subj_path,
                    tail,
                    rest,
                    env,
                    ret_ty,
                    inline_asserts,
                    match_end_line,
                    exhaustive_union,
                )?;
                Ok(Expr::If {
                    cond: Box::new(cond),
                    then_br: Box::new(arm_body),
                    else_br: Box::new(else_br),
                })
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_guarded_group_expr(
        &mut self,
        module: &str,
        group: &[py::MatchCase],
        rest: &[&py::Stmt],
        narrowed_env: &LocalEnv,
        ret_ty: &Type,
        inline_asserts: &[(usize, String)],
        group_end_line: usize,
        match_end_line: usize,
    ) -> Result<Expr, VerifyError> {
        let (first, tail) = group.split_first().unwrap();
        let case_line = self
            .loader
            .get(module)
            .line_index
            .line_of(first.range().start().to_usize());
        let case_end_line = tail
            .first()
            .map(|c| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(c.range().start().to_usize())
                    .saturating_sub(1)
            })
            .unwrap_or(group_end_line);
        let body_stmts: Vec<&py::Stmt> = first.body.iter().collect();
        let case_returns = branch_definitely_returns(&body_stmts);
        let case_asserts = filter_branch_asserts(
            inline_asserts,
            case_line,
            case_end_line,
            match_end_line,
            !case_returns,
        );
        let then_br = if case_returns {
            self.lower_stmts(
                module,
                &body_stmts,
                narrowed_env,
                ret_ty,
                &case_asserts,
                case_line,
            )?
        } else {
            let mut combined = body_stmts;
            combined.extend_from_slice(rest);
            self.lower_stmts(
                module,
                &combined,
                narrowed_env,
                ret_ty,
                &case_asserts,
                case_line,
            )?
        };

        if let Some(guard) = &first.guard {
            let cond = self.lower_as_bool(module, guard, narrowed_env)?;
            let else_br = self.lower_guarded_group_expr(
                module,
                tail,
                rest,
                narrowed_env,
                ret_ty,
                inline_asserts,
                group_end_line,
                match_end_line,
            )?;
            Ok(Expr::If {
                cond: Box::new(cond),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
            })
        } else {
            Ok(then_br)
        }
    }

    pub(super) fn is_enum_match_pattern_ok(
        &mut self,
        module: &str,
        enum_name: &str,
        pattern: &py::Pattern,
    ) -> Result<bool, VerifyError> {
        if is_wildcard_pattern(pattern) {
            if let py::Pattern::MatchAs(ma) = pattern
                && ma.name.is_some()
            {
                return Ok(false);
            }
            return Ok(true);
        }
        match pattern {
            py::Pattern::MatchValue(mv) => {
                if let py::Expr::Attribute(attr) = mv.value.as_ref()
                    && let py::Expr::Name(base) = attr.value.as_ref()
                    && let Some(ResolvedSymbol::Class {
                        module: def_mod,
                        stmt_idx,
                    }) = self.loader.resolve_symbol(module, base.id.as_str())?
                {
                    let ty = self.register_class_type(&def_mod, stmt_idx)?;
                    if ty == Type::Enum(enum_name.to_string()) {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            py::Pattern::MatchOr(mo) => {
                for sub in &mo.patterns {
                    if !self.is_enum_match_pattern_ok(module, enum_name, sub)? {
                        return Ok(false);
                    }
                }
                Ok(!mo.patterns.is_empty())
            }
            _ => Ok(false),
        }
    }

    pub(super) fn can_lower_as_enum_match(
        &mut self,
        module: &str,
        enum_name: &str,
        cases: &[py::MatchCase],
    ) -> Result<bool, VerifyError> {
        for case in cases {
            if case.guard.is_some() {
                return Ok(false);
            }
            if !self.is_enum_match_pattern_ok(module, enum_name, &case.pattern)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn lower_enum_match_patterns(
        &self,
        enum_name: &str,
        pattern: &py::Pattern,
    ) -> Result<Vec<MatchPattern>, VerifyError> {
        if is_wildcard_pattern(pattern) {
            return Ok(vec![MatchPattern::Wildcard]);
        }
        match pattern {
            py::Pattern::MatchValue(mv) => {
                if let py::Expr::Attribute(attr) = mv.value.as_ref() {
                    let member = sanitize_ident(attr.attr.as_str());
                    let eidx = self.enum_indices[enum_name];
                    if !self.enums[eidx].members.iter().any(|(m, _)| m == &member) {
                        return Err(VerifyError::new(format!(
                            "enum `{enum_name}` has no member `{}`",
                            attr.attr.as_str()
                        )));
                    }
                    return Ok(vec![MatchPattern::Ctor(member)]);
                }
                Err(VerifyError::new("unsupported enum match pattern"))
            }
            py::Pattern::MatchOr(mo) => {
                let mut out = Vec::new();
                for sub in &mo.patterns {
                    out.extend(self.lower_enum_match_patterns(enum_name, sub)?);
                }
                Ok(out)
            }
            _ => Err(VerifyError::new("unsupported enum match pattern")),
        }
    }

    pub(super) fn is_option_enum_match_pattern_ok(
        &mut self,
        module: &str,
        enum_name: &str,
        pattern: &py::Pattern,
    ) -> Result<bool, VerifyError> {
        if is_wildcard_pattern(pattern) {
            if let py::Pattern::MatchAs(ma) = pattern
                && ma.name.is_some()
            {
                return Ok(false);
            }
            return Ok(true);
        }
        match pattern {
            py::Pattern::MatchSingleton(ms) if ms.value == py::Singleton::None => Ok(true),
            py::Pattern::MatchValue(_) => self.is_enum_match_pattern_ok(module, enum_name, pattern),
            py::Pattern::MatchOr(mo) => {
                for sub in &mo.patterns {
                    if !self.is_option_enum_match_pattern_ok(module, enum_name, sub)? {
                        return Ok(false);
                    }
                }
                Ok(!mo.patterns.is_empty())
            }
            _ => Ok(false),
        }
    }

    pub(super) fn can_lower_as_option_enum_match(
        &mut self,
        module: &str,
        enum_name: &str,
        cases: &[py::MatchCase],
    ) -> Result<bool, VerifyError> {
        for case in cases {
            if case.guard.is_some() {
                return Ok(false);
            }
            if !self.is_option_enum_match_pattern_ok(module, enum_name, &case.pattern)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn lower_option_enum_match_patterns(
        &self,
        enum_name: &str,
        pattern: &py::Pattern,
    ) -> Result<Vec<MatchPattern>, VerifyError> {
        if is_wildcard_pattern(pattern) {
            return Ok(vec![MatchPattern::Wildcard]);
        }
        match pattern {
            py::Pattern::MatchSingleton(ms) if ms.value == py::Singleton::None => {
                Ok(vec![MatchPattern::Ctor("None".into())])
            }
            py::Pattern::MatchValue(mv) => {
                if let py::Expr::Attribute(attr) = mv.value.as_ref() {
                    let member = sanitize_ident(attr.attr.as_str());
                    let eidx = self.enum_indices[enum_name];
                    if !self.enums[eidx].members.iter().any(|(m, _)| m == &member) {
                        return Err(VerifyError::new(format!(
                            "enum `{enum_name}` has no member `{}`",
                            attr.attr.as_str()
                        )));
                    }
                    return Ok(vec![MatchPattern::CtorBind("Some".into(), member)]);
                }
                Err(VerifyError::new("unsupported Option<Enum> match pattern"))
            }
            py::Pattern::MatchOr(mo) => {
                let mut out = Vec::new();
                for sub in &mo.patterns {
                    out.extend(self.lower_option_enum_match_patterns(enum_name, sub)?);
                }
                Ok(out)
            }
            _ => Err(VerifyError::new("unsupported Option<Enum> match pattern")),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_class_pattern_match(
        &mut self,
        module: &str,
        cls: &py::Expr,
        scrut_expr: &Expr,
        subj_ty: &Type,
        subj_path: Option<&str>,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, LocalEnv, String), VerifyError> {
        let resolved = if let py::Expr::Name(name) = cls {
            if let Some(ResolvedSymbol::Class {
                module: def_mod,
                stmt_idx,
            }) = self.loader.resolve_symbol(module, name.id.as_str())?
            {
                Some(self.register_class_type(&def_mod, stmt_idx)?)
            } else {
                None
            }
        } else {
            self.imported_class(module, cls, env)?
        };
        let Some(cls_ty) = resolved else {
            return Err(self.err_node(module, cls.range(), "unresolved class pattern"));
        };
        let Type::Dataclass(dc_name) = cls_ty.clone() else {
            return Err(VerifyError::new(format!(
                "line {line}: class pattern must be a dataclass"
            )));
        };

        match subj_ty {
            Type::Union(union_name) => {
                let test = Expr::UnionVariantTest {
                    target: Box::new(scrut_expr.clone()),
                    union_name: union_name.clone(),
                    ctor_name: dc_name.clone(),
                };
                let narrowed_env = if let Some(path) = subj_path {
                    env.with_narrowed_variant(
                        path.to_string(),
                        VariantNarrowing {
                            target_expr: scrut_expr.clone(),
                            union_name: union_name.clone(),
                            ctor_name: dc_name.clone(),
                            variant_ty: cls_ty,
                        },
                    )
                } else {
                    env.clone()
                };
                Ok((test, narrowed_env, dc_name))
            }
            Type::Option(inner) => match inner.as_ref() {
                Type::Union(union_name) => {
                    let unwrapped_opt = Expr::OptionValue(Box::new(scrut_expr.clone()));
                    let test = Expr::BinOp {
                        op: BinOp::And,
                        left: Box::new(Expr::OptionIsSome(Box::new(scrut_expr.clone()))),
                        right: Box::new(Expr::UnionVariantTest {
                            target: Box::new(unwrapped_opt.clone()),
                            union_name: union_name.clone(),
                            ctor_name: dc_name.clone(),
                        }),
                    };
                    let narrowed_env = if let Some(path) = subj_path {
                        env.with_narrowed_variant(
                            path.to_string(),
                            VariantNarrowing {
                                target_expr: unwrapped_opt,
                                union_name: union_name.clone(),
                                ctor_name: dc_name.clone(),
                                variant_ty: cls_ty,
                            },
                        )
                    } else {
                        env.clone()
                    };
                    Ok((test, narrowed_env, dc_name))
                }
                Type::Dataclass(inner_dc) if inner_dc == &dc_name => {
                    let test = Expr::OptionIsSome(Box::new(scrut_expr.clone()));
                    let narrowed_env = if let Some(path) = subj_path {
                        let mut s = HashSet::new();
                        s.insert(path.to_string());
                        env.with_narrowed(&s)
                    } else {
                        env.clone()
                    };
                    Ok((test, narrowed_env, dc_name))
                }
                _ => Ok((Expr::BoolLit(false), env.clone(), dc_name)),
            },
            Type::Dataclass(subj_dc) if subj_dc == &dc_name => {
                Ok((Expr::BoolLit(true), env.clone(), dc_name))
            }
            _ => Ok((Expr::BoolLit(false), env.clone(), dc_name)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_match_pattern(
        &mut self,
        module: &str,
        pattern: &py::Pattern,
        scrut_expr: &Expr,
        subj_ty: &Type,
        subj_path: Option<&str>,
        env: &LocalEnv,
        line: usize,
    ) -> Result<LoweredMatchPattern, VerifyError> {
        if self.python_mode && Self::dynamic_object(subj_ty) {
            return Err(self.err_at(module, line, "cannot pattern match an opaque value"));
        }
        match pattern {
            py::Pattern::MatchSequence(sequence) if self.python_mode => {
                let Type::Tuple(fields) = subj_ty else {
                    return Err(self.err_node(
                        module,
                        pattern.range(),
                        "sequence pattern requires a fixed tuple",
                    ));
                };
                if sequence.patterns.len() != fields.len() {
                    return Err(self.err_node(
                        module,
                        pattern.range(),
                        "tuple pattern arity mismatch",
                    ));
                }
                let mut branch = env.clone();
                let mut bindings = Vec::new();
                let mut seen = HashSet::new();
                let mut condition = None;
                // The caller binds the scrutinee once. Keep each projection
                // under its own discriminator before extracting payloads.
                for (index, (pat, ty)) in sequence.patterns.iter().zip(fields).enumerate() {
                    if let py::Pattern::MatchSingleton(singleton) = pat
                        && matches!(singleton.value, py::Singleton::True | py::Singleton::False)
                        && !matches!(ty, Type::Bool)
                    {
                        return Err(self.err_node(
                            module,
                            pat.range(),
                            "boolean singleton needs a boolean tuple slot",
                        ));
                    }
                    let projection = Expr::TupleIndex {
                        target: Box::new(scrut_expr.clone()),
                        index,
                    };
                    let (test, scope, values) = self.lower_match_pattern(
                        module,
                        pat,
                        &projection,
                        ty,
                        None,
                        &branch,
                        line,
                    )?;
                    for (name, _) in &values {
                        if !seen.insert(name.clone())
                            || env.has_dafny_name(name)
                            || matches!(scrut_expr,Expr::Var(id) if id==name)
                        {
                            return Err(self.err_node(
                                module,
                                pat.range(),
                                "ambiguous tuple pattern binding",
                            ));
                        }
                    }
                    branch = scope;
                    bindings.extend(values);
                    if let Some(test) = test {
                        condition = Some(match condition {
                            Some(prev) => Expr::BinOp {
                                op: BinOp::And,
                                left: Box::new(prev),
                                right: Box::new(test),
                            },
                            None => test,
                        });
                    }
                }
                Ok((condition, branch, bindings))
            }
            py::Pattern::MatchAs(ma) => {
                if let Some(inner_pat) = ma.pattern.as_deref() {
                    let (cond, mut branch_env, mut bindings) = self.lower_match_pattern(
                        module, inner_pat, scrut_expr, subj_ty, subj_path, env, line,
                    )?;
                    if let Some(name) = &ma.name {
                        let py_n = name.as_str();
                        let dafny_n = sanitize_ident(py_n);
                        let (val, ty) = if let Some(path) = subj_path
                            && let Some(nv) = branch_env.narrowed_variant.get(path)
                        {
                            (
                                Expr::UnionUnwrap {
                                    target: Box::new(nv.target_expr.clone()),
                                    union_name: nv.union_name.clone(),
                                    ctor_name: nv.ctor_name.clone(),
                                    field_name: String::new(),
                                    is_merged: false,
                                },
                                nv.variant_ty.clone(),
                            )
                        } else {
                            (scrut_expr.clone(), subj_ty.clone())
                        };
                        branch_env.insert(py_n.to_string(), dafny_n.clone(), ty);
                        bindings.push((dafny_n, val));
                    }
                    Ok((cond, branch_env, bindings))
                } else {
                    let mut branch_env = env.clone();
                    let mut bindings = Vec::new();
                    if let Some(name) = &ma.name {
                        let py_n = name.as_str();
                        let dafny_n = sanitize_ident(py_n);
                        branch_env.insert(py_n.to_string(), dafny_n.clone(), subj_ty.clone());
                        bindings.push((dafny_n, scrut_expr.clone()));
                    }
                    Ok((None, branch_env, bindings))
                }
            }
            py::Pattern::MatchSingleton(ms) => match ms.value {
                py::Singleton::None => {
                    let test = match subj_ty {
                        Type::Option(_) => Expr::OptionIsNone(Box::new(scrut_expr.clone())),
                        Type::NoneOnly | Type::Unit => Expr::BoolLit(true),
                        ty if self.python_mode && Self::dynamic_object(ty) => {
                            self.build_isinstance_check(scrut_expr, ty, &Type::NoneOnly, line)?
                        }
                        _ => Expr::BoolLit(false),
                    };
                    Ok((Some(test), env.clone(), Vec::new()))
                }
                py::Singleton::True | py::Singleton::False => {
                    let b = matches!(ms.value, py::Singleton::True);
                    let rhs = self.coerce_expr(Expr::BoolLit(b), &Type::Bool, subj_ty, line)?;
                    Ok((
                        Some(Expr::BinOp {
                            op: BinOp::Eq,
                            left: Box::new(scrut_expr.clone()),
                            right: Box::new(rhs),
                        }),
                        env.clone(),
                        Vec::new(),
                    ))
                }
            },
            py::Pattern::MatchValue(mv) => {
                let (val_expr, val_ty) = self.lower_expr(module, &mv.value, env, Some(subj_ty))?;
                let val_expr = self.coerce_expr(val_expr, &val_ty, subj_ty, line)?;
                // Datatype discriminators expose exhaustiveness directly to
                // the solver, including on nested fields and guarded arms.
                let (ty, value, optional) = match (subj_ty, &val_expr) {
                    (Type::Option(inner), Expr::Some(v)) => (inner.as_ref(), v.as_ref(), true),
                    _ => (subj_ty, &val_expr, false),
                };
                if self.python_mode
                    && let Type::Enum(name) = ty
                    && let Expr::EnumLit { enum_name, member } = value
                    && enum_name == name
                {
                    let target = Box::new(scrut_expr.clone());
                    let test = Expr::UnionVariantTest {
                        target: if optional {
                            Box::new(Expr::OptionValue(target))
                        } else {
                            target
                        },
                        union_name: name.clone(),
                        ctor_name: member.clone(),
                    };
                    let test = if optional {
                        Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(Expr::OptionIsSome(Box::new(scrut_expr.clone()))),
                            right: Box::new(test),
                        }
                    } else {
                        test
                    };
                    return Ok((Some(test), env.clone(), Vec::new()));
                }
                Ok((
                    Some(Expr::BinOp {
                        op: BinOp::Eq,
                        left: Box::new(scrut_expr.clone()),
                        right: Box::new(val_expr),
                    }),
                    env.clone(),
                    Vec::new(),
                ))
            }
            py::Pattern::MatchClass(mc) => {
                let (mut cond, mut branch_env, dc_name) = self.build_class_pattern_match(
                    module, &mc.cls, scrut_expr, subj_ty, subj_path, env, line,
                )?;
                let mut bindings = Vec::new();
                // Compute unwrapped expression for extracting keyword sub-pattern fields
                let unwrapped_expr = match subj_ty {
                    Type::Union(u_name) => Expr::UnionUnwrap {
                        target: Box::new(scrut_expr.clone()),
                        union_name: u_name.clone(),
                        ctor_name: dc_name.clone(),
                        field_name: String::new(),
                        is_merged: false,
                    },
                    Type::Option(inner) => match inner.as_ref() {
                        Type::Union(u_name) => Expr::UnionUnwrap {
                            target: Box::new(Expr::OptionValue(Box::new(scrut_expr.clone()))),
                            union_name: u_name.clone(),
                            ctor_name: dc_name.clone(),
                            field_name: String::new(),
                            is_merged: false,
                        },
                        _ => Expr::OptionValue(Box::new(scrut_expr.clone())),
                    },
                    _ => scrut_expr.clone(),
                };
                let dc_meta = self.dataclass_meta.get(&dc_name).cloned();

                // Keyword patterns like `ExistingCustomerOrganization(organization_id=oid)`
                for kw in &mc.arguments.keywords {
                    let attr_py = kw.attr.as_str();
                    let Some(ref meta) = dc_meta else {
                        return Err(VerifyError::new(format!(
                            "line {line}: unknown dataclass `{dc_name}` in match pattern"
                        )));
                    };
                    let field = meta
                        .fields
                        .iter()
                        .find(|f| f.py_name == attr_py)
                        .ok_or_else(|| {
                            VerifyError::new(format!(
                                "line {line}: dataclass `{dc_name}` has no field `{attr_py}`"
                            ))
                        })?;
                    let field_expr = Expr::FieldAccess {
                        target: Box::new(unwrapped_expr.clone()),
                        field: field.name.clone(),
                    };
                    let (sub_cond, sub_env, sub_bindings) = self.lower_match_pattern(
                        module,
                        &kw.pattern,
                        &field_expr,
                        &field.ty,
                        None,
                        &branch_env,
                        line,
                    )?;
                    branch_env = sub_env;
                    bindings.extend(sub_bindings);
                    if let Some(sc) = sub_cond {
                        cond = Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(cond),
                            right: Box::new(sc),
                        };
                    }
                }

                // Positional patterns
                for (idx, pos_pat) in mc.arguments.patterns.iter().enumerate() {
                    let Some(ref meta) = dc_meta else {
                        return Err(VerifyError::new(format!(
                            "line {line}: unknown dataclass `{dc_name}` in match pattern"
                        )));
                    };
                    let field = meta.fields.get(idx).ok_or_else(|| {
                        VerifyError::new(format!(
                            "line {line}: too many positional patterns for `{dc_name}`"
                        ))
                    })?;
                    let field_expr = Expr::FieldAccess {
                        target: Box::new(unwrapped_expr.clone()),
                        field: field.name.clone(),
                    };
                    let (sub_cond, sub_env, sub_bindings) = self.lower_match_pattern(
                        module,
                        pos_pat,
                        &field_expr,
                        &field.ty,
                        None,
                        &branch_env,
                        line,
                    )?;
                    branch_env = sub_env;
                    bindings.extend(sub_bindings);
                    if let Some(sc) = sub_cond {
                        cond = Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(cond),
                            right: Box::new(sc),
                        };
                    }
                }

                Ok((Some(cond), branch_env, bindings))
            }
            py::Pattern::MatchOr(mo) => {
                if mo.patterns.is_empty() {
                    return Err(self.err_node(module, pattern.range(), "empty OR match pattern"));
                }
                let mut alts: Vec<LoweredMatchPattern> = Vec::with_capacity(mo.patterns.len());
                for sub in &mo.patterns {
                    alts.push(self.lower_match_pattern(
                        module, sub, scrut_expr, subj_ty, subj_path, env, line,
                    )?);
                }
                // Combined match condition: disjunction of all alternative conditions (or None if any is wildcard).
                let combined_cond = if alts.iter().any(|(c, _, _)| c.is_none()) {
                    None
                } else {
                    let mut iter = alts.iter().map(|(c, _, _)| c.clone().unwrap());
                    let mut acc = iter.next().unwrap();
                    for next in iter {
                        acc = Expr::BinOp {
                            op: BinOp::Or,
                            left: Box::new(acc),
                            right: Box::new(next),
                        };
                    }
                    Some(acc)
                };

                // All alternatives must bind the exact same set of variables (Python rule).
                let first_vars: Vec<String> = alts[0].2.iter().map(|(n, _)| n.clone()).collect();
                for (_, _, alt_bindings) in &alts[1..] {
                    let alt_vars: HashSet<&str> =
                        alt_bindings.iter().map(|(n, _)| n.as_str()).collect();
                    if alt_bindings.len() != first_vars.len()
                        || !first_vars.iter().all(|v| alt_vars.contains(v.as_str()))
                    {
                        return Err(self.err_node(
                            module,
                            pattern.range(),
                            "OR match pattern alternatives must bind the same variables",
                        ));
                    }
                }

                // Narrow the subject to the sub-union of matched variants inside an OR-pattern arm
                // (e.g. `case Resolved() | Expired() | Cancelled(): return AlreadyTerminal(decision)`).
                let mut branch_env = env.clone();
                if let Some(path) = subj_path {
                    let union_name_opt = match subj_ty {
                        Type::Union(u) => Some((u.as_str(), false)),
                        Type::Option(inner) => match inner.as_ref() {
                            Type::Union(u) => Some((u.as_str(), true)),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some((u_name, is_opt)) = union_name_opt
                        && let Some(&uidx) = self.union_indices.get(u_name)
                    {
                        let mut matched_variants: HashSet<Type> = HashSet::new();
                        let mut all_narrowed = !alts.is_empty();
                        for (_, alt_env, _) in &alts {
                            if let Some(nv) = alt_env.narrowed_variant.get(path) {
                                matched_variants.insert(nv.variant_ty.clone());
                            } else {
                                all_narrowed = false;
                                break;
                            }
                        }
                        if all_narrowed {
                            if is_opt {
                                branch_env.narrowed_some.insert(path.to_string());
                            }
                            let excl_entry = branch_env
                                .excluded_variants
                                .entry(path.to_string())
                                .or_default();
                            for member in &self.unions[uidx].member_types {
                                if !matched_variants.contains(member) {
                                    excl_entry.insert(member.clone());
                                }
                            }
                        }
                    }
                }

                if first_vars.is_empty() {
                    return Ok((combined_cond, branch_env, Vec::new()));
                }

                // Build branch_env + cascading conditional value for each bound variable.
                let mut combined_bindings = Vec::with_capacity(first_vars.len());
                for dafny_v in &first_vars {
                    // Find py_name + common type from alts[0].1
                    let (py_name, var_ty) = alts[0]
                        .1
                        .vars
                        .iter()
                        .find(|(_, (dn, _))| dn == dafny_v)
                        .map(|(py_n, (_, ty))| (py_n.clone(), ty.clone()))
                        .ok_or_else(|| {
                            self.err_node(
                                module,
                                pattern.range(),
                                "internal: OR pattern bound variable missing from branch env",
                            )
                        })?;
                    let mut target_ty = var_ty;
                    for (_, alt_env, _) in &alts[1..] {
                        if let Some((_, alt_ty)) = alt_env.vars.get(&py_name)
                            && alt_ty != &target_ty
                        {
                            if matches!(alt_ty, Type::Option(inner) if **inner == target_ty) {
                                target_ty = alt_ty.clone();
                            } else if !matches!(&target_ty, Type::Option(inner) if **inner == *alt_ty)
                            {
                                return Err(self.err_node(
                                    module,
                                    pattern.range(),
                                    format!(
                                        "OR match pattern variable `{py_name}` has incompatible types `{}` and `{}`",
                                        target_ty.dafny_name(),
                                        alt_ty.dafny_name()
                                    ),
                                ));
                            }
                        }
                    }

                    // Fold from last alternative back to first:
                    // `if cond_0 then val_0 else if cond_1 then val_1 else ... else val_last`
                    let mut val_expr: Option<Expr> = None;
                    for (cond_opt, alt_env, alt_bindings) in alts.iter().rev() {
                        let (_, raw_val) =
                            alt_bindings.iter().find(|(dn, _)| dn == dafny_v).unwrap();
                        let alt_ty = alt_env
                            .vars
                            .get(&py_name)
                            .map(|(_, t)| t.clone())
                            .unwrap_or_else(|| target_ty.clone());
                        let coerced =
                            self.coerce_expr(raw_val.clone(), &alt_ty, &target_ty, line)?;
                        val_expr = Some(match val_expr {
                            None => coerced,
                            Some(else_br) => match cond_opt {
                                Some(c) => Expr::If {
                                    cond: Box::new(c.clone()),
                                    then_br: Box::new(coerced),
                                    else_br: Box::new(else_br),
                                },
                                None => coerced,
                            },
                        });
                    }
                    branch_env.insert(py_name, dafny_v.clone(), target_ty);
                    combined_bindings.push((dafny_v.clone(), val_expr.unwrap()));
                }
                Ok((combined_cond, branch_env, combined_bindings))
            }
            _ => Err(self.err_node(module, pattern.range(), "unsupported match pattern")),
        }
    }
}
