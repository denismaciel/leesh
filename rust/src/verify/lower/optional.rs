//! Inline a source-checked optional map at a bound call. A total callback
//! would incorrectly require success even on inputs skipped by the helper.
use super::*;

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

fn optional_map(pm: &ParsedModule, f: &py::StmtFunctionDef) -> bool {
    let params = &f.parameters;
    let [value, callback] = params.args.as_slice() else {
        return false;
    };
    let start = pm.line_index.line_of(f.name.range().start().to_usize());
    let end = pm.line_index.line_of(f.range().end().to_usize());
    if f.is_async
        || !f.decorator_list.is_empty()
        || !params.posonlyargs.is_empty()
        || !params.kwonlyargs.is_empty()
        || params.vararg.is_some()
        || params.kwarg.is_some()
        || value.default.is_some()
        || callback.default.is_some()
        || pm.specs.fn_specs.contains_key(&start)
        || pm
            .specs
            .inline_specs
            .iter()
            .any(|s| (start..=end).contains(&s.line))
    {
        return false;
    }
    let mut body = f.body.as_slice();
    if body.first().is_some_and(is_docstring_stmt) {
        body = &body[1..];
    }
    let [py::Stmt::Return(r)] = body else {
        return false;
    };
    let Some(py::Expr::If(branch)) = r.value.as_deref() else {
        return false;
    };
    let py::Expr::Compare(test) = branch.test.as_ref() else {
        return false;
    };
    let (skip, invoke) = match test.ops.as_ref() {
        [py::CmpOp::Is] => (&branch.body, &branch.orelse),
        [py::CmpOp::IsNot] => (&branch.orelse, &branch.body),
        _ => return false,
    };
    let py::Expr::Call(call) = invoke.as_ref() else {
        return false;
    };
    let raw = value.parameter.name.as_str();
    matches!(skip.as_ref(), py::Expr::NoneLiteral(_))
        && matches!(test.operands.as_ref(), [subject, py::Expr::NoneLiteral(_)] if name(subject)==Some(raw))
        && name(&call.func) == Some(callback.parameter.name.as_str())
        && call.arguments.keywords.is_empty()
        && matches!(call.arguments.args.as_ref(), [arg] if name(arg)==Some(raw))
}

impl Lowerer {
    pub(super) fn optional_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let [raw, callback] = call.arguments.args.as_ref() else {
            return Ok(None);
        };
        let Some(id) = name(&call.func) else {
            return Ok(None);
        };
        if !matches!(callback, py::Expr::Lambda(_) | py::Expr::Name(_))
            || env.bound_arguments != Some(call.arguments.range())
            || !call.arguments.keywords.is_empty()
            || env.vars.contains_key(id)
            || env.local_fns.contains_key(id)
        {
            return Ok(None);
        }
        let Some(ResolvedSymbol::Function {
            module: owner,
            stmt_idx,
        }) = self.loader.resolve_symbol(module, id)?
        else {
            return Ok(None);
        };
        let pm = self.loader.get(&owner);
        let py::Stmt::FunctionDef(f) = &pm.stmts[stmt_idx] else {
            return Ok(None);
        };
        if !optional_map(pm, f) {
            return Ok(None);
        }
        self.check_helper_name(module, id, call.func.range())?;
        pm.require_unique(f.name.as_str())?;
        if let py::Expr::Name(n) = callback {
            let target = n.id.as_str();
            if env.vars.contains_key(target)
                || env.local_fns.contains_key(target)
                || !matches!(
                    self.loader.resolve_symbol(module, target)?,
                    Some(ResolvedSymbol::Function { .. })
                )
            {
                return Ok(None);
            }
            self.check_helper_name(module, target, callback.range())?;
        }
        let (source, ty) = self.lower_bound_value(module, raw, env, None, None)?;
        if matches!(ty, Type::NoneOnly)
            && let py::Expr::Lambda(lambda) = callback
        {
            self.lambda_scope(module, lambda, env, &[Type::Opaque("PyObject".into())])?;
            if matches!(source, Expr::NoneLit) {
                return Ok(Some((source, ty)));
            }
        }
        if matches!(
            ty,
            Type::Unit | Type::NoneOnly | Type::Result(..) | Type::Callable { .. }
        ) {
            return Err(self.err_at(module, line, "unsupported optional map input"));
        }
        let var = format!("optional'{}", call.range().start().to_usize());
        let value = Expr::Var(var.clone());
        let test = self.build_isinstance_check(&value, &ty, &Type::NoneOnly, line)?;
        let (input, arg_ty) = match ty {
            Type::Option(inner) => (Expr::OptionValue(Box::new(value)), *inner),
            _ => (value, ty),
        };
        let (arg, body, actual) = if let py::Expr::Lambda(lambda) = callback {
            let (scope, params) = self.lambda_scope(module, lambda, env, &[arg_ty])?;
            let (body, actual) =
                self.lower_bound_value(module, &lambda.body, &scope, None, None)?;
            (params[0].name.clone(), body, actual)
        } else {
            // Call the resolved workspace helper with a fresh bound local.
            let arg = format!("input'{var}");
            let mut scope = env.clone();
            scope.insert(arg.clone(), arg.clone(), arg_ty);
            let mut invoke = call.clone();
            invoke.func = Box::new(callback.clone());
            invoke.arguments.args = vec![py::Expr::Name(py::ExprName {
                node_index: Default::default(),
                range: raw.range(),
                id: arg.clone().into(),
                ctx: py::ExprContext::Load,
            })]
            .into();
            let (body, actual) =
                self.lower_bound_value(module, &py::Expr::Call(invoke), &scope, None, None)?;
            (arg, body, actual)
        };
        let (mapped, result) = match actual {
            Type::Result(..) | Type::Unit | Type::NoneOnly | Type::Callable { .. } => {
                return Err(self.err_at(module, line, "unsupported optional callback result"));
            }
            Type::Option(_) => (body, actual),
            _ => (Expr::Some(Box::new(body)), Type::Option(Box::new(actual))),
        };
        let present = Expr::Let {
            var: arg,
            val: Box::new(input),
            body: Box::new(mapped),
        };
        Ok(Some((
            Expr::Let {
                var,
                val: Box::new(source),
                body: Box::new(Expr::If {
                    cond: Box::new(test),
                    then_br: Box::new(Expr::NoneLit),
                    else_br: Box::new(present),
                }),
            },
            result,
        )))
    }
}
