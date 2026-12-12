//! A handled result must retain its error branch until the actual handler.
use super::*;

impl Lowerer {
    pub(in crate::verify::lower) fn check_value_handler(
        &self,
        module: &str,
        stmt: &py::StmtTry,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(), VerifyError> {
        let unsupported = || {
            self.err_at(
                module,
                line,
                "expected a single unbound handler catching ValueError",
            )
        };
        let [py::ExceptHandler::ExceptHandler(h)] = stmt.handlers.as_slice() else {
            return Err(unsupported());
        };
        if stmt.is_star || h.name.is_some() {
            return Err(unsupported());
        }
        let classes = match h.type_.as_deref() {
            None => return Ok(()),
            Some(py::Expr::Tuple(t)) => t.elts.as_slice(),
            Some(other) => std::slice::from_ref(other),
        };
        let mut catches = false;
        for class in classes {
            let Some(name) = class.as_name_expr() else {
                return Err(unsupported());
            };
            let id = name.id.as_str();
            match id {
                "ValueError" | "Exception" | "BaseException" => catches = true,
                "TypeError" | "KeyError" | "IndexError" | "AttributeError" | "OverflowError" => (),
                _ => return Err(unsupported()),
            }
            self.check_builtin(module, id, env, line)?;
            self.check_helper_name(module, id, class.range())?;
        }
        if !catches {
            return Err(unsupported());
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_workspace_result(
        &mut self,
        module: &str,
        stmt: &py::StmtTry,
        rest: &[&py::Stmt],
        env: &LocalEnv,
        ret_ty: &Type,
        inline: &[(usize, String)],
        line: usize,
    ) -> Result<Option<Expr>, VerifyError> {
        let [single] = stmt.body.as_slice() else {
            return Ok(None);
        };
        let (target, expr) = match single {
            py::Stmt::Return(py::StmtReturn {
                value: Some(value), ..
            }) => (None, value.as_ref()),
            py::Stmt::Assign(a) if a.targets.len() == 1 => {
                let Some(t) = a.targets[0].as_name_expr() else {
                    return Ok(None);
                };
                (Some(t.id.as_str()), a.value.as_ref())
            }
            _ => return Ok(None),
        };
        let py::Expr::Call(call) = expr else {
            return Ok(None);
        };
        let Some(name) = call.func.as_name_expr() else {
            return Ok(None);
        };
        let id = name.id.as_str();
        if env.vars.contains_key(id)
            || env.local_fns.contains_key(id)
            || !matches!(
                self.loader.resolve_symbol(module, id)?,
                Some(ResolvedSymbol::Function { .. })
            )
        {
            return Ok(None);
        }
        self.check_helper_name(module, id, call.func.range())?;
        let py::ExceptHandler::ExceptHandler(handler) = &stmt.handlers[0];
        let index = &self.loader.get(module).line_index;
        let begin = index.line_of(handler.range().start().to_usize());
        let end = index.line_of(stmt.range().end().to_usize());
        if inline.iter().any(|(n, _)| *n > line && *n < begin) {
            return Err(self.err_at(
                module,
                line,
                "inline assertion inside a protected call is unsupported",
            ));
        }
        // Never reuse a success-only shortcut here. A failure selects the
        // handler and must be represented by an actual Err value.
        let (value, ty) = self.lower_expr(module, expr, env, None)?;
        let Type::Result(ok, err) = ty else {
            return Ok(None);
        };
        parser::check_callback(self, module, expr, &value)?;
        if !matches!(&*err, Type::Dataclass(n) if n == "ValueError") {
            return Err(self.err_at(
                module,
                line,
                "handler does not match the helper's exception family",
            ));
        }
        let mut fallback = handler.body.iter().collect::<Vec<_>>();
        let continues = !branch_definitely_returns(&fallback);
        if continues {
            fallback.extend_from_slice(rest);
        }
        let assertions = filter_branch_asserts(inline, begin, end, end, continues);
        let on_error = self.lower_stmts(module, &fallback, env, ret_ty, &assertions, begin)?;
        let binder = self.fresh_local_name(env, "parsed");
        let on_success = if let Some(target) = target {
            let mut next = env.clone();
            next.insert(target.to_owned(), binder.clone(), *ok);
            self.track_sequence(module, env, &mut next, target, expr, &value);
            self.lower_stmts(
                module,
                rest,
                &next,
                ret_ty,
                &filter_after_asserts(inline, end),
                end,
            )?
        } else {
            self.check_sequence_return(module, env, expr, &value, line)?;
            self.coerce_expr(Expr::Var(binder.clone()), &ok, ret_ty, line)?
        };
        Ok(Some(Expr::Match {
            scrutinee: Box::new(value),
            arms: vec![
                (MatchPattern::CtorBind("Ok".into(), binder), on_success),
                (
                    MatchPattern::CtorBind("Err".into(), self.fresh_local_name(env, "caught")),
                    on_error,
                ),
            ],
        }))
    }
}
