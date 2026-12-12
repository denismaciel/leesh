//! Python helpers which may raise are represented by Result. An eager
//! binding must either propagate its failure or prove the call succeeded.
use super::*;

mod errors;

impl Lowerer {
    /// Only direct bindings, returns and their bound arguments use this path.
    /// In particular, do not introduce obligations inside arbitrary expressions
    /// that might be folded away before Dafny checks them.
    pub(super) fn lower_bound_value(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
        expected: Option<&Type>,
        propagate: Option<&Type>,
    ) -> Result<(Expr, Type), VerifyError> {
        if !self.python_mode {
            return self.lower_expr(module, expr, env, expected);
        }
        let mut call_env;
        let scoped = if let py::Expr::Call(call) = expr {
            call_env = env.clone();
            call_env.bound_arguments = Some(call.arguments.range());
            &call_env
        } else {
            env
        };
        let (value, ty) = self.lower_expr(module, expr, scoped, expected)?;
        let Type::Result(ok, err) = &ty else {
            return Ok((value, ty));
        };
        if let Some(ret @ Type::Result(_, caller_err)) = propagate
            && err == caller_err
            && (expected.is_none() || ret == &ty)
        {
            // The enclosing assignment binds Ok and returns Err. A direct
            // return can pass through the entire Result unchanged.
            return Ok((value, ty));
        }
        let range = expr.range();
        let line = self
            .loader
            .get(module)
            .line_index
            .line_of(range.start().to_usize());
        let var = format!("checked'{}", range.start().to_usize());
        let checked = Expr::Let {
            var: var.clone(),
            val: Box::new(value),
            body: Box::new(Expr::Assert {
                expr: format!("{var}.Ok?"),
                loc: Some(self.loc_at(module, line)),
                body: Box::new(Expr::FieldAccess {
                    target: Box::new(Expr::Var(var)),
                    field: "value".into(),
                }),
            }),
        };
        Ok((checked, ok.as_ref().clone()))
    }
}
