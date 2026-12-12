//! Python helpers which may raise are represented by Result. An eager
//! binding must either propagate its failure or prove the call succeeded.
use super::*;

mod errors;

impl Lowerer {
    // Mark only the bound call, field read or conditional. The latter forwards
    // this marker to its selected arm, never to its test or other subexpressions.
    pub(super) fn lower_bound_expression(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
        expected: Option<&Type>,
    ) -> Result<(Expr, Type), VerifyError> {
        let binding = match expr {
            py::Expr::Call(call) => call.arguments.range(),
            py::Expr::If(branch) => branch.range(),
            py::Expr::DictComp(comp) => comp.range(),
            py::Expr::Attribute(field) => field.range(),
            _ => return self.lower_expr(module, expr, env, expected),
        };
        let mut scoped = env.clone();
        scoped.bound_arguments = Some(binding);
        self.lower_expr(module, expr, &scoped, expected)
    }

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
        let (value, ty) = self.lower_bound_expression(module, expr, env, expected)?;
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
        Ok((
            self.checked_result_value(module, expr, value),
            ok.as_ref().clone(),
        ))
    }

    pub(super) fn checked_result_value(&self, module: &str, expr: &py::Expr, value: Expr) -> Expr {
        let range = expr.range();
        let line = self
            .loader
            .get(module)
            .line_index
            .line_of(range.start().to_usize());
        let var = format!("checked'{}", range.start().to_usize());
        Expr::Let {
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
        }
    }
}
