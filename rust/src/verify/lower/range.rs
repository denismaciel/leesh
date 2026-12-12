//! A range is a sequence of values only at an iteration boundary. In
//! particular, bare range objects must not compare equal to Python lists.
use super::*;

pub(super) fn is_range(expr: &py::Expr) -> bool {
    matches!(expr, py::Expr::Call(call)
        if matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "range"))
}

impl Lowerer {
    pub(in super::super) fn lower_iterable_expr(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
        expected: Option<&Type>,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode
            && let py::Expr::Call(call) = expr
            && let Some(matches) = self.regex_matches(module, call, env, true)?
        {
            return Ok(matches);
        }
        if !self.python_mode || !is_range(expr) {
            return self.lower_expr(module, expr, env, expected);
        }
        let call = expr.as_call_expr().unwrap();
        let line = self
            .loader
            .get(module)
            .line_index
            .line_of(expr.range().start().to_usize());
        self.check_builtin(module, "range", env, line)?;
        let args = &call.arguments.args;
        if !call.arguments.keywords.is_empty() || !(1..=3).contains(&args.len()) {
            return Err(self.err_at(module, line, "range requires 1 to 3 positional integers"));
        }
        let mut values = vec![Expr::IntLit(0), Expr::IntLit(0), Expr::IntLit(1)];
        let offset = usize::from(args.len() == 1);
        for (i, arg) in args.iter().enumerate() {
            let (value, ty) = self.lower_expr(module, arg, env, None)?;
            if ty != Type::Int {
                return Err(self.err_at(module, line, "range requires integer arguments"));
            }
            values[offset + i] = value;
        }
        Ok((
            Expr::Call {
                callee: "PyRange".into(),
                args: values,
            },
            Type::Seq(Box::new(Type::Int)),
        ))
    }
}
