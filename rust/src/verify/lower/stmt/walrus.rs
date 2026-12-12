//! A leading named expression runs exactly once whenever its if statement
//! runs. Reuse normal assignment lowering so the binding survives both arms.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};
use ruff_text_size::TextRange;

// A Python local shadows globals and builtins throughout the function, even
// before its first assignment. Do not reinterpret a prior read as a global.
struct Scope<'a> {
    name: &'a str,
    binding: TextRange,
    conflict: bool,
}

impl<'a> Visitor<'a> for Scope<'_> {
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if let py::Expr::Name(n) = expr
            && n.id.as_str() == self.name
            && n.ctx == py::ExprContext::Load
            && n.range.start() < self.binding.end()
        {
            self.conflict = true;
        }
        if let py::Expr::Call(c) = expr
            && matches!(c.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == self.name)
        {
            self.conflict = true;
        }
        visitor::walk_expr(self, expr);
    }
}

// Never descend into later operands of an and/or or chained comparison.
fn leading(test: &py::Expr) -> &py::Expr {
    match test {
        py::Expr::Compare(c) => leading(&c.operands[0]),
        py::Expr::BoolOp(b) => leading(&b.values[0]),
        py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => leading(&u.operand),
        _ => test,
    }
}

impl Lowerer {
    pub(in super::super) fn split_walrus(
        &self,
        module: &str,
        stmt: &py::Stmt,
        env: &LocalEnv,
    ) -> Result<Option<(py::Stmt, py::Stmt)>, VerifyError> {
        let py::Stmt::If(branch) = stmt else {
            return Ok(None);
        };
        if !self.python_mode {
            return Ok(None);
        }
        let py::Expr::Named(named) = leading(&branch.test) else {
            return Ok(None);
        };
        let py::Expr::Name(target) = named.target.as_ref() else {
            return Ok(None);
        };
        let name = target.id.as_str();
        let pm = self.loader.get(module);
        let mut scope = Scope {
            name,
            binding: named.range,
            conflict: false,
        };
        if let Some(owner) = pm
            .stmts
            .iter()
            .find(|s| s.range().contains_range(named.range))
        {
            scope.visit_stmt(owner);
        } else {
            return Ok(None);
        }
        if scope.conflict
            || matches!(name, "_" | "self" | "cls")
            || self
                .check_builtin(
                    module,
                    name,
                    env,
                    pm.line_index.line_of(named.range.start().to_usize()),
                )
                .is_err()
        {
            return Err(self.err_node(
                module,
                named.range,
                "assignment expression requires a fresh local name",
            ));
        }
        let assignment = py::Stmt::Assign(py::StmtAssign {
            node_index: Default::default(),
            range: named.range,
            targets: vec![*named.target.clone()],
            value: named.value.clone(),
        });
        let mut rewritten = branch.clone();
        let mut test = rewritten.test.as_mut();
        loop {
            test = match test {
                py::Expr::Compare(c) => &mut c.operands[0],
                py::Expr::BoolOp(b) => &mut b.values[0],
                py::Expr::UnaryOp(u) => &mut u.operand,
                _ => break,
            };
        }
        let mut read = target.clone();
        read.ctx = py::ExprContext::Load;
        *test = py::Expr::Name(read);
        Ok(Some((assignment, py::Stmt::If(rewritten))))
    }
}
