//! Python local annotations do not create a value. Move a declaration to
//! actual initializers only when every path to a read has a binding.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};
use ruff_text_size::TextRange;

struct Uses<'a> {
    name: &'a str,
    writes: Vec<TextRange>,
    readable: Vec<TextRange>,
    conflict: bool,
}

impl<'a> Visitor<'a> for Uses<'_> {
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if let py::Expr::Name(n) = expr
            && n.id.as_str() == self.name
        {
            self.conflict |= match n.ctx {
                py::ExprContext::Load => !self.readable.iter().any(|r| r.contains_range(n.range)),
                py::ExprContext::Store => !self.writes.contains(&n.range),
                _ => true,
            };
        }
        if let py::Expr::Call(c) = expr
            && matches!(c.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == self.name)
        {
            self.conflict = true;
        }
        visitor::walk_expr(self, expr);
    }

    fn visit_pattern(&mut self, pattern: &'a py::Pattern) {
        let binding = match pattern {
            py::Pattern::MatchAs(p) => &p.name,
            py::Pattern::MatchStar(p) => &p.name,
            py::Pattern::MatchMapping(p) => &p.rest,
            _ => return visitor::walk_pattern(self, pattern),
        };
        self.conflict |= binding.as_deref() == Some(self.name);
        visitor::walk_pattern(self, pattern);
    }

    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        // Other scopes, imports and handler targets can bind names
        // without using the usual Store expression context.
        if matches!(
            stmt,
            py::Stmt::FunctionDef(_)
                | py::Stmt::ClassDef(_)
                | py::Stmt::Global(_)
                | py::Stmt::Nonlocal(_)
                | py::Stmt::Import(_)
                | py::Stmt::ImportFrom(_)
                | py::Stmt::Try(_)
        ) {
            self.conflict = true;
        }
        visitor::walk_stmt(self, stmt);
    }
}

impl Lowerer {
    pub(super) fn initialize_local(
        &self,
        module: &str,
        ann: &py::StmtAnnAssign,
        next: &py::Stmt,
        env: &LocalEnv,
    ) -> Option<py::Stmt> {
        let name = ann.target.as_name_expr()?.id.as_str();
        let pm = self.loader.get(module);
        let line = pm.line_index.line_of(ann.range.start().to_usize());
        if !self.python_mode
            || !ann.simple
            || matches!(name, "_" | "self" | "cls")
            || self.check_builtin(module, name, env, line).is_err()
        {
            return None;
        }
        let owner = pm.stmts.iter().find_map(|s| match s {
            py::Stmt::FunctionDef(f)
                if f.body.windows(2).any(|pair| {
                    pair[0].range() == ann.range && pair[1].range() == next.range()
                }) =>
            {
                Some(f)
            }
            _ => None,
        })?;
        let mut uses = Uses {
            name,
            writes: vec![ann.target.range()],
            readable: vec![TextRange::new(next.range().end(), owner.range.end())],
            conflict: false,
        };
        let mut initialize = |body: &mut [py::Stmt]| -> Option<()> {
            let end = body.last()?.range().end();
            for statement in body {
                if matches!(statement, py::Stmt::Return(_) | py::Stmt::Raise(_))
                    || self.is_assert_never_stmt(module, statement, env)
                {
                    return Some(());
                }
                if let py::Stmt::Assign(a) = statement
                    && let [py::Expr::Name(target)] = a.targets.as_slice()
                    && target.id.as_str() == name
                {
                    uses.writes.push(target.range);
                    uses.readable.push(TextRange::new(a.range.end(), end));
                    *statement = py::Stmt::AnnAssign(py::StmtAnnAssign {
                        node_index: Default::default(),
                        range: a.range,
                        target: Box::new(a.targets[0].clone()),
                        annotation: ann.annotation.clone(),
                        value: Some(a.value.clone()),
                        simple: true,
                    });
                    return Some(());
                }
            }
            None
        };
        let mut rewritten = next.clone();
        match &mut rewritten {
            py::Stmt::If(branch) if branch.elif_else_clauses.last()?.test.is_none() => {
                initialize(&mut branch.body)?;
                for clause in &mut branch.elif_else_clauses {
                    initialize(&mut clause.body)?;
                }
            }
            py::Stmt::Match(m) => {
                let last = m.cases.last_mut()?;
                if last.guard.is_some() {
                    return None;
                }
                // A trailing "_ as x" is a plain capture. Normalize it so
                // the standard match lowering sees the exhaustive arm.
                if let py::Pattern::MatchAs(capture) = &mut last.pattern
                    && matches!(capture.pattern.as_deref(), Some(py::Pattern::MatchAs(inner))
                        if inner.name.is_none() && inner.pattern.is_none())
                {
                    capture.pattern = None;
                }
                if !is_wildcard_pattern(&last.pattern) {
                    return None;
                }
                for case in &mut m.cases {
                    initialize(&mut case.body)?;
                }
            }
            py::Stmt::Assign(_) => initialize(std::slice::from_mut(&mut rewritten))?,
            _ => return None,
        }
        for stmt in &owner.body {
            uses.visit_stmt(stmt);
        }
        (!uses.conflict && uses.writes.len() > 1).then_some(rewritten)
    }
}
