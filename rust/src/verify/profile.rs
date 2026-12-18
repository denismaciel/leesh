//! Verified-profile admission is a translation check, never a solver run.
use super::{audit, compute_module_paths, discover_src_roots, emit_dafny, lower, spec};
use crate::model::{Finding, Source};
use ruff_python_ast::{
    self as py,
    visitor::{self, Visitor},
};
use ruff_text_size::Ranged;
use std::path::Path;

pub(crate) fn check(root: &Path, sources: &[&Source]) -> Vec<Finding> {
    if sources.is_empty() {
        return vec![];
    }
    // Use the verification stack size even when lint runs on small workers.
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(32 * 1024 * 1024)
            .spawn_scoped(scope, || {
                let roots = discover_src_roots(root);
                let mut out = Vec::new();
                for s in sources {
                    let mut report = |line, code: &str, message: String| {
                        out.push(Finding {
                            filename: s.filename.clone(),
                            line,
                            column: 0,
                            code: code.into(),
                            message,
                            target: None,
                            test_only: None,
                            reason: None,
                        })
                    };
                    let Ok(text) = std::fs::read_to_string(&s.path) else {
                        report(1, "LIT603", "unable to read core source".into());
                        continue;
                    };
                    let Ok(parsed) = ruff_python_parser::parse_module(&text) else {
                        report(1, "LIT603", "unable to parse core source".into());
                        continue;
                    };
                    let lines = spec::LineIndex::new(&text);
                    let mut restrictions = Restrictions {
                        lines: &lines,
                        report: &mut report,
                        in_hook: false,
                    };
                    restrictions.visit_body(&parsed.syntax().body);
                    let (module, relative) = compute_module_paths(&s.path, root, &roots);
                    for stmt in &parsed.syntax().body {
                        let line = lines.line_of(stmt.range().start().to_usize());
                        match stmt {
                            py::Stmt::FunctionDef(f) => {
                                let name = f.name.to_string();
                                let result = lower::lower_target(
                                    &s.path,
                                    &module,
                                    &relative,
                                    roots.clone(),
                                    Some(root),
                                    lower::Selection::Verified,
                                    std::slice::from_ref(&name),
                                    true,
                                )
                                .and_then(|model| {
                                    if let Some(name)=model.ir.prelude.opaque_types.first() {
                                        return Err(lower::VerifyError::new(format!("opaque type {name} has no verified representation")));
                                    }
                                    audit::validate(
                                        &model,
                                        &emit_dafny::emit_module_with_map(&model.ir).code,
                                    )
                                });
                                if let Err(e) = result {
                                    report(
                                        line,
                                        "LIT603",
                                        format!("cannot verify {name}: {}", e.message),
                                    );
                                }
                            }
                            py::Stmt::ClassDef(c) => {
                                for member in &c.body {
                                    match member {
                                        py::Stmt::AnnAssign(a) if a.value.as_deref().is_none_or(literal)=>(),
                                        py::Stmt::Assign(a) if literal(&a.value)=>(),
                                        py::Stmt::FunctionDef(f) if f.name.as_str()=="__post_init__" || f.decorator_list.iter().any(|d| d.expression.as_name_expr().is_some_and(|n| n.id.as_str()=="invariant")) => (),
                                        py::Stmt::Pass(_)=>(),
                                        _ if spec::is_docstring_stmt(member)=>(),
                                        _ => report(lines.line_of(member.range().start().to_usize()),"LIT602","move behavior to a top-level function so it is an automatic proof target".into()),
                                    }
                                }
                            }
                            py::Stmt::Import(_)
                            | py::Stmt::ImportFrom(_)
                            | py::Stmt::TypeAlias(_) => (),
                            py::Stmt::Assign(a) if literal(&a.value) => (),
                            py::Stmt::AnnAssign(a) if a.value.as_deref().is_some_and(literal) => (),
                            _ if spec::is_docstring_stmt(stmt) => (),
                            _ => report(
                                line,
                                "LIT602",
                                "move executable module initialization to a boundary".into(),
                            ),
                        }
                    }
                }
                out
            })
            .expect("start verified profile checker")
            .join()
            .expect("verified profile checker")
    })
}

fn literal(expr: &py::Expr) -> bool {
    match expr {
        py::Expr::BooleanLiteral(_)
        | py::Expr::NoneLiteral(_)
        | py::Expr::StringLiteral(_)
        | py::Expr::NumberLiteral(_)
        | py::Expr::BytesLiteral(_) => true,
        py::Expr::Tuple(t) => t.elts.iter().all(literal),
        py::Expr::UnaryOp(u) => {
            matches!(u.op, py::UnaryOp::USub | py::UnaryOp::UAdd)
                && matches!(&*u.operand, py::Expr::NumberLiteral(_))
        }
        _ => false,
    }
}

struct Restrictions<'a> {
    lines: &'a spec::LineIndex,
    report: &'a mut dyn FnMut(usize, &str, String),
    in_hook: bool,
}

impl<'a> Visitor<'a> for Restrictions<'_> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        let line = self.lines.line_of(stmt.range().start().to_usize());
        let previous = self.in_hook;
        match stmt {
            py::Stmt::FunctionDef(f) => {
                self.in_hook = f.name.as_str() == "__post_init__";
                if f.is_async {
                    (self.report)(
                        line,
                        "LIT602",
                        "use synchronous functions in verified core code".into(),
                    );
                }
            }
            py::Stmt::Raise(_) if !self.in_hook => (self.report)(
                line,
                "LIT602",
                "return an explicit error value instead of raising".into(),
            ),
            py::Stmt::Global(_) | py::Stmt::Nonlocal(_) | py::Stmt::Delete(_) => {
                (self.report)(line, "LIT601", "do not change shared state".into())
            }
            py::Stmt::ImportFrom(i) if i.names.iter().any(|a| a.name.as_str() == "*") => {
                (self.report)(line, "LIT602", "import names explicitly".into())
            }
            _ => (),
        }
        visitor::walk_stmt(self, stmt);
        self.in_hook = previous;
    }
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        let mutable = match expr {
            py::Expr::List(l) => l.ctx == py::ExprContext::Load,
            py::Expr::Dict(_)
            | py::Expr::Set(_)
            | py::Expr::ListComp(_)
            | py::Expr::DictComp(_)
            | py::Expr::SetComp(_) => true,
            py::Expr::Call(c) => c
                .func
                .as_name_expr()
                .is_some_and(|n| matches!(n.id.as_str(), "list" | "dict" | "set" | "bytearray")),
            py::Expr::Attribute(a) => a.ctx != py::ExprContext::Load,
            py::Expr::Subscript(s) => s.ctx != py::ExprContext::Load,
            _ => false,
        };
        if mutable {
            (self.report)(
                self.lines.line_of(expr.range().start().to_usize()),
                "LIT601",
                "use immutable values in verified core code".into(),
            );
        }
        visitor::walk_expr(self, expr);
    }
}
