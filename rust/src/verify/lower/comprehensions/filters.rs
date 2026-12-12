//! Assignment expressions in pure comprehension filters.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};
use ruff_text_size::TextRange;

#[derive(Default)]
pub(super) struct Bindings(Vec<(String, Expr)>);

impl Bindings {
    // Comprehension IR has separate guard and projection expressions. A
    // projection is evaluated only after the guard succeeds, so it can reuse
    // the same pure terms under the facts established by that guard.
    pub(super) fn project(&self, mut body: Expr) -> Expr {
        for (var, val) in self.0.iter().rev() {
            body = Expr::Let {
                var: var.clone(),
                val: Box::new(val.clone()),
                body: Box::new(body),
            };
        }
        body
    }
}

// Python writes the enclosing scope, even on a rejected item. Only allow
// uses dominated by this assignment in this iteration. In particular an
// empty iterable does not initialize a local and closures can see later writes.
struct Uses<'a> {
    name: &'a str,
    target: TextRange,
    later: TextRange,
    outputs: &'a [&'a py::Expr],
    seen: bool,
    invalid: bool,
}

impl<'a> Visitor<'a> for Uses<'_> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        if matches!(stmt, py::Stmt::Global(_) | py::Stmt::Nonlocal(_)) {
            self.invalid = true;
        }
        visitor::walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if let py::Expr::Name(n) = expr
            && n.id.as_str() == self.name
        {
            if n.range == self.target {
                self.seen = true;
            } else if n.ctx != py::ExprContext::Load
                || !(self.later.contains_range(n.range)
                    || self
                        .outputs
                        .iter()
                        .any(|e| e.range().contains_range(n.range)))
            {
                self.invalid = true;
            }
        }
        if let py::Expr::Call(call) = expr
            && matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == self.name)
        {
            self.invalid = true;
        }
        if matches!(expr, py::Expr::Lambda(_) | py::Expr::Generator(_))
            && !expr.range().contains_range(self.target)
            && references_name(expr, self.name)
        {
            self.invalid = true;
        }
        visitor::walk_expr(self, expr);
    }
}

// These positions execute unconditionally on entry to the test. A later
// disjunct, for example, could leave the target uninitialized.
fn binding(expr: &py::Expr) -> Option<&py::ExprNamed> {
    let first = match expr {
        py::Expr::BoolOp(b) if b.op == py::BoolOp::Or => return binding(b.values.first()?),
        py::Expr::Compare(c) => c.operands.first()?,
        py::Expr::Call(c) if matches!(c.func.as_ref(), py::Expr::Name(n) if n.id.as_str()=="isinstance") => {
            c.arguments.args.first()?
        }
        _ => expr,
    };
    if let py::Expr::Named(n) = first {
        Some(n)
    } else {
        None
    }
}

fn replace_binding(expr: &mut py::Expr, load: py::ExprName) {
    match expr {
        py::Expr::BoolOp(b) => replace_binding(&mut b.values[0], load),
        py::Expr::Compare(c) => c.operands[0] = py::Expr::Name(load),
        py::Expr::Call(c) => c.arguments.args[0] = py::Expr::Name(load),
        _ => *expr = py::Expr::Name(load),
    }
}

impl Lowerer {
    pub(super) fn comprehension_filters(
        &mut self,
        module: &str,
        comp: &py::Comprehension,
        outputs: &[&py::Expr],
        env: &mut LocalEnv,
    ) -> Result<(Option<Expr>, Bindings), VerifyError> {
        let mut bindings = Bindings::default();
        let mut cond = None;
        for filter in &comp.ifs {
            // Split conjunctions only when needed. Never hoist an assignment
            // above an earlier guard, or out of a conditional branch.
            let parts = match filter {
                py::Expr::BoolOp(b)
                    if self.python_mode
                        && b.op == py::BoolOp::And
                        && b.values.iter().any(|v| binding(v).is_some()) =>
                {
                    &b.values[..]
                }
                _ => std::slice::from_ref(filter),
            };
            for part in parts {
                let mut rewritten;
                let test = if self.python_mode
                    && let Some(n) = binding(part)
                {
                    let py::Expr::Name(target) = n.target.as_ref() else {
                        return Err(self.err_node(
                            module,
                            n.range,
                            "expected a simple assignment name",
                        ));
                    };
                    let name = target.id.as_str();
                    let mut uses = Uses {
                        name,
                        target: target.range,
                        later: TextRange::new(n.range.end(), comp.range.end()),
                        outputs,
                        seen: false,
                        invalid: false,
                    };
                    let pm = self.loader.get(module);
                    if let Some(owner) = pm
                        .stmts
                        .iter()
                        .find(|stmt| stmt.range().contains_range(n.range))
                    {
                        uses.visit_stmt(owner);
                    }
                    if !uses.seen
                        || uses.invalid
                        || matches!(name, "_" | "self" | "cls")
                        || self
                            .check_builtin(
                                module,
                                name,
                                env,
                                pm.line_index.line_of(n.range.start().to_usize()),
                            )
                            .is_err()
                    {
                        return Err(self.err_node(
                            module,
                            n.range,
                            format!(
                                "assignment expression target `{name}` escapes or shadows a binding"
                            ),
                        ));
                    }
                    let (value, ty) = self.lower_expr(module, &n.value, env, None)?;
                    if matches!(ty, Type::Result(..)) {
                        return Err(self.err_node(
                            module,
                            n.range,
                            "raising assignment expression in comprehension",
                        ));
                    }
                    let var = format!("walrus'{}", target.range.start().to_usize());
                    let sequence = self.sequence_class(module, env, &n.value, &value);
                    env.insert(name.into(), var.clone(), ty);
                    if let Some(kind) = sequence {
                        env.sequences.insert(name.into(), kind);
                    }
                    bindings.0.push((var, value));
                    let mut load = target.clone();
                    load.ctx = py::ExprContext::Load;
                    rewritten = part.clone();
                    replace_binding(&mut rewritten, load);
                    &rewritten
                } else {
                    part
                };
                let c = bindings.project(self.lower_as_bool(module, test, env)?);
                let mut narrowed = env.with_narrowed(&extract_positive_some(test));
                self.apply_isinstance_narrowing(module, test, env, &mut narrowed)?;
                *env = narrowed;
                cond = Some(match cond {
                    Some(prev) => Expr::BinOp {
                        op: BinOp::And,
                        left: Box::new(prev),
                        right: Box::new(c),
                    },
                    None => c,
                });
            }
        }
        Ok((cond, bindings))
    }
}
