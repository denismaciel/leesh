//! Append and extend lower to rebinding an immutable sequence. This preserves
//! Python behavior only while the list is fresh and no other reference can
//! observe the write. Check the original AST before aliases disappear.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};
use ruff_text_size::TextRange;

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

fn list_write(stmt: &py::Stmt) -> Option<(&py::Expr, &py::ExprCall)> {
    let py::Stmt::Expr(e) = stmt else { return None };
    let call = e.value.as_call_expr()?;
    let py::Expr::Attribute(a) = call.func.as_ref() else {
        return None;
    };
    matches!(a.attr.as_str(), "append" | "extend").then_some((&a.value, call))
}

// Keep each write's enclosing blocks and statement positions. A fresh
// initializer must dominate the write. A list created inside a loop can be
// local to that iteration, while one created outside must stay unaliased
// across the entire loop, including statements after the write.
struct Write<'a> {
    list: &'a str,
    range: TextRange,
    region: Option<(&'a py::Expr, &'a [py::Stmt])>,
}

#[derive(Default)]
struct Writes<'a> {
    blocks: Vec<(&'a [py::Stmt], usize)>,
    writes: Vec<Write<'a>>,
    shadowed: HashSet<&'a str>,
    augmented: Option<TextRange>,
}

impl<'a> Visitor<'a> for Writes<'a> {
    fn visit_body(&mut self, body: &'a [py::Stmt]) {
        for (i, stmt) in body.iter().enumerate() {
            self.blocks.push((body, i));
            self.visit_stmt(stmt);
            self.blocks.pop();
        }
    }

    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        let target = match stmt {
            py::Stmt::AugAssign(a) if Some(stmt.range()) == self.augmented => {
                Some(a.target.as_ref())
            }
            py::Stmt::FunctionDef(f) => {
                self.shadowed.insert(f.name.as_str());
                None
            }
            _ if self.augmented.is_none() => list_write(stmt).map(|(target, _)| target),
            _ => None,
        };
        if let Some(target) = target {
            let list = name(target).unwrap_or_default();
            let region =
                self.blocks.iter().rev().find_map(|&(body, end)| {
                    body[..end].iter().enumerate().rev().find_map(|(i, s)| {
                        initializer(s, list).map(|rhs| (rhs, &body[i + 1..=end]))
                    })
                });
            self.writes.push(Write {
                list,
                range: stmt.range(),
                region,
            });
        }
        visitor::walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if let py::Expr::Name(n) = expr
            && n.ctx == py::ExprContext::Store
        {
            self.shadowed.insert(n.id.as_str());
        }
        visitor::walk_expr(self, expr);
    }
}

struct Uses<'a> {
    list: &'a str,
    builtin_len: bool,
    escape: Option<TextRange>,
}

impl<'a> Visitor<'a> for Uses<'_> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        if let Some((target, call)) = list_write(stmt)
            && name(target) == Some(self.list)
        {
            self.visit_arguments(&call.arguments);
            return;
        }
        if let py::Stmt::AugAssign(a) = stmt
            && name(&a.target) == Some(self.list)
        {
            self.visit_expr(&a.value);
            return;
        }
        visitor::walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if self.escape.is_some() {
            return;
        }
        match expr {
            // Reading an element, a slice or a length does not expose the container.
            py::Expr::Subscript(s)
                if s.ctx == py::ExprContext::Load && name(&s.value) == Some(self.list) =>
            {
                self.visit_expr(&s.slice)
            }
            py::Expr::Call(c)
                if self.builtin_len
                    && name(&c.func) == Some("len")
                    && matches!(c.arguments.args.as_slice(), [arg] if name(arg) == Some(self.list))
                    && c.arguments.keywords.is_empty() => {}
            py::Expr::Name(n) if n.id.as_str() == self.list => self.escape = Some(expr.range()),
            _ => visitor::walk_expr(self, expr),
        }
    }

    fn visit_pattern(&mut self, p: &'a py::Pattern) {
        let binding = match p {
            py::Pattern::MatchAs(p) => &p.name,
            py::Pattern::MatchStar(p) => &p.name,
            py::Pattern::MatchMapping(p) => &p.rest,
            _ => &None,
        };
        if binding.as_ref().is_some_and(|id| id.as_str() == self.list) {
            self.escape = Some(p.range());
        }
        visitor::walk_pattern(self, p);
    }
}

fn initializer<'a>(stmt: &'a py::Stmt, list: &str) -> Option<&'a py::Expr> {
    match stmt {
        py::Stmt::Assign(a) if matches!(a.targets.as_slice(), [t] if name(t)==Some(list)) => {
            Some(&a.value)
        }
        py::Stmt::AnnAssign(a) if name(&a.target) == Some(list) => a.value.as_deref(),
        _ => None,
    }
}

pub(super) fn validate(
    lowerer: &Lowerer,
    module: &str,
    f: &py::StmtFunctionDef,
    augmented: Option<TextRange>,
) -> Result<(), VerifyError> {
    let pm = lowerer.loader.get(module);
    let mut scan = Writes {
        augmented,
        ..Writes::default()
    };
    scan.visit_body(&f.body);
    let builtin = |id: &str| {
        !scan.shadowed.contains(id)
            && !f.parameters.iter().any(|p| p.name().as_str() == id)
            && !pm.imports.contains_key(id)
            && !pm.module_imports.contains_key(id)
            && !pm.functions.contains_key(id)
            && !pm.classes.contains_key(id)
            && !pm.constants.contains_key(id)
    };
    if let Some(range) = augmented
        && scan.writes.is_empty()
    {
        return Err(lowerer.err_node(module, range, "cannot resolve list mutation"));
    }
    for Write {
        list,
        range,
        region,
    } in scan.writes
    {
        if list.is_empty() {
            return Err(lowerer.err_node(
                module,
                range,
                "list mutation requires a fresh local list",
            ));
        }
        let Some((_, statements)) = region.filter(|(rhs, _)| match rhs {
            py::Expr::List(_) | py::Expr::ListComp(_) => true,
            py::Expr::Call(c) => {
                name(&c.func).is_some_and(|id| matches!(id, "list" | "sorted") && builtin(id))
            }
            _ => false,
        }) else {
            return Err(lowerer.err_node(module, range, format!("mutation of possibly borrowed list `{list}`; construct a fresh local list first")));
        };
        let mut uses = Uses {
            list,
            builtin_len: builtin("len"),
            escape: None,
        };
        uses.visit_body(statements);
        if let Some(location) = uses.escape {
            return Err(lowerer.err_node(
                module,
                location,
                format!("possible alias or rebinding of `{list}` before list mutation"),
            ));
        }
    }
    Ok(())
}

pub(super) fn augmented(
    lowerer: &Lowerer,
    module: &str,
    range: TextRange,
) -> Result<(), VerifyError> {
    let f = lowerer
        .loader
        .get(module)
        .stmts
        .iter()
        .find_map(|stmt| match stmt {
            py::Stmt::FunctionDef(f) if f.range.contains_range(range) => Some(f),
            _ => None,
        })
        .ok_or_else(|| {
            lowerer.err_node(
                module,
                range,
                "cannot establish ownership for list mutation",
            )
        })?;
    validate(lowerer, module, f, Some(range))
}
