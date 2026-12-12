//! Infer only the element type of a fresh set(). Do not lower later expressions
//! speculatively: normal statement lowering still checks every read and write.
use super::*;

pub(super) fn infer(
    lowerer: &Lowerer,
    env: &LocalEnv,
    target: &str,
    value: &py::Expr,
    rest: &[&py::Stmt],
) -> Option<Type> {
    let call = value.as_call_expr()?;
    if !lowerer.python_mode
        || call.func.as_name_expr()?.id.as_str() != "set"
        || !call.arguments.args.is_empty()
        || !call.arguments.keywords.is_empty()
    {
        return None;
    }
    let mut scan = Scan {
        lowerer,
        env,
        target,
        loops: Vec::new(),
        element: None,
    };
    for stmt in rest {
        scan.statement(stmt)?;
    }
    let item = scan.element?;
    bucket_key(lowerer, &item).then(|| Type::Set(Box::new(item)))
}

struct Scan<'a> {
    lowerer: &'a Lowerer,
    env: &'a LocalEnv,
    target: &'a str,
    loops: Vec<(String, Option<Type>)>,
    element: Option<Type>,
}

impl Scan<'_> {
    fn projection(&self, expr: &py::Expr) -> Option<Type> {
        match expr {
            py::Expr::Name(n) => {
                let name = n.id.as_str();
                if let Some((_, ty)) = self.loops.iter().rev().find(|(k, _)| k == name) {
                    return ty.clone();
                }
                Some(self.env.vars.get(name)?.1.clone())
            }
            py::Expr::Attribute(a) => {
                let Type::Dataclass(name) = self.projection(&a.value)? else {
                    return None;
                };
                let meta = self.lowerer.dataclass_meta.get(&name)?;
                let field = meta.fields.iter().find(|f| f.py_name == a.attr.as_str())?;
                Some(field.ty.clone())
            }
            py::Expr::Subscript(s) => {
                let Type::Map(_, value) = self.projection(&s.value)? else {
                    return None;
                };
                Some(*value)
            }
            _ => None,
        }
    }

    fn statement(&mut self, stmt: &py::Stmt) -> Option<()> {
        match stmt {
            py::Stmt::For(f) if !f.is_async => {
                let name = f.target.as_name_expr()?.id.to_string();
                let item = match self.projection(&f.iter) {
                    Some(Type::Seq(inner)) => Some(*inner),
                    _ => None,
                };
                self.loops.push((name, item));
                for stmt in &f.body {
                    self.statement(stmt)?;
                }
                self.loops.pop();
            }
            py::Stmt::If(branch) => {
                for stmt in branch
                    .body
                    .iter()
                    .chain(branch.elif_else_clauses.iter().flat_map(|c| &c.body))
                {
                    self.statement(stmt)?;
                }
            }
            py::Stmt::Expr(e)
                if let py::Expr::Call(c) = e.value.as_ref()
                    && let py::Expr::Attribute(a) = c.func.as_ref()
                    && a.attr.as_str() == "add"
                    && matches!(a.value.as_ref(), py::Expr::Name(n) if n.id.as_str() == self.target) =>
            {
                let [arg @ py::Expr::Attribute(_)] = c.arguments.args.as_ref() else {
                    return None;
                };
                let ty = self.projection(arg)?;
                if self.element.as_ref().is_some_and(|prior| *prior != ty) {
                    return None;
                }
                self.element = Some(ty);
            }
            _ => {}
        }
        Some(())
    }
}
