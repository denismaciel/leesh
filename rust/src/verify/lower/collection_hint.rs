//! Infer only the element type of a fresh set() or []. Do not lower later expressions
//! speculatively: normal statement lowering still checks every read and write.
use super::*;

pub(super) fn infer(
    lowerer: &mut Lowerer,
    module: &str,
    env: &LocalEnv,
    target: &str,
    value: &py::Expr,
    rest: &[&py::Stmt],
) -> Option<Type> {
    if !lowerer.python_mode {
        return None;
    }
    let kind = match value {
        py::Expr::List(l) if l.elts.is_empty() => Collection::List,
        py::Expr::Call(call)
            if call.func.as_name_expr()?.id.as_str() == "set"
                && call.arguments.args.is_empty()
                && call.arguments.keywords.is_empty() =>
        {
            Collection::Set
        }
        _ => return None,
    };
    let mut scan = Scan {
        lowerer,
        module,
        kind,
        env,
        target,
        loops: Vec::new(),
        element: None,
    };
    for stmt in rest {
        scan.statement(stmt)?;
    }
    let item = scan.element?;
    match scan.kind {
        Collection::List => Some(Type::Seq(Box::new(item))),
        Collection::Set => bucket_key(lowerer, &item).then(|| Type::Set(Box::new(item))),
    }
}

enum Collection {
    List,
    Set,
}

impl Collection {
    fn method(&self) -> &'static str {
        match self {
            Self::List => "append",
            Self::Set => "add",
        }
    }
}

struct Scan<'a> {
    lowerer: &'a mut Lowerer,
    module: &'a str,
    kind: Collection,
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

    // Use only an already registered, unambiguous record type. Arguments
    // and constructor guards are checked at the actual append site.
    fn record(&mut self, expr: &py::Expr) -> Option<Type> {
        let name = expr.as_call_expr()?.func.as_name_expr()?.id.as_str();
        if self.env.vars.contains_key(name)
            || self.env.local_fns.contains_key(name)
            || self.loops.iter().any(|(local, _)| local == name)
        {
            return None;
        }
        let loader = &mut self.lowerer.loader;
        loader.get(self.module).require_unique(name).ok()?;
        let ResolvedSymbol::Class { module, stmt_idx } =
            loader.resolve_symbol(self.module, name).ok()??
        else {
            return None;
        };
        let mut records = self.lowerer.dataclass_meta.iter().filter(|(_, meta)| {
            meta.module == module && meta.class_stmt_idx == stmt_idx && meta.type_args.is_empty()
        });
        let (name, _) = records.next()?;
        records
            .next()
            .is_none()
            .then(|| Type::Dataclass(name.clone()))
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
                    && a.attr.as_str() == self.kind.method()
                    && matches!(a.value.as_ref(), py::Expr::Name(n) if n.id.as_str() == self.target) =>
            {
                let [arg] = c.arguments.args.as_ref() else {
                    return None;
                };
                let ty = match self.kind {
                    Collection::List => self.record(arg)?,
                    Collection::Set if matches!(arg, py::Expr::Attribute(_)) => {
                        self.projection(arg)?
                    }
                    Collection::Set => return None,
                };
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
