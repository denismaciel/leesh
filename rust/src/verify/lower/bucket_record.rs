//! Python groups records by exact class and comparing fields. Require the
//! generated hash and equality over the same immutable data modeled in Dafny.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};

pub(super) fn valid(lowerer: &Lowerer, name: &str) -> Option<()> {
    record(lowerer, name, None)
}

// The input record is only read. Its other fields need not be hashable.
pub(super) fn projection(lowerer: &Lowerer, name: &str, field: &str) -> Option<()> {
    record(lowerer, name, Some(field))
}

fn record(lowerer: &Lowerer, name: &str, projection: Option<&str>) -> Option<()> {
    // Requires a unique dataclasses.dataclass import, frozen=True, one
    // decorator, and no bases, metaclass or generic parameters.
    lowerer.record_tag(name)?;
    if lowerer.loader.src_roots.iter().any(|root| {
        root.join("dataclasses.py").is_file() || root.join("dataclasses/__init__.py").is_file()
    }) {
        return None;
    }
    let meta = lowerer.dataclass_meta.get(name)?;
    let module = lowerer.loader.get(&meta.module);
    let py::Stmt::ClassDef(class) = &module.stmts[meta.class_stmt_idx] else {
        return None;
    };
    let class_name = class.name.as_str();
    let line = module
        .line_index
        .line_of(class.name.range().start().to_usize());
    module.require_unique(class_name).ok()?;
    let decorator = class.decorator_list.first()?.expression.as_call_expr()?;
    let mut flags = HashSet::new();
    if !decorator.arguments.args.is_empty()
        || !decorator.arguments.keywords.iter().all(|kw| {
            matches!(kw.arg.as_deref(), Some(key @ ("frozen" | "slots" | "kw_only" | "eq"))
                if flags.insert(key))
                && matches!(&kw.value, py::Expr::BooleanLiteral(b) if b.value)
        })
    {
        return None;
    }

    // Reject methods (including __eq__, __hash__ and __post_init__), class
    // variables and executable defaults. In particular field(compare=False) and custom
    // descriptors cannot silently remove or change a component of the key.
    if let Some(key) = projection
        && !meta.fields.iter().any(|f| f.py_name == key)
    {
        return None;
    }
    let mut fields = meta.fields.iter();
    for stmt in &class.body {
        if is_docstring_stmt(stmt) {
            continue;
        }
        let py::Stmt::AnnAssign(a) = stmt else {
            return None;
        };
        let field = fields.next()?;
        let key = a.target.as_name_expr()?.id.as_str();
        if key.starts_with("__") || key != field.py_name || !field.init {
            return None;
        }
        let (annotation, ty) = match (a.annotation.as_ref(), &field.ty) {
            (py::Expr::BinOp(b), Type::Option(inner))
                if b.op == py::Operator::BitOr
                    && matches!(b.right.as_ref(), py::Expr::NoneLiteral(_))
                    && matches!(a.value.as_deref(), None | Some(py::Expr::NoneLiteral(_))) =>
            {
                (b.left.as_ref(), inner.as_ref())
            }
            (annotation, ty) if a.value.is_none() => (annotation, ty),
            _ => return None,
        };
        if projection.is_some() {
            continue;
        }
        let kind = annotation.as_name_expr()?.id.as_str();
        if !matches!(
            (kind, ty),
            ("str", Type::Str) | ("int", Type::Int) | ("bool", Type::Bool) | ("bytes", Type::Bytes)
        ) {
            return None;
        }
        lowerer
            .check_builtin(&meta.module, kind, &LocalEnv::default(), line)
            .ok()?;
    }
    if fields.next().is_some() || meta.fields.is_empty() {
        return None;
    }

    // A subclass can override hashing or compare unequal despite matching
    // all fields. Refuse visible subclass declarations, including aliases.
    for pm in lowerer.loader.modules.values() {
        let mut scan = Overrides {
            pm,
            class_name,
            found: false,
        };
        scan.visit_body(&pm.stmts);
        if scan.found {
            return None;
        }
    }
    Some(())
}

struct Overrides<'a> {
    pm: &'a ParsedModule,
    class_name: &'a str,
    found: bool,
}

impl Overrides<'_> {
    fn refers_to_key(&self, expr: &py::Expr) -> bool {
        match expr {
            py::Expr::Name(n) => {
                n.id.as_str() == self.class_name
                    || self
                        .pm
                        .imports
                        .get(n.id.as_str())
                        .is_some_and(|i| i.name == self.class_name)
            }
            py::Expr::Attribute(a) => a.attr.as_str() == self.class_name,
            py::Expr::Subscript(s) => self.refers_to_key(&s.value),
            _ => false,
        }
    }
}

impl<'a> Visitor<'a> for Overrides<'_> {
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        self.found |= match expr {
            py::Expr::Attribute(a) if a.ctx != py::ExprContext::Load => {
                self.refers_to_key(&a.value)
            }
            py::Expr::Call(call)
                if call
                    .func
                    .as_name_expr()
                    .is_some_and(|n| matches!(n.id.as_str(), "setattr" | "delattr")) =>
            {
                call.arguments
                    .args
                    .first()
                    .is_some_and(|arg| self.refers_to_key(arg))
            }
            _ => false,
        };
        if !self.found {
            visitor::walk_expr(self, expr);
        }
    }

    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        self.found |= match stmt {
            py::Stmt::ClassDef(c) => c.bases().iter().any(|b| self.refers_to_key(b)),
            py::Stmt::Assign(a) => self.refers_to_key(&a.value),
            py::Stmt::AnnAssign(a) => a.value.as_deref().is_some_and(|v| self.refers_to_key(v)),
            _ => false,
        };
        if !self.found {
            visitor::walk_stmt(self, stmt);
        }
    }
}
