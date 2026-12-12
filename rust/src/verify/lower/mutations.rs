//! Collection writes lower to rebinding immutable values. This preserves
//! Python behavior only while the container is fresh and no other reference can
//! observe the write. Check the original AST before aliases disappear.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};
use ruff_text_size::TextRange;

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

#[derive(Clone, Copy)]
pub(super) enum WriteKind {
    List,
    Set,
    Map,
    Indexed,
    Update,
}

impl WriteKind {
    fn method(name: &str) -> Option<Self> {
        match name {
            "append" | "extend" => Some(Self::List),
            "add" => Some(Self::Set),
            "update" => Some(Self::Update),
            "setdefault" => Some(Self::Map),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::List => "list",
            Self::Set => "set",
            Self::Map => "dict",
            Self::Indexed => "list or dict",
            Self::Update => "set or dict",
        }
    }

    fn fresh(self, rhs: &py::Expr, builtin: impl Fn(&str) -> bool + Copy) -> bool {
        let kind = match rhs {
            py::Expr::If(branch) => {
                return self.fresh(&branch.body, builtin) && self.fresh(&branch.orelse, builtin);
            }
            py::Expr::List(_) | py::Expr::ListComp(_) => Self::List,
            py::Expr::Set(_) | py::Expr::SetComp(_) => Self::Set,
            py::Expr::Dict(_) | py::Expr::DictComp(_) => Self::Map,
            py::Expr::Call(c) => match name(&c.func).filter(|id| builtin(id)) {
                Some("list" | "sorted") => Self::List,
                Some("dict") => Self::Map,
                Some("set") => Self::Set,
                _ => return false,
            },
            _ => return false,
        };
        matches!(
            (self, kind),
            (Self::List | Self::Indexed, Self::List)
                | (Self::Map | Self::Indexed | Self::Update, Self::Map)
                | (Self::Set | Self::Update, Self::Set)
        )
    }
}

// Keep each write's enclosing blocks and statement positions. A fresh
// initializer must dominate the write. A container created inside a loop can be
// local to that iteration, while one created outside must stay unaliased
// across the entire loop, including statements after the write.
struct Write<'a> {
    container: &'a str,
    kind: WriteKind,
    range: TextRange,
    region: Option<(&'a py::Expr, &'a [py::Stmt])>,
}

#[derive(Default)]
struct Writes<'a> {
    blocks: Vec<(&'a [py::Stmt], usize)>,
    writes: Vec<Write<'a>>,
    shadowed: HashSet<&'a str>,
    augmented: Option<(TextRange, WriteKind)>,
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
        match stmt {
            py::Stmt::AugAssign(a) => {
                if let Some((range, kind)) = self.augmented
                    && range == stmt.range()
                {
                    self.write(&a.target, range, kind);
                }
            }
            py::Stmt::FunctionDef(f) => {
                self.shadowed.insert(f.name.as_str());
            }
            _ => {}
        }
        visitor::walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if self.augmented.is_none() {
            match expr {
                py::Expr::Subscript(s) if s.ctx == py::ExprContext::Store => {
                    self.write(&s.value, expr.range(), WriteKind::Indexed)
                }
                py::Expr::Call(c) => {
                    if let py::Expr::Attribute(a) = c.func.as_ref()
                        && let Some(kind) = WriteKind::method(a.attr.as_str())
                    {
                        self.write(&a.value, expr.range(), kind);
                    }
                }
                _ => {}
            }
        }
        if let py::Expr::Name(n) = expr
            && n.ctx == py::ExprContext::Store
        {
            self.shadowed.insert(n.id.as_str());
        }
        visitor::walk_expr(self, expr);
    }
}

impl<'a> Writes<'a> {
    fn write(&mut self, target: &'a py::Expr, range: TextRange, kind: WriteKind) {
        let container = name(target).unwrap_or_default();
        let region =
            self.blocks.iter().rev().find_map(|&(body, end)| {
                body[..end].iter().enumerate().rev().find_map(|(i, s)| {
                    initializer(s, container).map(|rhs| (rhs, &body[i + 1..=end]))
                })
            });
        self.writes.push(Write {
            container,
            kind,
            range,
            region,
        });
    }
}

struct Uses<'a> {
    container: &'a str,
    builtin: &'a dyn Fn(&str) -> bool,
    reject_capture: bool,
    escape: Option<TextRange>,
}

impl Uses<'_> {
    // and/or may return a reference to either operand. Only descend as
    // predicates when the enclosing expression consumes just their truth.
    fn predicate(&mut self, expr: &py::Expr) {
        match expr {
            py::Expr::Name(n) if n.id.as_str() == self.container => {}
            py::Expr::BoolOp(b) => {
                for value in &b.values {
                    self.predicate(value);
                }
            }
            _ => self.visit_expr(expr),
        }
    }
}

impl<'a> Visitor<'a> for Uses<'_> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        match stmt {
            _ if self.reject_capture => visitor::walk_stmt(self, stmt),
            py::Stmt::FunctionDef(_) => {
                self.reject_capture = true;
                visitor::walk_stmt(self, stmt);
                self.reject_capture = false;
            }
            py::Stmt::If(i) => {
                self.predicate(&i.test);
                self.visit_body(&i.body);
                for clause in &i.elif_else_clauses {
                    if let Some(test) = &clause.test {
                        self.predicate(test);
                    }
                    self.visit_body(&clause.body);
                }
            }
            py::Stmt::While(w) => {
                self.predicate(&w.test);
                self.visit_body(&w.body);
                self.visit_body(&w.orelse);
            }
            py::Stmt::AugAssign(a) if name(&a.target) == Some(self.container) => {
                self.visit_expr(&a.value);
            }
            _ => visitor::walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if self.escape.is_some() {
            return;
        }
        match expr {
            py::Expr::Name(n) if n.id.as_str() == self.container => {
                self.escape = Some(expr.range())
            }
            _ if self.reject_capture => visitor::walk_expr(self, expr),
            // Even a truth test in a delayed expression could observe a later write.
            py::Expr::Generator(_) | py::Expr::Lambda(_) => {
                self.reject_capture = true;
                visitor::walk_expr(self, expr);
                self.reject_capture = false;
            }
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => self.predicate(&u.operand),
            py::Expr::If(i) => {
                self.predicate(&i.test);
                self.visit_expr(&i.body);
                self.visit_expr(&i.orelse);
            }
            // Reading an element, a slice or a length does not expose the container.
            py::Expr::Subscript(s) if name(&s.value) == Some(self.container) => {
                self.visit_expr(&s.slice)
            }
            py::Expr::Call(c)
                if matches!(c.func.as_ref(),py::Expr::Attribute(a)
                    if name(&a.value)==Some(self.container)
                    && (a.attr.as_str()=="get" || WriteKind::method(a.attr.as_str()).is_some())) =>
            {
                self.visit_arguments(&c.arguments)
            }
            py::Expr::Compare(c)
                if matches!(c.ops.as_ref(), [py::CmpOp::In | py::CmpOp::NotIn])
                    && name(&c.operands[1]) == Some(self.container) =>
            {
                self.visit_expr(&c.operands[0])
            }
            // Built-in conversions consume the container immediately and
            // return a scalar or a snapshot. Nested values remain borrowed.
            py::Expr::Call(c)
                if name(&c.func).is_some_and(|id| {
                    matches!(id, "len" | "bool" | "list" | "tuple" | "set" | "frozenset")
                        && (self.builtin)(id)
                }) && matches!(c.arguments.args.as_slice(), [arg] if name(arg) == Some(self.container))
                    && c.arguments.keywords.is_empty() => {}
            py::Expr::Call(c)
                if name(&c.func)
                    .is_some_and(|id| matches!(id, "any" | "all") && (self.builtin)(id))
                    && c.arguments.keywords.is_empty() =>
            {
                if let [py::Expr::Generator(g)] = c.arguments.args.as_slice()
                    && let [comp] = g.generators.as_slice()
                    && !comp.is_async
                    && name(&comp.iter) == Some(self.container)
                {
                    // Only the iteration source may reference the container.
                    self.reject_capture = true;
                    self.visit_expr(&comp.target);
                    for test in &comp.ifs {
                        self.visit_expr(test);
                    }
                    self.visit_expr(&g.elt);
                    self.reject_capture = false;
                } else {
                    self.visit_arguments(&c.arguments);
                }
            }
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
        if binding
            .as_ref()
            .is_some_and(|id| id.as_str() == self.container)
        {
            self.escape = Some(p.range());
        }
        visitor::walk_pattern(self, p);
    }
}

fn initializer<'a>(stmt: &'a py::Stmt, container: &str) -> Option<&'a py::Expr> {
    match stmt {
        py::Stmt::Assign(a) if matches!(a.targets.as_slice(), [t] if name(t)==Some(container)) => {
            Some(&a.value)
        }
        py::Stmt::AnnAssign(a) if name(&a.target) == Some(container) => a.value.as_deref(),
        _ => None,
    }
}

pub(super) fn validate(
    lowerer: &Lowerer,
    module: &str,
    f: &py::StmtFunctionDef,
    augmented: Option<(TextRange, WriteKind)>,
) -> Result<(), VerifyError> {
    let pm = lowerer.loader.get(module);
    let mut scan = Writes {
        augmented,
        ..Writes::default()
    };
    scan.visit_body(&f.body);
    let builtin = |id: &str| {
        pm.require_unique(id).is_ok()
            && !scan.shadowed.contains(id)
            && !f.parameters.iter().any(|p| p.name().as_str() == id)
            && !pm.imports.contains_key(id)
            && !pm.module_imports.contains_key(id)
            && !pm.functions.contains_key(id)
            && !pm.classes.contains_key(id)
            && !pm.constants.contains_key(id)
    };
    if let Some((range, _)) = augmented
        && scan.writes.is_empty()
    {
        return Err(lowerer.err_node(module, range, "cannot resolve collection mutation"));
    }
    for Write {
        container,
        kind,
        range,
        region,
    } in scan.writes
    {
        let label = kind.label();
        if container.is_empty() {
            return Err(lowerer.err_node(
                module,
                range,
                format!("{label} mutation requires a fresh local {label}"),
            ));
        }
        let Some((_, statements)) = region.filter(|(rhs, _)| kind.fresh(rhs, builtin)) else {
            return Err(lowerer.err_node(module, range, format!("mutation of possibly borrowed {label} `{container}`; construct a fresh local {label} first")));
        };
        let mut uses = Uses {
            container,
            builtin: &builtin,
            reject_capture: false,
            escape: None,
        };
        uses.visit_body(statements);
        if let Some(location) = uses.escape {
            return Err(lowerer.err_node(
                module,
                location,
                format!("possible alias or rebinding of `{container}` before {label} mutation"),
            ));
        }
    }
    Ok(())
}

pub(super) fn augmented(
    lowerer: &Lowerer,
    module: &str,
    range: TextRange,
    ty: &Type,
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
                "cannot establish ownership for collection mutation",
            )
        })?;
    let kind = if matches!(ty, Type::Set(_)) {
        WriteKind::Set
    } else {
        WriteKind::List
    };
    validate(lowerer, module, f, Some((range, kind)))
}
