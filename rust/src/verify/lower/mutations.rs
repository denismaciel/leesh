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
    Bucket,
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
            Self::Map | Self::Bucket => "dict",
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

// Only a standalone operation with a newly constructed empty list can
// preserve the identity of every bucket under immutable map updates.
pub(super) fn bucket_append(stmt: &py::Stmt) -> Option<(&py::Expr, &py::Expr, &py::Expr)> {
    let py::Stmt::Expr(e) = stmt else { return None };
    let py::Expr::Call(append) = e.value.as_ref() else {
        return None;
    };
    let py::Expr::Attribute(method) = append.func.as_ref() else {
        return None;
    };
    let py::Expr::Call(insert) = method.value.as_ref() else {
        return None;
    };
    let py::Expr::Attribute(map) = insert.func.as_ref() else {
        return None;
    };
    let [key, py::Expr::List(default)] = insert.arguments.args.as_ref() else {
        return None;
    };
    let [value] = append.arguments.args.as_ref() else {
        return None;
    };
    if method.attr.as_str() != "append"
        || map.attr.as_str() != "setdefault"
        || !default.elts.is_empty()
        || !insert.arguments.keywords.is_empty()
        || !append.arguments.keywords.is_empty()
        || matches!(key, py::Expr::Starred(_))
        || matches!(value, py::Expr::Starred(_))
        || name(&map.value).is_none()
    {
        return None;
    }
    Some((&map.value, key, value))
}

// A fresh map begins empty. After each complete append every bucket is
// nonempty. Prove this at loop entry and every backedge, including nested
// loops and branches that skip the append.
pub(super) fn map_invariants(
    stmt: &py::Stmt,
    env: &LocalEnv,
) -> std::collections::BTreeSet<String> {
    struct Groups<'a> {
        env: &'a LocalEnv,
        counters: HashMap<&'a str, &'a str>,
        checks: std::collections::BTreeSet<String>,
    }
    impl<'a> Visitor<'a> for Groups<'a> {
        fn visit_expr(&mut self, _: &'a py::Expr) {}

        fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
            // A read with a zero default followed by an increment suggests
            // a counter. Dafny still checks every write and the initial map.
            if let py::Stmt::Assign(a) = stmt
                && let [target] = a.targets.as_slice()
            {
                if let Some(local) = name(target)
                    && let py::Expr::Call(call) = a.value.as_ref()
                    && let py::Expr::Attribute(attr) = call.func.as_ref()
                    && attr.attr.as_str() == "get"
                    && let Some(map) = name(&attr.value)
                    && let [_, py::Expr::NumberLiteral(n)] = call.arguments.args.as_ref()
                    && let py::Number::Int(i) = &n.value
                    && i.as_i64() == Some(0)
                {
                    self.counters.insert(local, map);
                }
                if let py::Expr::Subscript(slot) = target
                    && let Some(map) = name(&slot.value)
                    && let py::Expr::BinOp(sum) = a.value.as_ref()
                    && sum.op == py::Operator::Add
                    && let Some(local) = name(&sum.left)
                    && self.counters.get(local) == Some(&map)
                    && let py::Expr::NumberLiteral(n) = sum.right.as_ref()
                    && let py::Number::Int(i) = &n.value
                    && i.as_i64() == Some(1)
                    && let Some((var, Type::Map(_, value))) = self.env.vars.get(map)
                    && matches!(value.as_ref(), Type::Int)
                {
                    self.checks.insert(format!(
                        "forall counter'key :: counter'key in {var} ==> 0 <= {var}[counter'key]"
                    ));
                }
            }
            if let Some((map, _, _)) = bucket_append(stmt)
                && let Some(id) = name(map)
                && let Some((var, Type::Map(..))) = self.env.vars.get(id)
            {
                self.checks.insert(format!(
                    "forall bucket'key :: bucket'key in {var} ==> |{var}[bucket'key]| > 0"
                ));
            } else {
                visitor::walk_stmt(self, stmt);
            }
        }
    }
    let mut groups = Groups {
        env,
        counters: Default::default(),
        checks: Default::default(),
    };
    groups.visit_stmt(stmt);
    groups.checks
}

// Reading even one bucket can leak a reference to it. Until the end of
// the enclosing write region allow only the same grouping operation.
// In particular an alias after the append in a loop can survive a backedge.
struct Buckets<'a> {
    container: &'a str,
    escape: Option<TextRange>,
}

impl<'a> Visitor<'a> for Buckets<'_> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        if self.escape.is_some() {
            return;
        }
        if let Some((map, key, value)) = bucket_append(stmt)
            && name(map) == Some(self.container)
        {
            self.visit_expr(key);
            self.visit_expr(value);
            return;
        }
        // Restrict the prefix to scopes with explicit name bindings. A
        // closure created before initialization could later expose a bucket.
        match stmt {
            py::Stmt::Assign(_)
            | py::Stmt::AnnAssign(_)
            | py::Stmt::AugAssign(_)
            | py::Stmt::If(_)
            | py::Stmt::For(_)
            | py::Stmt::While(_)
            | py::Stmt::Assert(_)
            | py::Stmt::Raise(_)
            | py::Stmt::Expr(_)
            | py::Stmt::Pass(_)
            | py::Stmt::Break(_)
            | py::Stmt::Continue(_)
            | py::Stmt::Return(_) => visitor::walk_stmt(self, stmt),
            _ => self.escape = Some(stmt.range()),
        }
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if name(expr) == Some(self.container) {
            self.escape = Some(expr.range());
        } else {
            visitor::walk_expr(self, expr);
        }
    }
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
        if self.augmented.is_none()
            && let Some((map, key, value)) = bucket_append(stmt)
        {
            self.write(map, stmt.range(), WriteKind::Bucket);
            self.visit_expr(key);
            self.visit_expr(value);
            return;
        }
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
        if matches!(kind, WriteKind::Bucket) {
            // Require a top-level initializer so a write cannot cross a
            // function boundary or rely on another branch's allocation.
            let owned = region.and_then(|(rhs, statements)| {
                if !matches!(rhs,py::Expr::Dict(d) if d.items.is_empty())
                    || f.parameters.iter().any(|p| p.name().as_str() == container)
                {
                    return None;
                }
                let index = f.body.iter().position(|s| {
                    initializer(s, container).is_some_and(|init| init.range() == rhs.range())
                })?;
                Some((&f.body[..index], statements))
            });
            let Some((before, statements)) = owned else {
                return Err(lowerer.err_node(
                    module,
                    range,
                    "setdefault append requires a fresh local empty dict",
                ));
            };
            let mut buckets = Buckets {
                container,
                escape: None,
            };
            buckets.visit_body(before);
            buckets.visit_body(statements);
            if let Some(location) = buckets.escape {
                return Err(lowerer.err_node(
                    module,
                    location,
                    format!("possible alias or rebinding of `{container}` before bucket mutation"),
                ));
            }
            continue;
        }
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

// A pop assignment has no deferred operands, so only statements between
// the dominating allocation and this top-level write can expose the map.
// The caller proves that the initializer actually creates a new dictionary.
pub(super) fn pop_initializer(
    lowerer: &Lowerer,
    module: &str,
    range: TextRange,
    container: &str,
) -> Result<py::Expr, VerifyError> {
    let invalid = || lowerer.err_node(module, range, "pop requires a fresh local dictionary");
    let (f, end) = lowerer
        .loader
        .get(module)
        .stmts
        .iter()
        .find_map(|stmt| {
            let py::Stmt::FunctionDef(f) = stmt else {
                return None;
            };
            let end = f.body.iter().position(|s| s.range() == range)?;
            Some((f, end))
        })
        .ok_or_else(invalid)?;
    let (start, init) = f.body[..end]
        .iter()
        .enumerate()
        .rev()
        .find_map(|(i, s)| initializer(s, container).map(|rhs| (i, rhs)))
        .ok_or_else(invalid)?;
    if f.parameters.iter().any(|p| p.name().as_str() == container)
        || py::helpers::any_over_body(
            &f.body[..=start],
            |e| matches!(e,py::Expr::Name(n) if n.id.as_str()==container && n.ctx==py::ExprContext::Load),
        )
    {
        return Err(invalid());
    }
    let mut uses = Uses {
        container,
        builtin: &|_| false,
        reject_capture: false,
        escape: None,
    };
    uses.visit_body(&f.body[start + 1..end]);
    if let Some(at) = uses.escape {
        return Err(lowerer.err_node(
            module,
            at,
            "possible alias or rebinding before dictionary pop",
        ));
    }
    Ok(init.clone())
}
