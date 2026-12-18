//! Ruff's production parser with a small CPython-shaped adapter for rule parity.
use ruff_python_ast as py;
use ruff_text_size::{Ranged, TextRange, TextSize};
use std::cell::Cell;
use std::collections::VecDeque;
macro_rules! node_fields {
    ({ $($key:literal : $value:expr),* $(,)? }) => {{
        let mut _fields = Vec::new();
        $(
            let _v = Node::from($value);
            if !(_v.is_null() || matches!(&_v, Node::List(l) if l.is_empty())) {
                _fields.push(($key, _v));
            }
        )*
        _fields
    }};
}
type Fields = Vec<(&'static str, Node)>;
/// A CPython-shaped syntax tree value. Every workspace tree stays in memory
/// for cross-file rules, so the representation is compact: kind, id and start
/// position are struct fields, field names are static, and operator and
/// expression-context markers are stored inline.
#[derive(Debug, Clone, PartialEq)]
pub enum Node {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(Box<str>),
    List(Box<[Node]>),
    Obj(Box<Obj>),
    /// An operator or expression context: only its kind and id are ever read.
    Tag(&'static str, u32),
    Bytes,
    Ellipsis,
    /// An integer literal too large for `i64`, kept as source digits.
    BigInt(Box<str>),
    Complex(Box<[f64; 2]>),
}
#[derive(Debug, Clone, PartialEq)]
pub struct Obj {
    kind: &'static str,
    id: u32,
    line: u32,
    col: u32,
    fields: Box<[(&'static str, Node)]>,
}
static NULL: Node = Node::Null;
impl Node {
    pub fn get(&self, field: &str) -> Option<&Node> {
        match self {
            Node::Obj(o) => o.fields.iter().find(|(k, _)| *k == field).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn get_mut(&mut self, field: &str) -> Option<&mut Node> {
        match self {
            Node::Obj(o) => o
                .fields
                .iter_mut()
                .find(|(k, _)| *k == field)
                .map(|(_, v)| v),
            _ => None,
        }
    }
    pub(crate) fn fields(&self) -> &[(&'static str, Node)] {
        match self {
            Node::Obj(o) => &o.fields,
            _ => &[],
        }
    }
    /// Field values in declaration order; empty for anything but a syntax node.
    pub fn values(&self) -> impl Iterator<Item = &Node> {
        self.fields().iter().map(|(_, v)| v)
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut Node> {
        let fields: &mut [(&'static str, Node)] = match self {
            Node::Obj(o) => &mut o.fields,
            _ => &mut [],
        };
        fields.iter_mut().map(|(_, v)| v)
    }
    /// True for syntax nodes and markers: everything that has a kind.
    pub fn is_node(&self) -> bool {
        matches!(self, Node::Obj(_) | Node::Tag(..))
    }
    pub fn is_null(&self) -> bool {
        matches!(self, Node::Null)
    }
    pub fn is_string(&self) -> bool {
        matches!(self, Node::Str(_))
    }
    pub fn is_number(&self) -> bool {
        matches!(self, Node::Int(_) | Node::Float(_))
    }
    pub fn is_boolean(&self) -> bool {
        matches!(self, Node::Bool(_))
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Node::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Node::Bool(b) => Some(*b),
            _ => None,
        }
    }
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Node::Int(i) => u64::try_from(*i).ok(),
            _ => None,
        }
    }
    pub fn as_list_mut(&mut self) -> Option<&mut [Node]> {
        match self {
            Node::List(l) => Some(l),
            _ => None,
        }
    }
    /// Start position as (line, byte column); `None` for non-syntax values.
    pub fn position(&self) -> Option<(usize, usize)> {
        match self {
            Node::Obj(o) => Some((o.line as usize, o.col as usize)),
            _ => None,
        }
    }
    pub fn set_position(&mut self, line: usize, col: usize) {
        if let Node::Obj(o) = self {
            o.line = line as u32;
            o.col = col as u32;
        }
    }
    pub fn set_id(&mut self, id: usize) {
        match self {
            Node::Obj(o) => o.id = id as u32,
            Node::Tag(_, i) => *i = id as u32,
            _ => {}
        }
    }
    fn set(&mut self, field: &str, value: Node) {
        if let Some(slot) = self.get_mut(field) {
            *slot = value;
        }
    }
}
impl std::ops::Index<&str> for Node {
    type Output = Node;
    fn index(&self, field: &str) -> &Node {
        self.get(field).unwrap_or(&NULL)
    }
}
/// The JSON text of a literal value, as the reference implementation renders it.
impl std::fmt::Display for Node {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use serde_json::json;
        let value = match self {
            Node::Null => json!(null),
            Node::Bool(b) => json!(b),
            Node::Int(i) => json!(i),
            Node::Float(x) => json!(x),
            Node::Str(s) => json!(&**s),
            Node::Tag(kind, _) => json!(kind),
            Node::Bytes => json!({"_bytes": true}),
            Node::Ellipsis => json!({"_ellipsis": true}),
            Node::BigInt(digits) => json!({"_integer": &**digits}),
            Node::Complex(parts) => json!({"_complex": parts.to_vec()}),
            Node::List(_) | Node::Obj(_) => return write!(f, "{self:?}"),
        };
        write!(f, "{value}")
    }
}
impl From<&str> for Node {
    fn from(value: &str) -> Self {
        Node::Str(value.into())
    }
}
impl From<String> for Node {
    fn from(value: String) -> Self {
        Node::Str(value.into())
    }
}
impl From<bool> for Node {
    fn from(value: bool) -> Self {
        Node::Bool(value)
    }
}
impl From<i64> for Node {
    fn from(value: i64) -> Self {
        Node::Int(value)
    }
}
impl From<i32> for Node {
    fn from(value: i32) -> Self {
        Node::Int(value.into())
    }
}
impl From<u32> for Node {
    fn from(value: u32) -> Self {
        Node::Int(value.into())
    }
}
impl From<usize> for Node {
    fn from(value: usize) -> Self {
        Node::Int(value as i64)
    }
}
// JSON has no non-finite numbers: the reference tree holds null for them.
impl From<f64> for Node {
    fn from(value: f64) -> Self {
        if value.is_finite() {
            Node::Float(value)
        } else {
            Node::Null
        }
    }
}
impl<T: Into<Node>> From<Option<T>> for Node {
    fn from(value: Option<T>) -> Self {
        value.map_or(Node::Null, Into::into)
    }
}
impl<T: Into<Node>> From<Vec<T>> for Node {
    fn from(value: Vec<T>) -> Self {
        Node::List(value.into_iter().map(Into::into).collect())
    }
}
pub use crate::model::ParseFailure;
pub fn kind(n: &Node) -> &str {
    match n {
        Node::Obj(o) => o.kind,
        Node::Tag(kind, _) => kind,
        _ => "",
    }
}
pub fn s<'a>(n: &'a Node, field: &str) -> &'a str {
    n.get(field).and_then(Node::as_str).unwrap_or("")
}
pub fn items<'a>(n: &'a Node, field: &str) -> &'a [Node] {
    match n.get(field) {
        Some(Node::List(l)) => l,
        _ => &[],
    }
}
pub fn child<'a>(n: &'a Node, field: &str) -> &'a Node {
    n.get(field).unwrap_or(&NULL)
}
pub fn id(n: &Node) -> usize {
    match n {
        Node::Obj(o) => o.id as usize,
        Node::Tag(_, id) => *id as usize,
        _ => 0,
    }
}
#[inline]
pub fn for_each_child<'a>(n: &'a Node, mut f: impl FnMut(&'a Node)) {
    if let Node::Obj(o) = n {
        for (_, value) in &o.fields {
            match value {
                Node::Obj(_) | Node::Tag(..) => f(value),
                Node::List(values) => {
                    for v in values {
                        if v.is_node() {
                            f(v);
                        }
                    }
                }
                _ => {}
            }
        }
    }
}
pub fn children(n: &Node) -> Vec<&Node> {
    let mut result = Vec::new();
    for_each_child(n, |c| result.push(c));
    result
}
pub fn walk(n: &Node) -> Vec<&Node> {
    let mut queue = VecDeque::with_capacity(64);
    queue.push_back(n);
    let mut result = Vec::with_capacity(64);
    while let Some(node) = queue.pop_front() {
        result.push(node);
        for_each_child(node, |c| queue.push_back(c));
    }
    result
}
#[inline]
fn ctx_name(ctx: py::ExprContext) -> &'static str {
    match ctx {
        py::ExprContext::Load => "Load",
        py::ExprContext::Store => "Store",
        py::ExprContext::Del => "Del",
        py::ExprContext::Invalid => "Invalid",
    }
}
#[inline]
fn boolop_name(op: py::BoolOp) -> &'static str {
    match op {
        py::BoolOp::And => "And",
        py::BoolOp::Or => "Or",
    }
}
#[inline]
fn op_name(op: py::Operator) -> &'static str {
    match op {
        py::Operator::Add => "Add",
        py::Operator::Sub => "Sub",
        py::Operator::Mult => "Mult",
        py::Operator::MatMult => "MatMult",
        py::Operator::Div => "Div",
        py::Operator::Mod => "Mod",
        py::Operator::Pow => "Pow",
        py::Operator::LShift => "LShift",
        py::Operator::RShift => "RShift",
        py::Operator::BitOr => "BitOr",
        py::Operator::BitXor => "BitXor",
        py::Operator::BitAnd => "BitAnd",
        py::Operator::FloorDiv => "FloorDiv",
    }
}
#[inline]
fn unaryop_name(op: py::UnaryOp) -> &'static str {
    match op {
        py::UnaryOp::Invert => "Invert",
        py::UnaryOp::Not => "Not",
        py::UnaryOp::UAdd => "UAdd",
        py::UnaryOp::USub => "USub",
    }
}
#[inline]
fn cmpop_name(op: py::CmpOp) -> &'static str {
    match op {
        py::CmpOp::Eq => "Eq",
        py::CmpOp::NotEq => "NotEq",
        py::CmpOp::Lt => "Lt",
        py::CmpOp::LtE => "LtE",
        py::CmpOp::Gt => "Gt",
        py::CmpOp::GtE => "GtE",
        py::CmpOp::Is => "Is",
        py::CmpOp::IsNot => "IsNot",
        py::CmpOp::In => "In",
        py::CmpOp::NotIn => "NotIn",
    }
}
pub fn parse(source: &str) -> Result<Node, ParseFailure> {
    let adapter = Adapter::new(source);
    let parser_span = crate::profile::span("ruff_parse");
    let parsed = ruff_python_parser::parse_module(source).map_err(|error| {
        let mut offset = error.location.start().to_usize();
        let mut message = parse_error_message(&error.error);
        // Ruff tokenizes a numeric prefix and adjacent identifier separately;
        // CPython reports the malformed number at its final decimal digit.
        if matches!(
            error.error,
            ruff_python_parser::ParseErrorType::SimpleStatementsOnSameLine
        ) && offset > 0
            && source.as_bytes()[offset - 1].is_ascii_digit()
            && source[offset..]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_')
        {
            offset -= 1;
            message = "invalid decimal literal".into();
        }
        let (line, column) = adapter.position(offset);
        ParseFailure {
            line,
            column,
            message,
        }
    })?;
    drop(parser_span);
    let _span = crate::profile::span("ast_adapter");
    // Keep only blanket suppressions. Ruff distinguishes comments from string contents.
    let mut ignores = Vec::new();
    if source.contains("ignore") {
        for token in parsed.tokens().iter().filter(|t| t.kind().is_comment()) {
            let text = source[token.range()][1..].trim_start();
            if let Some(tail) = text
                .strip_prefix("type:")
                .map(str::trim_start)
                .and_then(|v| v.strip_prefix("ignore"))
                && !tail.trim_start().starts_with('[')
                && !tail.starts_with(|c: char| c.is_alphanumeric() || c == '_')
            {
                ignores.push(adapter.node("TypeIgnore", token.range(), vec![]));
            }
        }
    }
    Ok(adapter.node(
        "Module",
        parsed.syntax().range,
        node_fields!({"body":adapter.stmts(&parsed.syntax().body),"type_ignores":ignores}),
    ))
}
pub fn parse_expression(source: &str) -> Option<Node> {
    let parsed = ruff_python_parser::parse_expression(source).ok()?;
    Some(Adapter::new_no_lines(source).expr(&parsed.syntax().body))
}
// Normalize common CPython diagnostics. More specialized Ruff lexer diagnostics
// intentionally retain their original detail rather than guessing CPython text.
fn parse_error_message(error: &ruff_python_parser::ParseErrorType) -> String {
    use ruff_python_parser::ParseErrorType::*;
    match error {
        OtherError(message) if message.starts_with("Expected ") => "invalid syntax".into(),
        UnexpectedIndentation => "unexpected indent".into(),
        NonDefaultParamAfterDefaultParam => {
            "parameter without a default follows parameter with a default".into()
        }
        PositionalAfterKeywordArgument => "positional argument follows keyword argument".into(),
        PositionalAfterKeywordUnpacking => {
            "positional argument follows keyword argument unpacking".into()
        }
        ExpectedExpression
        | ExpectedToken { .. }
        | EmptySlice
        | EmptyGlobalNames
        | EmptyNonlocalNames
        | EmptyDeleteTargets
        | EmptyImportNames
        | EmptyTypeParams
        | SimpleStatementsOnSameLine
        | SimpleAndCompoundStatementOnSameLine
        | UnexpectedExpressionToken
        | UnexpectedTokenAfterAsync(_) => "invalid syntax".into(),
        _ => error.to_string(),
    }
}
struct Adapter<'a> {
    source: &'a str,
    lines: Vec<usize>,
    next: Cell<usize>,
}
impl<'a> Adapter<'a> {
    fn new(source: &'a str) -> Self {
        let mut lines = vec![0];
        lines.extend(
            source
                .bytes()
                .enumerate()
                .filter_map(|(i, b)| (b == b'\n').then_some(i + 1)),
        );
        Self {
            source,
            lines,
            next: Cell::new(1),
        }
    }
    fn new_no_lines(source: &'a str) -> Self {
        Self {
            source,
            lines: Vec::new(),
            next: Cell::new(1),
        }
    }
    fn position(&self, offset: usize) -> (usize, usize) {
        if self.lines.is_empty() {
            return (1, offset);
        }
        let index = self.lines.partition_point(|p| *p <= offset) - 1;
        (index + 1, offset - self.lines[index])
    }
    fn node(&self, name: &'static str, range: TextRange, fields: Fields) -> Node {
        let (line, col) = self.position(range.start().to_usize());
        Node::Obj(Box::new(Obj {
            kind: name,
            id: self.next_id(),
            line: line as u32,
            col: col as u32,
            fields: fields.into_boxed_slice(),
        }))
    }
    fn next_id(&self) -> u32 {
        let id = self.next.get();
        self.next.set(id + 1);
        id as u32
    }
    // Markers keep a unique id because parent maps key every child by id.
    #[inline]
    fn tag_str(&self, kind: &'static str) -> Node {
        Node::Tag(kind, self.next_id())
    }
    fn opt(&self, e: Option<&py::Expr>) -> Node {
        e.map(|e| self.expr(e)).unwrap_or(Node::Null)
    }
    fn exprs(&self, e: &[py::Expr]) -> Vec<Node> {
        e.iter().map(|e| self.expr(e)).collect()
    }
    fn stmts(&self, s: &[py::Stmt]) -> Vec<Node> {
        s.iter().map(|s| self.stmt(s)).collect()
    }
    fn aliases(&self, a: &[py::Alias]) -> Vec<Node> {
        a.iter()
            .map(|a| {
                self.node(
                    "alias",
                    a.range,
                    node_fields!({"name":a.name.as_str(),"asname":a.asname.as_ref().map(|s|s.as_str())}),
                )
            })
            .collect()
    }
    fn keywords(&self, k: &[py::Keyword]) -> Vec<Node> {
        k.iter()
            .map(|k| {
                self.node(
                    "keyword",
                    k.range,
                    node_fields!({"arg":k.arg.as_ref().map(|s|s.as_str()),"value":self.expr(&k.value)}),
                )
            })
            .collect()
    }
    fn parameter(&self, p: &py::Parameter) -> Node {
        self.node(
            "arg",
            TextRange::new(p.name.range().start(), p.range.end()),
            node_fields!({"arg":p.name.as_str(),"annotation":self.opt(p.annotation.as_deref())}),
        )
    }
    fn parameters(&self, p: Option<&py::Parameters>) -> Node {
        let empty = py::Parameters::default();
        let p = p.unwrap_or(&empty);
        self.node("arguments",p.range,node_fields!({"posonlyargs":p.posonlyargs.iter().map(|a|self.parameter(&a.parameter)).collect::<Vec<_>>(),"args":p.args.iter().map(|a|self.parameter(&a.parameter)).collect::<Vec<_>>(),"vararg":p.vararg.as_deref().map(|a|self.parameter(a)),"kwonlyargs":p.kwonlyargs.iter().map(|a|self.parameter(&a.parameter)).collect::<Vec<_>>(),"kw_defaults":p.kwonlyargs.iter().map(|a|self.opt(a.default.as_deref())).collect::<Vec<_>>(),"kwarg":p.kwarg.as_deref().map(|a|self.parameter(a)),"defaults":p.posonlyargs.iter().chain(&p.args).filter_map(|a|a.default.as_deref()).map(|a|self.expr(a)).collect::<Vec<_>>()}))
    }
    fn types(&self, p: Option<&py::TypeParams>) -> Vec<Node> {
        p.map(|p|p.iter().map(|p|match p {
        py::TypeParam::TypeVar(p)=>self.node("TypeVar",p.range,node_fields!({"name":p.name.as_str(),"bound":self.opt(p.bound.as_deref()),"default_value":self.opt(p.default.as_deref())})),
        py::TypeParam::TypeVarTuple(p)=>self.node("TypeVarTuple",p.range,node_fields!({"name":p.name.as_str(),"default_value":self.opt(p.default.as_deref())})),
        py::TypeParam::ParamSpec(p)=>self.node("ParamSpec",p.range,node_fields!({"name":p.name.as_str(),"default_value":self.opt(p.default.as_deref())})),
    }).collect()).unwrap_or_default()
    }
    fn stmt(&self, s: &py::Stmt) -> Node {
        let (name, fields) = match s {
            py::Stmt::FunctionDef(n) => (
                if n.is_async {
                    "AsyncFunctionDef"
                } else {
                    "FunctionDef"
                },
                node_fields!({"name":n.name.as_str(),"args":self.parameters(Some(&n.parameters)),"body":self.stmts(&n.body),"decorator_list":n.decorator_list.iter().map(|d|self.expr(&d.expression)).collect::<Vec<_>>(),"returns":self.opt(n.returns.as_deref()),"type_params":self.types(n.type_params.as_deref())}),
            ),
            py::Stmt::ClassDef(n) => (
                "ClassDef",
                node_fields!({"name":n.name.as_str(),"bases":n.arguments.as_ref().map(|a|self.exprs(&a.args)).unwrap_or_default(),"keywords":n.arguments.as_ref().map(|a|self.keywords(&a.keywords)).unwrap_or_default(),"body":self.stmts(&n.body),"decorator_list":n.decorator_list.iter().map(|d|self.expr(&d.expression)).collect::<Vec<_>>(),"type_params":self.types(n.type_params.as_deref())}),
            ),
            py::Stmt::Return(n) => (
                "Return",
                node_fields!({"value":self.opt(n.value.as_deref())}),
            ),
            py::Stmt::Delete(n) => ("Delete", node_fields!({"targets":self.exprs(&n.targets)})),
            py::Stmt::TypeAlias(n) => (
                "TypeAlias",
                node_fields!({"name":self.expr(&n.name),"type_params":self.types(n.type_params.as_deref()),"value":self.expr(&n.value)}),
            ),
            py::Stmt::Assign(n) => (
                "Assign",
                node_fields!({"targets":self.exprs(&n.targets),"value":self.expr(&n.value)}),
            ),
            py::Stmt::AugAssign(n) => (
                "AugAssign",
                node_fields!({"target":self.expr(&n.target),"op":self.tag_str(op_name(n.op)),"value":self.expr(&n.value)}),
            ),
            py::Stmt::AnnAssign(n) => (
                "AnnAssign",
                node_fields!({"target":self.expr(&n.target),"annotation":self.expr(&n.annotation),"value":self.opt(n.value.as_deref()),"simple":usize::from(n.simple)}),
            ),
            py::Stmt::For(n) => (
                if n.is_async { "AsyncFor" } else { "For" },
                node_fields!({"target":self.expr(&n.target),"iter":self.expr(&n.iter),"body":self.stmts(&n.body),"orelse":self.stmts(&n.orelse)}),
            ),
            py::Stmt::While(n) => (
                "While",
                node_fields!({"test":self.expr(&n.test),"body":self.stmts(&n.body),"orelse":self.stmts(&n.orelse)}),
            ),
            py::Stmt::If(n) => {
                let mut orelse = vec![];
                for c in n.elif_else_clauses.iter().rev() {
                    if let Some(test) = &c.test {
                        orelse=vec![self.node("If",c.range,node_fields!({"test":self.expr(test),"body":self.stmts(&c.body),"orelse":orelse}))];
                    } else {
                        orelse = self.stmts(&c.body);
                    }
                }
                (
                    "If",
                    node_fields!({"test":self.expr(&n.test),"body":self.stmts(&n.body),"orelse":orelse}),
                )
            }
            py::Stmt::With(n) => (
                if n.is_async { "AsyncWith" } else { "With" },
                node_fields!({"items":n.items.iter().map(|i|self.node("withitem",i.range,node_fields!({"context_expr":self.expr(&i.context_expr),"optional_vars":self.opt(i.optional_vars.as_deref())}))).collect::<Vec<_>>(),"body":self.stmts(&n.body)}),
            ),
            py::Stmt::Match(n) => (
                "Match",
                node_fields!({"subject":self.expr(&n.subject),"cases":n.cases.iter().map(|c|self.node("match_case",c.range,node_fields!({"pattern":self.pattern(&c.pattern),"guard":self.opt(c.guard.as_deref()),"body":self.stmts(&c.body)}))).collect::<Vec<_>>()}),
            ),
            py::Stmt::Raise(n) => (
                "Raise",
                node_fields!({"exc":self.opt(n.exc.as_deref()),"cause":self.opt(n.cause.as_deref())}),
            ),
            py::Stmt::Try(n) => (
                if n.is_star { "TryStar" } else { "Try" },
                node_fields!({"body":self.stmts(&n.body),"handlers":n.handlers.iter().map(|h|{let py::ExceptHandler::ExceptHandler(h)=h;self.node("ExceptHandler",h.range,node_fields!({"type":self.opt(h.type_.as_deref()),"name":h.name.as_ref().map(|s|s.as_str()),"body":self.stmts(&h.body)}))}).collect::<Vec<_>>(),"orelse":self.stmts(&n.orelse),"finalbody":self.stmts(&n.finalbody)}),
            ),
            py::Stmt::Assert(n) => (
                "Assert",
                node_fields!({"test":self.expr(&n.test),"msg":self.opt(n.msg.as_deref())}),
            ),
            py::Stmt::Import(n) => ("Import", node_fields!({"names":self.aliases(&n.names)})),
            py::Stmt::ImportFrom(n) => (
                "ImportFrom",
                node_fields!({"module":n.module.as_ref().map(|s|s.as_str()),"names":self.aliases(&n.names),"level":n.level}),
            ),
            py::Stmt::Global(n) => (
                "Global",
                node_fields!({"names":n.names.iter().map(|s|s.as_str()).collect::<Vec<_>>()}),
            ),
            py::Stmt::Nonlocal(n) => (
                "Nonlocal",
                node_fields!({"names":n.names.iter().map(|s|s.as_str()).collect::<Vec<_>>()}),
            ),
            py::Stmt::Expr(n) => ("Expr", node_fields!({"value":self.expr(&n.value)})),
            py::Stmt::Pass(_) => ("Pass", node_fields!({})),
            py::Stmt::Break(_) => ("Break", node_fields!({})),
            py::Stmt::Continue(_) => ("Continue", node_fields!({})),
            py::Stmt::IpyEscapeCommand(_) => ("IpyEscapeCommand", node_fields!({})),
        };
        // Ruff includes decorators in declaration ranges; CPython starts at
        // the declaration keyword. Search only the prefix before the name.
        let range = match s {
            py::Stmt::FunctionDef(n) => self.declaration_range(
                s.range(),
                n.name.range().start(),
                if n.is_async { "async" } else { "def" },
            ),
            py::Stmt::ClassDef(n) => {
                self.declaration_range(s.range(), n.name.range().start(), "class")
            }
            _ => s.range(),
        };
        self.node(name, range, fields)
    }
    fn declaration_range(&self, range: TextRange, name: TextSize, keyword: &str) -> TextRange {
        let prefix = &self.source[range.start().to_usize()..name.to_usize()];
        let start = range.start() + TextSize::try_from(prefix.rfind(keyword).unwrap_or(0)).unwrap();
        TextRange::new(start, range.end())
    }
    fn generators(&self, g: &[py::Comprehension]) -> Vec<Node> {
        g.iter().map(|g|self.node("comprehension",g.range,node_fields!({"target":self.expr(&g.target),"iter":self.expr(&g.iter),"ifs":self.exprs(&g.ifs),"is_async":usize::from(g.is_async)}))).collect()
    }
    fn interpolated(&self, e: &py::InterpolatedStringElement) -> Node {
        match e {
        py::InterpolatedStringElement::Literal(n)=>self.node("Constant",n.range,node_fields!({"value":n.value.as_ref()})),
        py::InterpolatedStringElement::Interpolation(n)=>self.node("FormattedValue",n.range,node_fields!({"value":self.expr(&n.expression),"conversion":n.conversion as i32,"format_spec":n.format_spec.as_ref().map(|f|self.node("JoinedStr",TextRange::new(f.range.start() - TextSize::from(1), f.range.end()),node_fields!({"values":f.elements.iter().map(|e|self.interpolated(e)).collect::<Vec<_>>()})))})),
    }
    }
    fn set_range(&self, node: &mut Node, range: TextRange) {
        let (line, col) = self.position(range.start().to_usize());
        node.set_position(line, col);
    }
    fn fstring(&self, value: &py::FStringValue) -> Vec<Node> {
        let mut values = Vec::new();
        for part in value.iter() {
            match part {
                py::FStringPartRef::Literal(n) => {
                    values.push(self.node("Constant", n.range, node_fields!({"value":n.as_str()})))
                }
                py::FStringPartRef::FString(n) => {
                    for element in &n.elements {
                        if let py::InterpolatedStringElement::Interpolation(interpolation) = element
                            && let Some(debug) = &interpolation.debug_text
                        {
                            let start = interpolation.range.start() + TextSize::from(1);
                            values.push(self.node(
                                "Constant",
                                TextRange::new(
                                    start,
                                    start + TextSize::try_from(debug.as_str().len()).unwrap(),
                                ),
                                node_fields!({"value":debug.as_str()}),
                            ));
                        }
                        values.push(self.interpolated(element));
                    }
                }
            }
        }
        let mut merged: Vec<Node> = Vec::new();
        for node in values {
            if kind(&node) == "Constant"
                && let Some(last) = merged.last_mut()
                && kind(last) == "Constant"
            {
                let merged = format!("{}{}", s(last, "value"), s(&node, "value"));
                last.set("value", merged.into());
            } else {
                merged.push(node)
            }
        }
        merged
    }
    fn expr(&self, e: &py::Expr) -> Node {
        let (name, fields) = match e {
            py::Expr::BoolOp(n) => (
                "BoolOp",
                node_fields!({"op":self.tag_str(boolop_name(n.op)),"values":self.exprs(&n.values)}),
            ),
            py::Expr::Named(n) => (
                "NamedExpr",
                node_fields!({"target":self.expr(&n.target),"value":self.expr(&n.value)}),
            ),
            py::Expr::BinOp(n) => (
                "BinOp",
                node_fields!({"left":self.expr(&n.left),"op":self.tag_str(op_name(n.op)),"right":self.expr(&n.right)}),
            ),
            py::Expr::UnaryOp(n) => (
                "UnaryOp",
                node_fields!({"op":self.tag_str(unaryop_name(n.op)),"operand":self.expr(&n.operand)}),
            ),
            py::Expr::Lambda(n) => (
                "Lambda",
                node_fields!({"args":self.parameters(n.parameters.as_deref()),"body":self.expr(&n.body)}),
            ),
            py::Expr::If(n) => (
                "IfExp",
                node_fields!({"test":self.expr(&n.test),"body":self.expr(&n.body),"orelse":self.expr(&n.orelse)}),
            ),
            py::Expr::Dict(n) => (
                "Dict",
                node_fields!({"keys":n.items.iter().map(|i|self.opt(i.key.as_ref())).collect::<Vec<_>>(),"values":n.items.iter().map(|i|self.expr(&i.value)).collect::<Vec<_>>()}),
            ),
            py::Expr::Set(n) => ("Set", node_fields!({"elts":self.exprs(&n.elts)})),
            py::Expr::ListComp(n) => (
                "ListComp",
                node_fields!({"elt":self.expr(&n.elt),"generators":self.generators(&n.generators)}),
            ),
            py::Expr::SetComp(n) => (
                "SetComp",
                node_fields!({"elt":self.expr(&n.elt),"generators":self.generators(&n.generators)}),
            ),
            py::Expr::DictComp(n) => (
                "DictComp",
                node_fields!({"key":self.opt(n.key.as_deref()),"value":self.expr(&n.value),"generators":self.generators(&n.generators)}),
            ),
            py::Expr::Generator(n) => (
                "GeneratorExp",
                node_fields!({"elt":self.expr(&n.elt),"generators":self.generators(&n.generators)}),
            ),
            py::Expr::Await(n) => ("Await", node_fields!({"value":self.expr(&n.value)})),
            py::Expr::Yield(n) => (
                "Yield",
                node_fields!({"value":self.opt(n.value.as_deref())}),
            ),
            py::Expr::YieldFrom(n) => ("YieldFrom", node_fields!({"value":self.expr(&n.value)})),
            py::Expr::Compare(n) => (
                "Compare",
                node_fields!({"left":self.expr(&n.operands[0]),"ops":n.ops.iter().map(|op|self.tag_str(cmpop_name(*op))).collect::<Vec<_>>(),"comparators":self.exprs(&n.operands[1..])}),
            ),
            py::Expr::Call(n) => (
                "Call",
                node_fields!({"func":self.expr(&n.func),"args":n.arguments.args.iter().map(|arg|{let mut node=self.expr(arg);if matches!(arg,py::Expr::Generator(g) if !g.parenthesized){self.set_range(&mut node,n.arguments.range);}node}).collect::<Vec<_>>(),"keywords":self.keywords(&n.arguments.keywords)}),
            ),
            py::Expr::FString(n) => ("JoinedStr", node_fields!({"values":self.fstring(&n.value)})),
            py::Expr::TString(n) => (
                "TemplateStr",
                node_fields!({"values":n.value.elements().map(|e|self.interpolated(e)).collect::<Vec<_>>()}),
            ),
            py::Expr::StringLiteral(n) => ("Constant", node_fields!({"value":n.value.to_str()})),
            py::Expr::BytesLiteral(_) => ("Constant", node_fields!({"value":Node::Bytes})),
            py::Expr::NumberLiteral(n) => {
                let value = match &n.value {
                    py::Number::Int(i) => i
                        .as_i64()
                        .map(Node::Int)
                        .unwrap_or_else(|| Node::BigInt(i.to_string().into())),
                    py::Number::Float(f) => Node::from(*f),
                    py::Number::Complex { real, imag } => Node::Complex(Box::new([*real, *imag])),
                };
                ("Constant", node_fields!({"value":value}))
            }
            py::Expr::BooleanLiteral(n) => ("Constant", node_fields!({"value":n.value})),
            py::Expr::NoneLiteral(_) => ("Constant", node_fields!({"value":Node::Null})),
            py::Expr::EllipsisLiteral(_) => ("Constant", node_fields!({"value":Node::Ellipsis})),
            py::Expr::Attribute(n) => (
                "Attribute",
                node_fields!({"value":self.expr(&n.value),"attr":n.attr.as_str(),"ctx":self.tag_str(ctx_name(n.ctx))}),
            ),
            py::Expr::Subscript(n) => (
                "Subscript",
                node_fields!({"value":self.expr(&n.value),"slice":self.expr(&n.slice),"ctx":self.tag_str(ctx_name(n.ctx))}),
            ),
            py::Expr::Starred(n) => (
                "Starred",
                node_fields!({"value":self.expr(&n.value),"ctx":self.tag_str(ctx_name(n.ctx))}),
            ),
            py::Expr::Name(n) => (
                "Name",
                node_fields!({"id":n.id.as_str(),"ctx":self.tag_str(ctx_name(n.ctx))}),
            ),
            py::Expr::List(n) => (
                "List",
                node_fields!({"elts":self.exprs(&n.elts),"ctx":self.tag_str(ctx_name(n.ctx))}),
            ),
            py::Expr::Tuple(n) => (
                "Tuple",
                node_fields!({"elts":self.exprs(&n.elts),"ctx":self.tag_str(ctx_name(n.ctx))}),
            ),
            py::Expr::Slice(n) => (
                "Slice",
                node_fields!({"lower":self.opt(n.lower.as_deref()),"upper":self.opt(n.upper.as_deref()),"step":self.opt(n.step.as_deref())}),
            ),
            py::Expr::IpyEscapeCommand(_) => ("IpyEscapeCommand", node_fields!({})),
        };
        self.node(name, e.range(), fields)
    }
    fn pattern(&self, p: &py::Pattern) -> Node {
        let (name, fields) = match p {
            py::Pattern::MatchValue(n) => {
                ("MatchValue", node_fields!({"value":self.expr(&n.value)}))
            }
            py::Pattern::MatchSingleton(n) => (
                "MatchSingleton",
                node_fields!({"value":match n.value {py::Singleton::None=>Node::Null,py::Singleton::True=>Node::Bool(true),py::Singleton::False=>Node::Bool(false)}}),
            ),
            py::Pattern::MatchSequence(n) => (
                "MatchSequence",
                node_fields!({"patterns":n.patterns.iter().map(|p|self.pattern(p)).collect::<Vec<_>>()}),
            ),
            py::Pattern::MatchMapping(n) => (
                "MatchMapping",
                node_fields!({"keys":self.exprs(&n.keys),"patterns":n.patterns.iter().map(|p|self.pattern(p)).collect::<Vec<_>>(),"rest":n.rest.as_ref().map(|s|s.as_str())}),
            ),
            py::Pattern::MatchClass(n) => (
                "MatchClass",
                node_fields!({"cls":self.expr(&n.cls),"patterns":n.arguments.patterns.iter().map(|p|self.pattern(p)).collect::<Vec<_>>(),"kwd_attrs":n.arguments.keywords.iter().map(|k|k.attr.as_str()).collect::<Vec<_>>(),"kwd_patterns":n.arguments.keywords.iter().map(|k|self.pattern(&k.pattern)).collect::<Vec<_>>()}),
            ),
            py::Pattern::MatchStar(n) => (
                "MatchStar",
                node_fields!({"name":n.name.as_ref().map(|s|s.as_str())}),
            ),
            py::Pattern::MatchAs(n) => (
                "MatchAs",
                node_fields!({"pattern":n.pattern.as_ref().map(|p|self.pattern(p)),"name":n.name.as_ref().map(|s|s.as_str())}),
            ),
            py::Pattern::MatchOr(n) => (
                "MatchOr",
                node_fields!({"patterns":n.patterns.iter().map(|p|self.pattern(p)).collect::<Vec<_>>()}),
            ),
        };
        self.node(name, p.range(), fields)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn locations_use_utf8_bytes_and_generator_parentheses() {
        let tree = parse("é = consume(x for x in values)\n").unwrap();
        let nodes = walk(&tree);
        let call = nodes.iter().find(|n| kind(n) == "Call").unwrap();
        assert_eq!(call.position().unwrap().1, 5);
        let generator = nodes.iter().find(|n| kind(n) == "GeneratorExp").unwrap();
        assert_eq!(generator.position().unwrap().1, 12);
        let ids: std::collections::BTreeSet<_> = nodes.iter().map(|n| id(n)).collect();
        assert_eq!(ids.len(), nodes.len());
    }
    #[test]
    fn fstrings_merge_literals_and_keep_nested_expressions() {
        let tree = parse("value = 'before' f'a{clock.now():03}' 'after'\n").unwrap();
        let value = child(&items(&tree, "body")[0], "value");
        assert_eq!(s(&items(value, "values")[0], "value"), "beforea");
        assert_eq!(s(&items(value, "values")[2], "value"), "after");
        assert_eq!(walk(value).iter().filter(|n| kind(n) == "Call").count(), 1);
    }
    #[test]
    fn declarations_and_variadics_exclude_decorators_and_stars() {
        let tree=parse("@decorate\nclass  C:\n    @decorate\n    async def f(*args: int, **kwargs: str): pass\n").unwrap();
        let class = &items(&tree, "body")[0];
        assert_eq!(class.position().unwrap().0, 2);
        assert_eq!(class.position().unwrap().1, 0);
        let function = &items(class, "body")[0];
        assert_eq!(function.position().unwrap().0, 4);
        assert_eq!(function.position().unwrap().1, 4);
        let args = child(function, "args");
        assert_eq!(child(args, "vararg").position().unwrap().1, 17);
        assert_eq!(child(args, "kwarg").position().unwrap().1, 30);
    }
    #[test]
    fn malformed_decimal_literal_matches_cpython() {
        for (source, column) in [
            ("1syntax_error", 0),
            ("123abc", 2),
            ("x = 12abc", 5),
            ("1.2abc", 2),
        ] {
            let error = parse(source).unwrap_err();
            assert_eq!(
                (error.line, error.column, error.message.as_str()),
                (1, column, "invalid decimal literal")
            );
        }
        let error = parse("\n\n1syntax_error  # NOQA\n").unwrap_err();
        assert_eq!((error.line, error.column), (3, 0));
    }
    #[test]
    fn syntax_error_uses_zero_based_column() {
        let error = parse("def broken(:\n").unwrap_err();
        assert_eq!(
            (error.line, error.column, error.message.as_str()),
            (1, 11, "invalid syntax")
        );
    }
    #[test]
    fn type_ignore_requires_word_boundary() {
        let tree = parse(
            "a = 1  # type: ignore_me\nb = 2  # type: ignore2\nc = 3  # type: ignore\nd = 4  # type: ignore[arg-type]\n",
        )
        .unwrap();
        let ignores = items(&tree, "type_ignores");
        assert_eq!(ignores.len(), 1);
        assert_eq!(ignores[0].position().unwrap().0, 3);
    }
}
