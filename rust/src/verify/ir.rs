//! Explicit typed IR for lowering a pure Python subset to Dafny.

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SourceLoc {
    pub path: String,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CallbackDomain {
    // An annotation alone does not establish that the callback is total.
    Unknown,
    // Only introduced by binding a statically resolved workspace function.
    // Dafny checks conversion to a total arrow at the call site.
    Checked,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    Unit,
    Int,
    Real,
    Bool,
    Str,
    Bytes,
    Uuid,
    Date,
    DateTime,
    Time,
    TimeDelta,
    Option(Box<Type>),
    Result(Box<Type>, Box<Type>),
    Seq(Box<Type>),
    Set(Box<Type>),
    Map(Box<Type>, Box<Type>),
    Tuple(Vec<Type>),
    Callable {
        params: Vec<Type>,
        result: Box<Type>,
        domain: CallbackDomain,
    },
    Enum(String),
    Dataclass(String),
    Union(String),
    Opaque(String),
    /// Placeholder for an unconstrained `None` literal before coercion.
    NoneOnly,
}

impl Type {
    pub fn dafny_name(&self) -> String {
        match self {
            Type::Unit => "Unit".into(),
            Type::Int => "int".into(),
            Type::Real => "real".into(),
            Type::Bool => "bool".into(),
            Type::Str => "string".into(),
            Type::Bytes => "Bytes".into(),
            Type::Uuid => "UUID".into(),
            Type::Date => "Date".into(),
            Type::DateTime => "DateTime".into(),
            Type::Time => "Time".into(),
            Type::TimeDelta => "TimeDelta".into(),
            Type::Option(inner) => format!("Option<{}>", inner.dafny_name()),
            Type::Result(ok, err) => format!("Result<{}, {}>", ok.dafny_name(), err.dafny_name()),
            Type::Seq(inner) => format!("seq<{}>", inner.dafny_name()),
            Type::Set(inner) => format!("set<{}>", inner.dafny_name()),
            Type::Map(k, v) => format!("map<{}, {}>", k.dafny_name(), v.dafny_name()),
            Type::Callable {
                params,
                result,
                domain,
            } => {
                let args: Vec<_> = params.iter().map(Type::dafny_name).collect();
                let arrow = match domain {
                    CallbackDomain::Unknown => "-->",
                    CallbackDomain::Checked => "->",
                };
                format!("(({}) {arrow} {})", args.join(", "), result.dafny_name())
            }
            Type::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(Type::dafny_name).collect();
                format!("({})", parts.join(", "))
            }
            Type::Enum(name) | Type::Dataclass(name) | Type::Union(name) | Type::Opaque(name) => {
                name.clone()
            }
            Type::NoneOnly => "Option<int>".into(),
        }
    }

    /// Short identifier-safe name for composing union type & constructor names.
    pub fn union_member_name(&self) -> String {
        match self {
            Type::Unit => "Unit".into(),
            Type::Int => "Int".into(),
            Type::Real => "Real".into(),
            Type::Bool => "Bool".into(),
            Type::Str => "Str".into(),
            Type::Bytes => "Bytes".into(),
            Type::Uuid => "UUID".into(),
            Type::Date => "Date".into(),
            Type::DateTime => "DateTime".into(),
            Type::Time => "Time".into(),
            Type::TimeDelta => "TimeDelta".into(),
            Type::Option(inner) => format!("Option_{}", inner.union_member_name()),
            Type::Result(ok, err) => format!(
                "Result_{}_{}",
                ok.union_member_name(),
                err.union_member_name()
            ),
            Type::Seq(inner) => format!("Seq_{}", inner.union_member_name()),
            Type::Set(inner) => format!("Set_{}", inner.union_member_name()),
            Type::Map(k, v) => format!("Map_{}_{}", k.union_member_name(), v.union_member_name()),
            Type::Callable { params, result, .. } => {
                let args: Vec<_> = params.iter().map(Type::union_member_name).collect();
                format!(
                    "Callable_{}_To_{}",
                    args.join("_"),
                    result.union_member_name()
                )
            }
            Type::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(Type::union_member_name).collect();
                format!("Tuple_{}", parts.join("_"))
            }
            Type::Enum(name) | Type::Dataclass(name) | Type::Union(name) | Type::Opaque(name) => {
                name.clone()
            }
            Type::NoneOnly => "None".into(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PreludeNeeds {
    pub python_proof: bool,
    pub sort_by: bool,
    pub sort_ints: bool,
    pub range: bool,
    pub sha256_hex: bool,
    pub split_all: bool,
    pub str_search: bool,
    pub str_count: bool,
    pub sequence_search: bool,
    pub split_words: bool,
    pub slice_seq: bool,
    pub normalization: std::collections::BTreeSet<&'static str>,
    pub ascii: bool,
    pub char_at: bool,
    pub ord: bool,
    pub utf16_bytes: bool,
    pub freeze_object: bool,
    pub split_lines: bool,
    pub escape_html: bool,
    pub patterns: std::collections::BTreeSet<&'static str>,
    pub unicode_predicates: std::collections::BTreeSet<&'static str>,
    pub unit: bool,
    pub option: bool,
    pub result: bool,
    pub uuid: bool,
    pub bytes: bool,
    pub date: bool,
    pub datetime: bool,
    pub tzinfo_presence: bool,
    pub time: bool,
    pub timedelta: bool,
    pub time_unit_us: bool,
    pub opaque_types: Vec<String>,
    pub object_records: std::collections::BTreeSet<String>,
    pub weekday: bool,
    pub utc_day: bool,
    pub date_of: bool,
    pub format_date_iso: bool,
    pub date_max: bool,
    pub uuid_hex: bool,
    pub uuid_to_str: bool,
    pub uuid5: bool,
    pub parse_uuid: bool,
    pub uuid_ns_url: bool,
    pub uuid_ns_dns: bool,
    pub uuid_ns_oid: bool,
    pub uuid_ns_x500: bool,
    pub int_to_str: bool,
    pub real_to_str: bool,
    pub starts_with: bool,
    pub ends_with: bool,
    pub contains_str: bool,
    pub replace_str: bool,
    pub strip: bool,
    pub rstrip: bool,
    pub lstrip: bool,
    pub split_first: bool,
    pub rsplit_first: bool,
    pub rpartition: bool,
    pub isalnum: bool,
    pub collapse_whitespace: bool,
    pub slice_prefix: bool,
    pub slice_suffix: bool,
    pub slice_range: bool,
    pub join_str: bool,
    pub strip_casefold: bool,
    pub casefold: bool,
    pub lower_str: bool,
    pub upper_str: bool,
    pub str_or_none: bool,
    pub is_empty_or_none: bool,
    pub py_truthy: bool,
    pub min_int: bool,
    pub max_int: bool,
    pub min_real: bool,
    pub max_real: bool,
    pub py_floor_div: bool,
    pub py_int_from_real: bool,
    pub math_ceil: bool,
    pub pow_int: bool,
    pub map_keys_seq: bool,
    pub set_to_seq: bool,
    pub seq_to_set: bool,
    pub flatten_set: bool,
    pub seq_reversed: bool,
    pub dedupe_seq: bool,
    pub str_lt: bool,
    pub uuid_lt: bool,
}

impl PreludeNeeds {
    pub fn record_opaque(&mut self, name: &str) {
        if !self.opaque_types.iter().any(|n| n == name) {
            self.opaque_types.push(name.to_string());
        }
    }

    pub fn record_type(&mut self, ty: &Type) {
        match ty {
            Type::Unit => self.unit = true,
            Type::Uuid => self.uuid = true,
            Type::Bytes => self.bytes = true,
            Type::Date => self.date = true,
            Type::DateTime => self.datetime = true,
            Type::Time => self.time = true,
            Type::TimeDelta => self.timedelta = true,
            Type::Opaque(name) => self.record_opaque(name),
            Type::Option(inner) => {
                self.option = true;
                self.record_type(inner);
            }
            Type::Result(ok, err) => {
                self.result = true;
                self.record_type(ok);
                self.record_type(err);
            }
            Type::NoneOnly => {
                self.option = true;
            }
            Type::Seq(inner) | Type::Set(inner) => self.record_type(inner),
            Type::Map(k, v) => {
                self.record_type(k);
                self.record_type(v);
            }
            Type::Callable { params, result, .. } => {
                for param in params {
                    self.record_type(param);
                }
                self.record_type(result);
            }
            Type::Tuple(elems) => {
                for e in elems {
                    self.record_type(e);
                }
            }
            Type::Int
            | Type::Real
            | Type::Bool
            | Type::Str
            | Type::Enum(_)
            | Type::Dataclass(_)
            | Type::Union(_) => {}
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EnumKind {
    #[default]
    Plain,
    Str,
    Int,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDecl {
    pub name: String,
    pub kind: EnumKind,
    pub members: Vec<(String, String)>,
    pub emit_value_fn: bool,
    pub emit_parse_fn: bool,
    pub methods: Vec<FunctionDecl>,
    pub loc: Option<SourceLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataclassField {
    pub name: String,
    pub py_name: String,
    pub ty: Type,
    pub default: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataclassDecl {
    pub name: String,
    pub fields: Vec<DataclassField>,
    pub methods: Vec<FunctionDecl>,
    pub loc: Option<SourceLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnionVariant {
    pub ctor_name: String,
    pub fields: Vec<DataclassField>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnionDecl {
    pub name: String,
    pub merged_dataclasses: bool,
    pub variants: Vec<UnionVariant>,
    pub methods: Vec<FunctionDecl>,
    pub loc: Option<SourceLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDecl {
    pub name: String,
    pub ty: Type,
    pub value: Expr,
    pub loc: Option<SourceLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub py_name: String,
    pub ty: Type,
    pub default: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FnBody {
    Expr(Expr),
    Stmts(Vec<Stmt>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Type,
    pub requires: Vec<String>,
    pub requires_locs: Vec<Option<SourceLoc>>,
    pub ensures: Vec<String>,
    pub ensures_locs: Vec<Option<SourceLoc>>,
    pub decreases: Vec<String>,
    pub decreases_locs: Vec<Option<SourceLoc>>,
    pub assume_pure: bool,
    pub is_method: bool,
    pub is_static: bool,
    pub body: Option<FnBody>,
    pub loc: Option<SourceLoc>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatchPattern {
    Ctor(String),
    CtorBind(String, String),
    Wildcard,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    VarDecl {
        var: String,
        ty: Option<Type>,
        val: Expr,
    },
    VarDeclUninit {
        var: String,
        ty: Type,
    },
    TupleUnpackDecl {
        vars: Vec<String>,
        val: Expr,
    },
    Assign {
        var: String,
        val: Expr,
    },
    MethodCallAssign {
        var: String,
        declare: bool,
        receiver: Option<Box<Expr>>,
        callee: String,
        args: Vec<Expr>,
    },
    MethodCallUnpack {
        /// `(dafny_var_name, should_declare)`
        vars: Vec<(String, bool)>,
        receiver: Option<Box<Expr>>,
        callee: String,
        args: Vec<Expr>,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<(MatchPattern, Vec<Stmt>)>,
    },
    While {
        cond: Expr,
        invariants: Vec<String>,
        invariant_locs: Vec<Option<SourceLoc>>,
        decreases: Vec<String>,
        decreases_locs: Vec<Option<SourceLoc>>,
        body: Vec<Stmt>,
    },
    Assert(String),
    Located(SourceLoc, Box<Stmt>),
    Break,
    Return(Expr),
    ReturnMethodCall {
        receiver: Option<Box<Expr>>,
        callee: String,
        args: Vec<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimeDeltaArg {
    pub expr: Box<Expr>,
    pub is_real: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Implies,
    And,
    Or,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    NotIn,
    Add,
    Sub,
    Mul,
    Div,
    SetUnion,
    SetDiff,
    SetInter,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    UnitLit,
    IntLit(i64),
    RealLit(String),
    BoolLit(bool),
    StrLit(String),
    NoneLit,
    Some(Box<Expr>),
    Ok(Box<Expr>),
    Err(Box<Expr>),
    Var(String),
    This,
    EnumLit {
        enum_name: String,
        member: String,
    },
    EnumValue {
        enum_name: String,
        expr: Box<Expr>,
    },
    EnumParse {
        enum_name: String,
        expr: Box<Expr>,
    },
    DataclassCtor {
        type_name: String,
        qualified: bool,
        args: Vec<Expr>,
    },
    UnionWrap {
        union_name: String,
        ctor_name: String,
        qualified: bool,
        args: Vec<Expr>,
    },
    UnionVariantTest {
        target: Box<Expr>,
        union_name: String,
        ctor_name: String,
    },
    UnionUnwrap {
        target: Box<Expr>,
        union_name: String,
        ctor_name: String,
        field_name: String,
        is_merged: bool,
    },
    FieldAccess {
        target: Box<Expr>,
        field: String,
    },
    MethodCall {
        target: Box<Expr>,
        method: String,
        args: Vec<Expr>,
    },
    TupleLit(Vec<Expr>),
    TupleIndex {
        target: Box<Expr>,
        index: usize,
    },
    Index {
        target: Box<Expr>,
        index: Box<Expr>,
    },
    Slice {
        target: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
    },
    OptionIsNone(Box<Expr>),
    OptionIsSome(Box<Expr>),
    OptionValue(Box<Expr>),
    OptionOrElse {
        opt: Box<Expr>,
        fallback: Box<Expr>,
        empty_str_is_falsy: bool,
    },
    StrOrNone(Box<Expr>),
    IsEmptyOrNone(Box<Expr>),
    PyTruthy(Box<Expr>),
    UnaryOp {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    BinOp {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    IntToReal(Box<Expr>),
    FloorDiv {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    IntFromReal(Box<Expr>),
    MathCeil(Box<Expr>),
    MinInt(Box<Expr>, Box<Expr>),
    MaxInt(Box<Expr>, Box<Expr>),
    MinReal(Box<Expr>, Box<Expr>),
    MaxReal(Box<Expr>, Box<Expr>),
    SetLit(Vec<Expr>),
    SeqLit(Vec<Expr>),
    MapLit(Vec<(Expr, Expr)>),
    /// A local empty dictionary with explicit Python key and value types.
    EmptyMap {
        key: Type,
        value: Type,
    },
    MapGet {
        map: Box<Expr>,
        key: Box<Expr>,
    },
    MapUpdate {
        map: Box<Expr>,
        key: Box<Expr>,
        val: Box<Expr>,
    },
    SeqUpdate {
        seq: Box<Expr>,
        index: Box<Expr>,
        val: Box<Expr>,
    },
    MapKeys(Box<Expr>),
    MapComp {
        var: String,
        map: Box<Expr>,
        cond: Option<Box<Expr>>,
        val: Box<Expr>,
    },
    SetComp {
        var: String,
        iter: Box<Expr>,
        cond: Option<Box<Expr>>,
        elt: Box<Expr>,
    },
    SeqMap {
        idx_var: String,
        len: Box<Expr>,
        body: Box<Expr>,
    },
    Exists {
        var: String,
        iter: Box<Expr>,
        is_seq: bool,
        body: Box<Expr>,
    },
    Forall {
        var: String,
        iter: Box<Expr>,
        is_seq: bool,
        body: Box<Expr>,
    },
    Call {
        callee: String,
        args: Vec<Expr>,
    },
    StartsWith {
        s: Box<Expr>,
        prefix: Box<Expr>,
    },
    EndsWith {
        s: Box<Expr>,
        suffix: Box<Expr>,
    },
    ContainsStr {
        s: Box<Expr>,
        sub: Box<Expr>,
    },
    ReplaceStr {
        s: Box<Expr>,
        old: Box<Expr>,
        new_s: Box<Expr>,
    },
    MapKeysSeq(Box<Expr>),
    SetToSeq(Box<Expr>),
    SeqToSet(Box<Expr>),
    SeqReversed(Box<Expr>),
    DedupeSeq(Box<Expr>),
    StrLt(Box<Expr>, Box<Expr>),
    UuidLt(Box<Expr>, Box<Expr>),
    TimeCtor {
        hour: Option<Box<Expr>>,
        minute: Option<Box<Expr>>,
        second: Option<Box<Expr>>,
        microsecond: Option<Box<Expr>>,
    },
    DateTimeCombine {
        date: Box<Expr>,
        time: Box<Expr>,
    },
    Strip(Box<Expr>),
    Rstrip {
        s: Box<Expr>,
        chars: Box<Expr>,
    },
    Lstrip {
        s: Box<Expr>,
        chars: Box<Expr>,
    },
    SplitFirst {
        s: Box<Expr>,
        sep: Box<Expr>,
    },
    RsplitFirst {
        s: Box<Expr>,
        sep: Box<Expr>,
    },
    Rpartition {
        s: Box<Expr>,
        sep: Box<Expr>,
    },
    IsAlnum(Box<Expr>),
    CollapseWhitespace(Box<Expr>),
    SlicePrefix {
        s: Box<Expr>,
        n: Box<Expr>,
    },
    SliceSuffix {
        s: Box<Expr>,
        n: Box<Expr>,
    },
    SliceRange {
        s: Box<Expr>,
        lo: Box<Expr>,
        hi: Box<Expr>,
    },
    JoinStr {
        sep: Box<Expr>,
        xs: Box<Expr>,
    },
    StripCasefold(Box<Expr>),
    Casefold(Box<Expr>),
    Lower(Box<Expr>),
    Upper(Box<Expr>),
    PowInt {
        base: Box<Expr>,
        exp: Box<Expr>,
    },
    DatatypeUpdate {
        target: Box<Expr>,
        updates: Vec<(String, Expr)>,
    },
    TimeDeltaCtor {
        weeks: Option<TimeDeltaArg>,
        days: Option<TimeDeltaArg>,
        hours: Option<TimeDeltaArg>,
        minutes: Option<TimeDeltaArg>,
        seconds: Option<TimeDeltaArg>,
        milliseconds: Option<TimeDeltaArg>,
        microseconds: Option<TimeDeltaArg>,
    },
    DateTimeTimestamp(Box<Expr>),
    TimeDeltaTotalSeconds(Box<Expr>),
    TimeDeltaDays(Box<Expr>),
    Weekday(Box<Expr>),
    DateOf(Box<Expr>),
    FormatDateIso(Box<Expr>),
    DateMax,
    UuidHex(Box<Expr>),
    UuidToString(Box<Expr>),
    ParseUuid(Box<Expr>),
    UuidNamespace(String),
    Uuid5 {
        ns: Box<Expr>,
        name: Box<Expr>,
    },
    IntToString(Box<Expr>),
    RealToString(Box<Expr>),
    Len(Box<Expr>),
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<(MatchPattern, Expr)>,
    },
    Let {
        var: String,
        val: Box<Expr>,
        body: Box<Expr>,
    },
    Assert {
        expr: String,
        body: Box<Expr>,
        loc: Option<SourceLoc>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleIr {
    pub module_name: String,
    pub source_rel_path: String,
    pub prelude: PreludeNeeds,
    pub enums: Vec<EnumDecl>,
    pub dataclasses: Vec<DataclassDecl>,
    pub unions: Vec<UnionDecl>,
    pub constants: Vec<ConstDecl>,
    pub functions: Vec<FunctionDecl>,
    pub spec_decls: Vec<String>,
    pub spec_locs: Vec<Option<SourceLoc>>,
}

/// Sanitize a Python identifier into a legal Dafny identifier while preserving snake_case.
/// - Leading underscores are illegal in Dafny declarations, so `_foo` becomes `py_foo`.
/// - Dafny reserved words (including `result`, which binds the return value) gain a trailing `_`.
pub fn sanitize_ident(name: &str) -> String {
    if name.starts_with('_') {
        format!("py{name}")
    } else if is_dafny_reserved(name) {
        format!("{name}_")
    } else {
        name.to_string()
    }
}

pub fn is_dafny_reserved(name: &str) -> bool {
    matches!(
        name,
        "abstract"
            | "allocated"
            | "as"
            | "assert"
            | "assume"
            | "bool"
            | "break"
            | "by"
            | "calc"
            | "case"
            | "char"
            | "class"
            | "codatatype"
            | "const"
            | "constructor"
            | "continue"
            | "datatype"
            | "decreases"
            | "else"
            | "ensures"
            | "exists"
            | "expect"
            | "export"
            | "extends"
            | "false"
            | "for"
            | "forall"
            | "fresh"
            | "function"
            | "ghost"
            | "if"
            | "imap"
            | "import"
            | "in"
            | "include"
            | "inductive"
            | "int"
            | "invariant"
            | "is"
            | "iset"
            | "iterator"
            | "label"
            | "least"
            | "lemma"
            | "map"
            | "match"
            | "method"
            | "modifies"
            | "modify"
            | "module"
            | "multiset"
            | "nameonly"
            | "nat"
            | "new"
            | "newtype"
            | "null"
            | "object"
            | "old"
            | "opaque"
            | "opened"
            | "ord"
            | "predicate"
            | "print"
            | "provides"
            | "reads"
            | "real"
            | "refines"
            | "requires"
            | "result"
            | "return"
            | "returns"
            | "reveal"
            | "reveals"
            | "seq"
            | "set"
            | "static"
            | "string"
            | "then"
            | "this"
            | "trait"
            | "true"
            | "twostate"
            | "type"
            | "unchanged"
            | "var"
            | "while"
            | "witness"
            | "yield"
            | "yields"
    )
}

/// Convert a PascalCase type name to snake_case for deterministic union destructor names.
/// Examples: `TaskTransition` -> `task_transition`, `UUID` -> `uuid`, `Int` -> `int_`.
pub fn to_snake_case_ident(name: &str) -> String {
    sanitize_ident(&snake_case(name))
}

pub(super) fn snake_case(name: &str) -> String {
    let chars: Vec<char> = name.chars().collect();
    let mut out = String::with_capacity(name.len() + 4);
    for (i, &c) in chars.iter().enumerate() {
        if c.is_ascii_uppercase() {
            if i > 0 {
                let prev = chars[i - 1];
                let next_is_lower = chars.get(i + 1).is_some_and(|n| n.is_ascii_lowercase());
                if prev.is_ascii_lowercase()
                    || prev.is_ascii_digit()
                    || (prev.is_ascii_uppercase() && next_is_lower)
                {
                    out.push('_');
                }
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

/// Convert a relative module path without extension (e.g. `coverwatch/logic/tasks/lifecycle`)
/// into a deterministic, collision-free Dafny module name (`Coverwatch_Logic_Tasks_Lifecycle`).
/// Sanitizes non-identifier characters (`-`, `.`, spaces, etc.) cleanly.
pub fn dafny_module_name(rel_module_no_ext: &str) -> String {
    let parts: Vec<String> = rel_module_no_ext
        .split(['/', '\\', '.'])
        .filter(|s| !s.is_empty())
        .map(|seg| {
            seg.split(|c: char| !c.is_ascii_alphanumeric())
                .filter(|w| !w.is_empty())
                .map(|w| {
                    let mut cs = w.chars();
                    match cs.next() {
                        Some(first) => format!("{}{}", first.to_ascii_uppercase(), cs.as_str()),
                        None => String::new(),
                    }
                })
                .collect::<String>()
        })
        .filter(|s| !s.is_empty())
        .collect();
    if parts.is_empty() {
        "VerifiedModule".into()
    } else {
        let mut joined = parts.join("_");
        if joined.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            joined = format!("M_{joined}");
        }
        sanitize_ident(&joined)
    }
}
