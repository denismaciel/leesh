use super::*;

#[derive(Clone, Copy, Default, PartialEq)]
struct Origin<'a> {
    borrowed: Option<&'a str>,
    members: Option<&'a str>,
    kind: Option<&'a str>,
    member_annotation: Option<&'a Node>,
}

impl Origin<'_> {
    // Mapping iteration yields keys. The value annotation only describes
    // subscripts, get() and values().
    fn iterated(mut self) -> Self {
        if matches!(
            self.kind,
            Some("builtins.dict" | "typing.Mapping" | "collections.abc.Mapping")
        ) {
            self.member_annotation = None;
        }
        self
    }
}

fn annotated<'a>(syms: &'a symbols::Symbols, ann: &'a Node) -> Origin<'a> {
    let k = if !ann.is_null() {
        syms.only_str(ann).map(|name| match name {
            "builtins.list"
            | "typing.List"
            | "typing.MutableSequence"
            | "collections.abc.MutableSequence" => "builtins.list",
            "builtins.dict"
            | "typing.Dict"
            | "typing.MutableMapping"
            | "collections.abc.MutableMapping"
            | "collections.Counter"
            | "collections.OrderedDict"
            | "collections.defaultdict"
            | "typing.Counter"
            | "typing.DefaultDict"
            | "typing.OrderedDict" => "builtins.dict",
            "builtins.set" | "typing.Set" | "typing.MutableSet" | "collections.abc.MutableSet" => {
                "builtins.set"
            }
            "collections.deque" | "typing.Deque" => "collections.deque",
            other => other,
        })
    } else {
        None
    };

    let member_annotation = if kind(ann) == "Subscript" {
        let slice = child(ann, "slice");
        match k {
            Some(
                "builtins.list"
                | "collections.deque"
                | "typing.Sequence"
                | "collections.abc.Sequence",
            ) => Some(slice),
            Some("builtins.dict" | "typing.Mapping" | "collections.abc.Mapping") => {
                items(slice, "elts").get(1)
            }
            Some("builtins.tuple" | "typing.Tuple") if matches!(items(slice, "elts"), [_, last] if matches!(child(last, "value"), Node::Ellipsis)) => {
                items(slice, "elts").first()
            }
            _ => None,
        }
    } else {
        None
    };
    Origin {
        kind: k,
        member_annotation,
        ..Origin::default()
    }
}

fn mutators(k: &str) -> &'static [&'static str] {
    match k {
        "builtins.list" => &[
            "append", "extend", "insert", "remove", "pop", "clear", "sort", "reverse",
        ],
        "builtins.bytearray" => &[
            "append", "clear", "extend", "insert", "pop", "remove", "reverse",
        ],
        "builtins.dict" => &["clear", "pop", "popitem", "setdefault", "update"],
        "builtins.set" => &[
            "add",
            "clear",
            "discard",
            "pop",
            "remove",
            "update",
            "difference_update",
            "intersection_update",
            "symmetric_difference_update",
        ],
        "collections.deque" => &[
            "append",
            "appendleft",
            "clear",
            "extend",
            "extendleft",
            "insert",
            "pop",
            "popleft",
            "remove",
            "reverse",
            "rotate",
        ],
        _ => &[],
    }
}

fn any_mutator(attr: &str) -> bool {
    [
        "builtins.list",
        "builtins.bytearray",
        "builtins.dict",
        "builtins.set",
        "collections.deque",
    ]
    .iter()
    .any(|k| mutators(k).contains(&attr))
}

// A bound method and its unbound descriptor can resolve to the same symbol.
// Require an explicit class receiver before treating argument zero as self.
fn mutating_argument<'a>(syms: &symbols::Symbols, call: &'a Node) -> Option<&'a Node> {
    let f = child(call, "func");
    let name = syms.only_str(f)?;
    let first = items(call, "args").first();
    match name {
        "builtins.setattr"
        | "builtins.delattr"
        | "builtins.object.__setattr__"
        | "builtins.object.__delattr__"
        | "operator.setitem"
        | "operator.delitem"
        | "heapq.heapify"
        | "heapq.heappush"
        | "heapq.heappop"
        | "heapq.heappushpop"
        | "heapq.heapreplace"
        | "heapq.heapify_max"
        | "heapq.heappush_max"
        | "heapq.heappop_max"
        | "heapq.heappushpop_max"
        | "heapq.heapreplace_max" => first,
        "bisect.insort" | "bisect.insort_left" | "bisect.insort_right" => first.or_else(|| {
            items(call, "keywords")
                .iter()
                .find(|kw| s(kw, "arg") == "a")
                .map(|kw| child(kw, "value"))
        }),
        _ if kind(f) == "Attribute" => {
            let (class, method) = name.rsplit_once('.')?;
            let receiver = child(f, "value");
            let class_name = class.rsplit('.').next()?;
            if !mutators(class).is_empty()
                && (s(receiver, "id") == class_name || s(receiver, "attr") == class_name)
                && (mutators(class).contains(&method)
                    || matches!(method, "__setitem__" | "__delitem__"))
            {
                first
            } else {
                None
            }
        }
        _ => None,
    }
}

const SHALLOW_COPIES: &[&str] = &["copy.copy", "dataclasses.replace"];
const ELEMENT_VIEWS: &[&str] = &[
    "builtins.enumerate",
    "builtins.filter",
    "builtins.iter",
    "builtins.reversed",
    "builtins.sorted",
    "builtins.zip",
];

fn for_each_stored<'a>(n: &'a Node, f: &mut impl FnMut(&'a str)) {
    if kind(n) == "Name" {
        if kind(child(n, "ctx")) == "Store" {
            f(s(n, "id"));
        }
        return;
    }
    for_each_child(n, |c| for_each_stored(c, f));
}

fn for_each_match_capture<'a>(n: &'a Node, f: &mut impl FnMut(&'a str)) {
    let name = match kind(n) {
        "MatchAs" | "MatchStar" => s(n, "name"),
        "MatchMapping" => s(n, "rest"),
        _ => "",
    };
    if !name.is_empty() {
        f(name);
    }
    for_each_child(n, |c| for_each_match_capture(c, f));
}

fn join_origin<'a>(a: Origin<'a>, b: Origin<'a>) -> Origin<'a> {
    if a == b {
        return a;
    }
    let borrowed = a.borrowed.or(b.borrowed);
    let members = a.members.or(b.members);
    let a_tainted = a.borrowed.is_some() || a.members.is_some();
    let b_tainted = b.borrowed.is_some() || b.members.is_some();
    let kind = if a.kind == b.kind || (a_tainted && !b_tainted) {
        a.kind
    } else if b_tainted && !a_tainted {
        b.kind
    } else {
        None
    };
    let member_annotation =
        if a.member_annotation == b.member_annotation || (a_tainted && !b_tainted) {
            a.member_annotation
        } else if b_tainted && !a_tainted {
            b.member_annotation
        } else {
            None
        };
    Origin {
        borrowed,
        members,
        kind,
        member_annotation,
    }
}

struct Visitor<'a, 'f> {
    file: &'f FileContext<'a>,
    aliases: HashMap<&'a str, Origin<'a>>,
    undo: Vec<(&'a str, Option<Origin<'a>>)>,
    record_depth: u32,
    out: &'f mut Vec<Finding>,
}

impl<'a> Visitor<'a, '_> {
    #[inline]
    fn set_alias(&mut self, name: &'a str, val: Origin<'a>) {
        let prev = self.aliases.insert(name, val);
        if self.record_depth > 0 {
            self.undo.push((name, prev));
        }
    }

    fn member(&self, source: Origin<'a>) -> Origin<'a> {
        Origin {
            borrowed: source.borrowed.or(source.members),
            ..source
                .member_annotation
                .map(|ann| annotated(self.file.symbols, ann))
                .unwrap_or_default()
        }
    }

    fn origin(&self, n: &'a Node) -> Origin<'a> {
        match kind(n) {
            "Name" => self.aliases.get(s(n, "id")).copied().unwrap_or_default(),
            "Attribute" | "Subscript" => {
                let b = self.origin(child(n, "value"));
                let root = b.borrowed.or(b.members);
                if kind(n) == "Subscript" && kind(child(n, "slice")) == "Slice" {
                    Origin {
                        members: root,
                        kind: b.kind,
                        member_annotation: b.member_annotation,
                        ..Origin::default()
                    }
                } else if kind(n) == "Subscript" {
                    self.member(b)
                } else {
                    Origin {
                        borrowed: root,
                        ..Origin::default()
                    }
                }
            }
            "List" | "Dict" | "Set" => {
                let k = kind(n);
                let field = if k == "Dict" { "values" } else { "elts" };
                let mut single: Option<&'a str> = None;
                let mut multiple = false;
                for v in items(n, field) {
                    if let Some(root) = self.origin(v).borrowed {
                        match single {
                            None => single = Some(root),
                            Some(prev) if prev == root => {}
                            Some(_) => {
                                multiple = true;
                                break;
                            }
                        }
                    }
                }
                let kind_name = match k {
                    "List" => "builtins.list",
                    "Dict" => "builtins.dict",
                    _ => "builtins.set",
                };
                Origin {
                    members: if multiple { None } else { single },
                    kind: Some(kind_name),
                    ..Origin::default()
                }
            }
            "Call" => {
                let f = child(n, "func");
                let name = self.file.symbols.only_str(f).unwrap_or("");
                let first = items(n, "args").first();
                if !mutators(name).is_empty() {
                    let source = first.map(|n| self.origin(n)).unwrap_or_default();
                    let source = if name == "builtins.dict" {
                        source
                    } else {
                        source.iterated()
                    };
                    Origin {
                        members: source.borrowed.or(source.members),
                        kind: Some(name),
                        member_annotation: source.member_annotation,
                        ..Origin::default()
                    }
                } else if SHALLOW_COPIES.contains(&name)
                    && let Some(first) = first
                {
                    let source = self.origin(first);
                    Origin {
                        members: source.borrowed.or(source.members),
                        kind: source.kind,
                        member_annotation: source.member_annotation,
                        ..Origin::default()
                    }
                } else if ELEMENT_VIEWS.contains(&name) {
                    let mut single: Option<&'a str> = None;
                    let mut multiple = false;
                    for a in items(n, "args") {
                        let source = self.origin(a);
                        if let Some(root) = source.borrowed.or(source.members) {
                            match single {
                                None => single = Some(root),
                                Some(prev) if prev == root => {}
                                Some(_) => {
                                    multiple = true;
                                    break;
                                }
                            }
                        }
                    }
                    Origin {
                        members: if multiple { None } else { single },
                        ..Origin::default()
                    }
                } else if kind(f) == "Attribute" {
                    let source = self.origin(child(f, "value"));
                    let known = source.kind.is_some_and(|k| !mutators(k).is_empty());
                    let root = source.borrowed.or(source.members);
                    match s(f, "attr") {
                        "copy" => Origin {
                            members: root,
                            member_annotation: source.member_annotation,
                            kind: if known { source.kind } else { None },
                            ..Origin::default()
                        },
                        "values" => Origin {
                            members: root,
                            member_annotation: source.member_annotation,
                            ..Origin::default()
                        },
                        "items" => Origin {
                            members: root,
                            ..Origin::default()
                        },
                        "get" => self.member(source),
                        _ => Origin::default(),
                    }
                } else {
                    Origin::default()
                }
            }
            _ => Origin::default(),
        }
    }

    fn report(&mut self, n: &Node, o: Origin<'a>) {
        if let Some(b) = o.borrowed {
            add(
                self.out,
                self.file,
                n,
                "LIT204",
                format!("mutation of caller-owned '{b}'; build and return a new value"),
            );
        }
    }

    fn write(&mut self, n: &'a Node) {
        match kind(n) {
            "Attribute" | "Subscript" => self.report(n, self.origin(child(n, "value"))),
            "Tuple" | "List" => {
                for e in items(n, "elts") {
                    self.write(e);
                }
            }
            "Starred" => self.write(child(n, "value")),
            _ => (),
        }
    }

    fn bind(&mut self, n: &'a Node, o: Origin<'a>) {
        if kind(n) == "Name" {
            if kind(child(n, "ctx")) == "Store" {
                self.set_alias(s(n, "id"), o);
            }
            return;
        }
        let derived = Origin {
            borrowed: o.borrowed.or(o.members),
            ..Origin::default()
        };
        let mut names = Vec::new();
        for_each_stored(n, &mut |name| names.push(name));
        for name in names {
            self.set_alias(name, derived);
        }
    }

    fn body(&mut self, b: &'a [Node]) {
        for n in b {
            self.visit(n);
        }
    }

    fn run_branches(&mut self, count: usize, mut run: impl FnMut(&mut Self, usize)) {
        self.record_depth += 1;
        let mut deltas: Vec<HashMap<&'a str, Origin<'a>>> = Vec::with_capacity(count);
        let mut changed_keys: Vec<&'a str> = Vec::new();
        for idx in 0..count {
            let mark = self.undo.len();
            run(self, idx);
            let mut delta = HashMap::new();
            for &(k, _) in &self.undo[mark..] {
                if !delta.contains_key(k) {
                    if let Some(&val) = self.aliases.get(k) {
                        delta.insert(k, val);
                    }
                    if !changed_keys.contains(&k) {
                        changed_keys.push(k);
                    }
                }
            }
            while self.undo.len() > mark {
                let (k, prev) = self.undo.pop().unwrap();
                match prev {
                    Some(v) => {
                        self.aliases.insert(k, v);
                    }
                    None => {
                        self.aliases.remove(k);
                    }
                }
            }
            deltas.push(delta);
        }
        self.record_depth -= 1;

        for name in changed_keys {
            let pre = self.aliases.get(name).copied().unwrap_or_default();
            let mut merged = deltas[0].get(name).copied().unwrap_or(pre);
            for d in &deltas[1..] {
                merged = join_origin(merged, d.get(name).copied().unwrap_or(pre));
            }
            self.set_alias(name, merged);
        }
    }

    fn branches(&mut self, branches: Vec<Vec<&'a Node>>) {
        self.run_branches(branches.len(), |this, idx| {
            for &n in &branches[idx] {
                this.visit(n);
            }
        });
    }

    fn visit(&mut self, n: &'a Node) {
        match kind(n) {
            "FunctionDef" | "AsyncFunctionDef" | "ClassDef" | "Lambda" => (),
            "Assign" => {
                self.visit(child(n, "value"));
                let o = self.origin(child(n, "value"));
                for t in items(n, "targets") {
                    self.write(t);
                    self.bind(t, o);
                }
            }
            "AnnAssign" => {
                if !child(n, "value").is_null() {
                    self.visit(child(n, "value"));
                    let t = child(n, "target");
                    self.write(t);
                    self.bind(t, self.origin(child(n, "value")));
                }
            }
            "NamedExpr" => {
                self.visit(child(n, "value"));
                self.bind(child(n, "target"), self.origin(child(n, "value")));
            }
            "AugAssign" => {
                self.visit(child(n, "value"));
                let t = child(n, "target");
                if kind(t) == "Name" {
                    let o = self.origin(t);
                    if o.kind.is_some_and(|k| !mutators(k).is_empty()) {
                        self.report(n, o);
                    }
                } else {
                    self.write(t);
                }
            }
            "Delete" => {
                for t in items(n, "targets") {
                    self.write(t);
                    self.bind(t, Origin::default());
                }
            }
            "Expr" => {
                let call = child(n, "value");
                let f = child(call, "func");
                if kind(call) == "Call" && kind(f) == "Attribute" {
                    let o = self.origin(child(f, "value"));
                    if o.kind.is_none() && any_mutator(s(f, "attr")) {
                        self.report(call, o);
                    }
                }
                for_each_child(n, |c| self.visit(c));
            }
            "Call" => {
                let f = child(n, "func");
                if kind(f) == "Attribute" {
                    let o = self.origin(child(f, "value"));
                    if mutators(o.kind.unwrap_or("")).contains(&s(f, "attr")) {
                        self.report(n, o);
                    }
                }
                if let Some(a) = mutating_argument(self.file.symbols, n) {
                    self.report(n, self.origin(a));
                }
                for_each_child(n, |c| self.visit(c));
            }
            "For" | "AsyncFor" => {
                self.visit(child(n, "iter"));
                let source = self.origin(child(n, "iter"));
                let target = child(n, "target");
                self.write(target);
                self.bind(target, self.member(source.iterated()));
                self.branches(vec![vec![], items(n, "body").iter().collect()]);
                self.body(items(n, "orelse"));
            }
            "With" | "AsyncWith" => {
                for item in items(n, "items") {
                    self.visit(child(item, "context_expr"));
                    let opt = child(item, "optional_vars");
                    if !opt.is_null() {
                        self.write(opt);
                        self.bind(opt, Origin::default());
                    }
                }
                self.body(items(n, "body"));
            }
            "If" => {
                self.visit(child(n, "test"));
                self.branches(vec![
                    items(n, "body").iter().collect(),
                    items(n, "orelse").iter().collect(),
                ]);
            }
            "While" => {
                self.visit(child(n, "test"));
                self.branches(vec![vec![], items(n, "body").iter().collect()]);
                self.body(items(n, "orelse"));
            }
            "Try" | "TryStar" => {
                let body_stmts = items(n, "body");
                let orelse_stmts = items(n, "orelse");
                let handlers = items(n, "handlers");
                self.run_branches(1 + handlers.len(), |this, idx| {
                    if idx == 0 {
                        this.body(body_stmts);
                        this.body(orelse_stmts);
                    } else {
                        let h = &handlers[idx - 1];
                        this.visit(child(h, "type"));
                        let hname = s(h, "name");
                        if !hname.is_empty() {
                            this.set_alias(hname, Origin::default());
                        }
                        this.body(items(h, "body"));
                    }
                });
                self.body(items(n, "finalbody"));
            }
            "Match" => {
                self.visit(child(n, "subject"));
                let subject_origin = self.origin(child(n, "subject"));
                let cases = items(n, "cases");
                self.run_branches(1 + cases.len(), |this, idx| {
                    if idx == 0 {
                        return;
                    }
                    let case = &cases[idx - 1];
                    let pattern = child(case, "pattern");
                    this.visit(pattern);
                    let capture_origin =
                        if kind(pattern) == "MatchAs" && child(pattern, "pattern").is_null() {
                            subject_origin
                        } else {
                            Origin {
                                borrowed: subject_origin.borrowed.or(subject_origin.members),
                                ..Origin::default()
                            }
                        };
                    let mut captures = Vec::new();
                    for_each_match_capture(pattern, &mut |name| captures.push(name));
                    for name in captures {
                        this.set_alias(name, capture_origin);
                    }
                    this.visit(child(case, "guard"));
                    this.body(items(case, "body"));
                });
            }
            "ListComp" | "SetComp" | "DictComp" | "GeneratorExp" => {
                self.record_depth += 1;
                let mark = self.undo.len();
                for g in items(n, "generators") {
                    self.visit(child(g, "iter"));
                    let source = self.origin(child(g, "iter"));
                    self.bind(child(g, "target"), self.member(source.iterated()));
                    self.body(items(g, "ifs"));
                }
                if kind(n) == "DictComp" {
                    self.visit(child(n, "key"));
                    self.visit(child(n, "value"));
                } else {
                    self.visit(child(n, "elt"));
                }
                while self.undo.len() > mark {
                    let (k, prev) = self.undo.pop().unwrap();
                    match prev {
                        Some(v) => {
                            self.aliases.insert(k, v);
                        }
                        None => {
                            self.aliases.remove(k);
                        }
                    }
                }
                self.record_depth -= 1;
            }
            _ => {
                for_each_child(n, |c| self.visit(c));
            }
        }
    }
}

pub(super) fn check(file: &FileContext<'_>, out: &mut Vec<Finding>) {
    if !file.has_layer(&["core", "port"]) {
        return;
    }
    for &n in file.nodes {
        let k = kind(n);
        if k != "FunctionDef" && k != "AsyncFunctionDef" {
            continue;
        }
        let mut aliases: HashMap<&str, Origin<'_>> = HashMap::new();
        for a in parameters(n) {
            let arg_name = s(a, "arg");
            if arg_name == "self" || arg_name == "cls" {
                continue;
            }
            let ann = child(a, "annotation");
            aliases.insert(
                arg_name,
                Origin {
                    borrowed: Some(arg_name),
                    ..annotated(file.symbols, ann)
                },
            );
        }
        if aliases.is_empty() {
            continue;
        }
        let mut v = Visitor {
            file,
            aliases,
            undo: Vec::new(),
            record_depth: 0,
            out,
        };
        v.body(items(n, "body"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Classification;
    use std::path::Path;

    fn lines(src: &str) -> Vec<usize> {
        let tree = ast::parse(src).unwrap();
        let nodes = ast::walk(&tree);
        let syms = symbols::resolve(&tree, Some("example.core"));
        let cls = Classification {
            package: 0,
            layer: "core".into(),
            name: "core".into(),
            origin: String::new(),
            glob: String::new(),
        };
        let file = FileContext {
            path: Path::new("core.py"),
            filename: "core.py",
            owner: 0,
            module: Some("example.core"),
            package: Some("example"),
            classification: Some(&cls),
            tree: &tree,
            nodes: &nodes,
            symbols: &syms,
        };
        let mut out = Vec::new();
        check(&file, &mut out);
        out.into_iter().map(|f| f.line).collect()
    }

    #[test]
    fn branch_join_preserves_borrowed_alias() {
        let src = "\
def f(xs: list[int], cond: bool):
    if cond:
        y = xs
    else:
        y = []
    y.append(1)
";
        assert_eq!(lines(src), vec![6]);
    }

    #[test]
    fn with_except_async_for_trystar_match_starred_and_bytearray() {
        // with optional_vars and except name clear borrowed alias.
        let safe = "\
def f(xs: list[int], ctx):
    with ctx as xs:
        xs.append(1)
def g(xs: list[int]):
    try:
        work()
    except Exception as xs:
        xs.append(1)
";
        assert_eq!(lines(safe), Vec::<usize>::new());

        // AsyncFor, TryStar, Match branches, Starred target, bytearray mutators.
        let bad = "\
async def af(xs: list[list[int]]):
    async for row in xs:
        row.append(1)
def ts(xs: list[int]):
    try:
        y = xs
    except* ValueError:
        y = []
    y.append(1)
def m(xs: list[int], flag: bool):
    match flag:
        case True:
            y = xs
        case False:
            y = []
    y.append(1)
def star(obj):
    *obj.items, last = [1, 2, 3]
def ba(buf: bytearray):
    buf.append(1)
    buf += b'x'
";
        assert_eq!(lines(bad), vec![3, 9, 16, 18, 20, 21]);
    }
}
