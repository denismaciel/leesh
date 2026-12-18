//! `LIT108` persisted-api-shape: a class that is both a persisted shape and an API
//! shape (opt-in via `[shape_boundaries]`).
//!
//! Roots are configured by file glob (or `module:Class`). A root module seeds the
//! shape classes it defines, the classes in its module-level function signatures,
//! configured keyword arguments (`response_model=`, `input_model=`, ...) and
//! `TypeAdapter(...)` arguments, and, for modules matching `imports`, the shape
//! classes it imports. Reachability follows base classes and class-level field
//! annotations (unions, generic arguments, `Annotated`, string annotations and
//! module-level type aliases), resolved through imports and re-exports.
use crate::{
    ast::{self, Node, child, items, kind, s},
    model::{Finding, finding_at},
    symbols::absolute_module,
    workspace::{ShapeBoundaries, Workspace, matches_glob},
};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Debug, Clone, Default)]
pub struct ShapeClass {
    pub name: Box<str>,
    pub line: u32,
    pub column: u32,
    /// Qualified names referenced by the bases (generic arguments included).
    pub bases: Box<[Box<str>]>,
    /// Qualified names of the decorators.
    pub decorators: Box<[Box<str>]>,
    /// Qualified names referenced by class-level field annotations.
    pub fields: Box<[Box<str>]>,
    /// Declares a field (a non-`ClassVar` annotation) or has a generic base such as
    /// `RootModel[...]`: a configuration-only base class is not a shape of its own.
    pub has_fields: bool,
}

/// A module-level type alias and the qualified names it refers to.
pub type Alias = (Box<str>, Box<[Box<str>]>);

/// Per-file input for `LIT108`.
#[derive(Debug, Clone, Default)]
pub struct ShapeSummary {
    pub classes: Box<[ShapeClass]>,
    /// Module-level names bound by imports and definitions: local name -> qualified.
    pub names: Box<[(Box<str>, Box<str>)]>,
    /// Module-level type aliases: name -> referenced qualified names.
    pub aliases: Box<[Alias]>,
    /// Types in decorated module-level function signatures (routes, tasks),
    /// configured keyword arguments and `TypeAdapter(...)` arguments.
    pub uses: Box<[Box<str>]>,
    /// Types in undecorated module-level function signatures.
    pub plain_uses: Box<[Box<str>]>,
    /// Qualified names this module imports.
    pub imports: Box<[Box<str>]>,
}

const DATACLASS_DECORATORS: &[&str] = &[
    "dataclasses.dataclass",
    "pydantic.dataclasses.dataclass",
    "attrs.define",
    "attrs.frozen",
    "attrs.mutable",
    "attr.s",
    "attr.attrs",
    "attr.define",
    "attr.frozen",
];

const SHAPE_BASES: &[&str] = &[
    "pydantic.BaseModel",
    "pydantic.main.BaseModel",
    "pydantic.RootModel",
    "pydantic.root_model.RootModel",
    "typing.TypedDict",
    "typing_extensions.TypedDict",
    "typing.NamedTuple",
    "msgspec.Struct",
];

const ENUM_BASES: &[&str] = &[
    "enum.Enum",
    "enum.IntEnum",
    "enum.StrEnum",
    "enum.Flag",
    "enum.IntFlag",
];

/// Statements at module level, including `if TYPE_CHECKING:` and `try` blocks.
fn module_statements<'a>(body: &'a [Node], out: &mut Vec<&'a Node>) {
    for st in body {
        match kind(st) {
            "If" | "Try" | "TryStar" => {
                for f in ["body", "orelse", "finalbody"] {
                    module_statements(items(st, f), out);
                }
                for h in items(st, "handlers") {
                    module_statements(items(h, "body"), out);
                }
            }
            _ => out.push(st),
        }
    }
}

struct Names<'a> {
    map: HashMap<&'a str, String>,
}

impl Names<'_> {
    /// Qualified names an annotation or type expression refers to.
    fn refs(&self, n: &Node, out: &mut Vec<Box<str>>) {
        match kind(n) {
            "Name" => {
                if let Some(q) = self.map.get(s(n, "id")) {
                    out.push(q.as_str().into());
                }
            }
            "Attribute" => {
                if let Some(q) = self.dotted(n) {
                    out.push(q.into());
                }
            }
            "Constant" => {
                if let Some(text) = n.get("value").and_then(Node::as_str)
                    && let Some(e) = ast::parse_expression(text)
                {
                    self.refs(&e, out);
                }
            }
            "Subscript" => {
                let head = child(n, "value");
                let q = match kind(head) {
                    "Name" => self.map.get(s(head, "id")).cloned(),
                    "Attribute" => self.dotted(head),
                    _ => None,
                };
                let tail = q
                    .as_deref()
                    .and_then(|q| q.rsplit('.').next())
                    .unwrap_or("");
                if tail == "Literal" {
                    return;
                }
                self.refs(head, out);
                let slice = child(n, "slice");
                if tail == "Annotated" {
                    match kind(slice) {
                        "Tuple" => {
                            if let Some(first) = items(slice, "elts").first() {
                                self.refs(first, out);
                            }
                        }
                        _ => self.refs(slice, out),
                    }
                } else {
                    self.refs(slice, out);
                }
            }
            "Call" | "Lambda" => {}
            _ => {
                for c in ast::children(n) {
                    self.refs(c, out);
                }
            }
        }
    }

    fn dotted(&self, n: &Node) -> Option<String> {
        match kind(n) {
            "Name" => self.map.get(s(n, "id")).cloned(),
            "Attribute" => Some(format!(
                "{}.{}",
                self.dotted(child(n, "value"))?,
                s(n, "attr")
            )),
            _ => None,
        }
    }

    fn qualified(&self, n: &Node) -> Option<String> {
        match kind(n) {
            "Call" => self.qualified(child(n, "func")),
            "Name" | "Attribute" => self.dotted(n),
            _ => None,
        }
    }
}

fn is_type_alias_value(v: &Node) -> bool {
    match kind(v) {
        "Subscript" | "Name" | "Attribute" => true,
        "BinOp" => kind(child(v, "op")) == "BitOr",
        _ => false,
    }
}

pub fn extract(
    tree: &Node,
    module: &str,
    package: Option<&str>,
    keywords: &[String],
) -> ShapeSummary {
    let mut stmts = Vec::new();
    module_statements(items(tree, "body"), &mut stmts);
    let mut map: HashMap<&str, String> = HashMap::new();
    let mut imports = Vec::new();
    for st in &stmts {
        match kind(st) {
            "Import" => {
                for a in items(st, "names") {
                    let name = s(a, "name");
                    let asname = s(a, "asname");
                    if asname.is_empty() {
                        let head = name.split('.').next().unwrap_or(name);
                        map.insert(head, head.to_owned());
                    } else {
                        map.insert(asname, name.to_owned());
                    }
                }
            }
            "ImportFrom" => {
                let Some(m) = absolute_module(st, package) else {
                    continue;
                };
                for a in items(st, "names") {
                    let name = s(a, "name");
                    if name == "*" {
                        continue;
                    }
                    let local = if s(a, "asname").is_empty() {
                        name
                    } else {
                        s(a, "asname")
                    };
                    let q = format!("{m}.{name}");
                    imports.push(q.clone().into_boxed_str());
                    map.insert(local, q);
                }
            }
            "ClassDef" | "TypeAlias" => {
                let name = if kind(st) == "ClassDef" {
                    s(st, "name")
                } else {
                    s(child(st, "name"), "id")
                };
                map.insert(name, format!("{module}.{name}"));
            }
            "Assign" | "AnnAssign" => {
                let targets = if kind(st) == "Assign" {
                    items(st, "targets")
                } else {
                    std::slice::from_ref(child(st, "target"))
                };
                for t in targets {
                    if kind(t) == "Name" {
                        map.insert(s(t, "id"), format!("{module}.{}", s(t, "id")));
                    }
                }
            }
            _ => {}
        }
    }
    let names = Names { map };
    let mut classes = Vec::new();
    let mut aliases = Vec::new();
    let mut uses = Vec::new();
    let mut plain_uses = Vec::new();
    for st in &stmts {
        match kind(st) {
            "ClassDef" => {
                let mut bases = Vec::new();
                for b in items(st, "bases") {
                    names.refs(b, &mut bases);
                }
                let decorators = items(st, "decorator_list")
                    .iter()
                    .filter_map(|d| names.qualified(d))
                    .map(String::into_boxed_str)
                    .collect();
                let mut fields = Vec::new();
                let mut has_fields = items(st, "bases").iter().any(|b| {
                    kind(b) == "Subscript"
                        && !names.qualified(child(b, "value")).is_some_and(|q| {
                            matches!(
                                q.as_str(),
                                "typing.Generic"
                                    | "typing_extensions.Generic"
                                    | "Generic"
                                    | "typing.Protocol"
                                    | "typing_extensions.Protocol"
                                    | "Protocol"
                            )
                        })
                });
                for b in items(st, "body") {
                    if kind(b) != "AnnAssign" {
                        continue;
                    }
                    let ann = child(b, "annotation");
                    let head = if kind(ann) == "Subscript" {
                        child(ann, "value")
                    } else {
                        ann
                    };
                    if names
                        .qualified(head)
                        .is_some_and(|q| q.ends_with("ClassVar"))
                    {
                        continue;
                    }
                    has_fields = true;
                    names.refs(ann, &mut fields);
                }
                let (line, col) = st.position().unwrap_or((1, 0));
                classes.push(ShapeClass {
                    name: s(st, "name").into(),
                    line: line as u32,
                    column: col as u32,
                    bases: bases.into(),
                    decorators,
                    fields: fields.into(),
                    has_fields,
                });
            }
            "TypeAlias" => {
                let mut r = Vec::new();
                names.refs(child(st, "value"), &mut r);
                aliases.push((s(child(st, "name"), "id").into(), r.into()));
            }
            "Assign" | "AnnAssign" => {
                let target = if kind(st) == "Assign" {
                    match items(st, "targets") {
                        [t] => t,
                        _ => continue,
                    }
                } else {
                    child(st, "target")
                };
                let Some(value) = st.get("value") else {
                    continue;
                };
                let declared = kind(st) == "AnnAssign"
                    && names
                        .qualified(child(st, "annotation"))
                        .is_some_and(|q| q.ends_with("TypeAlias"));
                if kind(target) == "Name" && (declared || is_type_alias_value(value)) {
                    let mut r = Vec::new();
                    names.refs(value, &mut r);
                    aliases.push((s(target, "id").into(), r.into()));
                }
            }
            "FunctionDef" | "AsyncFunctionDef" => {
                let uses = if items(st, "decorator_list").is_empty() {
                    &mut plain_uses
                } else {
                    &mut uses
                };
                let args = child(st, "args");
                // FastAPI dependencies (`= Depends(...)`, `Annotated[T, Depends(...)]`)
                // are injected services, not request or response shapes.
                let injected = |n: &Node| {
                    ast::walk(n).into_iter().any(|c| {
                        kind(c) == "Call"
                            && names
                                .qualified(c)
                                .or_else(|| match kind(child(c, "func")) {
                                    "Name" => Some(s(child(c, "func"), "id").to_owned()),
                                    _ => None,
                                })
                                .is_some_and(|q| q.ends_with("Depends") || q.ends_with("Security"))
                    })
                };
                let positional: Vec<&Node> = items(args, "posonlyargs")
                    .iter()
                    .chain(items(args, "args"))
                    .collect();
                let defaults = items(args, "defaults");
                let offset = positional.len().saturating_sub(defaults.len());
                let mut params: Vec<(&Node, Option<&Node>)> = positional
                    .iter()
                    .enumerate()
                    .map(|(i, a)| (*a, i.checked_sub(offset).and_then(|j| defaults.get(j))))
                    .collect();
                let kw_defaults = items(args, "kw_defaults");
                for (i, a) in items(args, "kwonlyargs").iter().enumerate() {
                    params.push((a, kw_defaults.get(i).filter(|d| d.is_node())));
                }
                for (a, default) in params {
                    let Some(ann) = a.get("annotation") else {
                        continue;
                    };
                    if injected(ann) || default.is_some_and(injected) {
                        continue;
                    }
                    names.refs(ann, uses);
                }
                for f in ["vararg", "kwarg"] {
                    if let Some(a) = args.get(f)
                        && let Some(ann) = a.get("annotation")
                    {
                        names.refs(ann, uses);
                    }
                }
                if let Some(r) = st.get("returns") {
                    names.refs(r, uses);
                }
            }
            _ => {}
        }
    }
    for n in ast::walk(tree) {
        if kind(n) != "Call" {
            continue;
        }
        for k in items(n, "keywords") {
            if keywords.iter().any(|w| w == s(k, "arg")) {
                names.refs(child(k, "value"), &mut uses);
            }
        }
        if names
            .qualified(child(n, "func"))
            .is_some_and(|q| q.ends_with("TypeAdapter"))
            && let Some(a) = items(n, "args").first()
        {
            names.refs(a, &mut uses);
        }
    }
    let mut names_list: Vec<(Box<str>, Box<str>)> = names
        .map
        .into_iter()
        .map(|(k, v)| (k.into(), v.into()))
        .collect();
    names_list.sort();
    ShapeSummary {
        classes: classes.into(),
        names: names_list.into(),
        aliases: aliases.into(),
        uses: uses.into(),
        plain_uses: plain_uses.into(),
        imports: imports.into(),
    }
}

type ClassRef = (usize, usize);

#[derive(Clone, Copy, PartialEq)]
enum Sort {
    Shape,
    Enum,
    Other,
}

struct Index<'w> {
    w: &'w Workspace,
    classes: HashMap<String, ClassRef>,
    aliases: HashMap<String, &'w [Box<str>]>,
    modules: HashMap<&'w str, HashMap<&'w str, &'w str>>,
}

impl<'w> Index<'w> {
    fn new(w: &'w Workspace) -> Self {
        let mut classes = HashMap::new();
        let mut aliases = HashMap::new();
        let mut modules = HashMap::new();
        for (si, src) in w.sources.iter().enumerate() {
            let (Some(sh), Some(module)) = (src.shapes.as_deref(), src.module.as_deref()) else {
                continue;
            };
            for (ci, c) in sh.classes.iter().enumerate() {
                classes.insert(format!("{module}.{}", c.name), (si, ci));
            }
            for (name, refs) in sh.aliases.iter() {
                aliases.insert(format!("{module}.{name}"), &**refs);
            }
            modules.insert(module, sh.names.iter().map(|(k, v)| (&**k, &**v)).collect());
        }
        Index {
            w,
            classes,
            aliases,
            modules,
        }
    }

    fn class(&self, r: ClassRef) -> &'w ShapeClass {
        &self.w.sources[r.0].shapes.as_deref().unwrap().classes[r.1]
    }

    fn qualified(&self, r: ClassRef) -> String {
        format!(
            "{}.{}",
            self.w.sources[r.0].module.as_deref().unwrap_or(""),
            self.class(r).name
        )
    }

    /// Workspace classes a qualified name denotes, through aliases and re-exports.
    fn resolve(&self, q: &str, out: &mut Vec<ClassRef>, depth: usize) {
        if depth > 12 {
            return;
        }
        if let Some(r) = self.classes.get(q) {
            out.push(*r);
            return;
        }
        if let Some(refs) = self.aliases.get(q) {
            for r in refs.iter() {
                self.resolve(r, out, depth + 1);
            }
            return;
        }
        let Some((m, n)) = q.rsplit_once('.') else {
            return;
        };
        if let Some(target) = self.modules.get(m).and_then(|names| names.get(n))
            && *target != q
        {
            self.resolve(target, out, depth + 1);
        }
    }

    fn resolved(&self, qs: &[Box<str>]) -> Vec<ClassRef> {
        let mut out = Vec::new();
        for q in qs {
            self.resolve(q, &mut out, 0);
        }
        out
    }

    /// Whether `q` names a known external base or decorator directly.
    fn sorts(&self) -> HashMap<ClassRef, Sort> {
        let mut sort: HashMap<ClassRef, Sort> = HashMap::new();
        let all: Vec<ClassRef> = self.classes.values().copied().collect();
        for &r in &all {
            let c = self.class(r);
            let direct = if c.bases.iter().any(|b| ENUM_BASES.contains(&&**b)) {
                Sort::Enum
            } else if c.bases.iter().any(|b| SHAPE_BASES.contains(&&**b))
                || c.decorators
                    .iter()
                    .any(|d| DATACLASS_DECORATORS.contains(&&**d))
            {
                Sort::Shape
            } else {
                Sort::Other
            };
            sort.insert(r, direct);
        }
        // Inherit through workspace bases until nothing changes.
        loop {
            let mut changed = false;
            for &r in &all {
                if sort[&r] != Sort::Other {
                    continue;
                }
                let inherited = self
                    .resolved(&self.class(r).bases)
                    .into_iter()
                    .map(|b| sort.get(&b).copied().unwrap_or(Sort::Other))
                    .find(|s| *s != Sort::Other);
                if let Some(s) = inherited {
                    sort.insert(r, s);
                    changed = true;
                }
            }
            if !changed {
                return sort;
            }
        }
    }
}

/// How a class was reached: the root description and the class it was reached from.
#[derive(Clone)]
struct Reach {
    root: String,
    from: Option<ClassRef>,
}

fn is_spec(p: &str) -> bool {
    p.contains(':')
}

fn closure(
    idx: &Index,
    sort: &HashMap<ClassRef, Sort>,
    roots: &[String],
    cfg: &ShapeBoundaries,
) -> HashMap<ClassRef, Reach> {
    let mut reached: HashMap<ClassRef, Reach> = HashMap::new();
    let mut queue = VecDeque::new();
    let traversable = |r: &ClassRef| sort.get(r).is_some_and(|s| *s != Sort::Other);
    let mut seed = |r: ClassRef, root: String, reached: &mut HashMap<ClassRef, Reach>| {
        if traversable(&r) && !reached.contains_key(&r) {
            reached.insert(r, Reach { root, from: None });
            queue.push_back(r);
        }
    };
    for spec in roots.iter().filter(|p| is_spec(p)) {
        let q = spec.replacen(':', ".", 1);
        let mut out = Vec::new();
        idx.resolve(&q, &mut out, 0);
        for r in out {
            seed(r, spec.clone(), &mut reached);
        }
    }
    let globs: Vec<&String> = roots.iter().filter(|p| !is_spec(p)).collect();
    for (si, src) in idx.w.sources.iter().enumerate() {
        let Some(sh) = src.shapes.as_deref() else {
            continue;
        };
        if !globs.iter().any(|g| matches_glob(&src.filename, g)) {
            continue;
        }
        // A private class is a helper of its module, not a contract of its own.
        for (ci, c) in sh.classes.iter().enumerate() {
            if !c.name.starts_with('_') {
                seed((si, ci), src.filename.clone(), &mut reached);
            }
        }
        let mut used = idx.resolved(&sh.uses);
        if cfg
            .signatures
            .iter()
            .any(|g| matches_glob(&src.filename, g))
        {
            used.extend(idx.resolved(&sh.plain_uses));
        }
        if cfg.imports.iter().any(|g| matches_glob(&src.filename, g)) {
            used.extend(idx.resolved(&sh.imports));
        }
        for r in used {
            let def = &idx.w.sources[r.0].filename;
            if cfg.seed_exclude.iter().any(|g| matches_glob(def, g)) {
                continue;
            }
            seed(r, src.filename.clone(), &mut reached);
        }
    }
    while let Some(r) = queue.pop_front() {
        let c = idx.class(r);
        let mut next: Vec<ClassRef> = idx.resolved(&c.bases);
        next.extend(idx.resolved(&c.fields));
        for n in next {
            if traversable(&n) && !reached.contains_key(&n) {
                reached.insert(
                    n,
                    Reach {
                        root: reached[&r].root.clone(),
                        from: Some(r),
                    },
                );
                queue.push_back(n);
            }
        }
    }
    reached
}

fn path(idx: &Index, reached: &HashMap<ClassRef, Reach>, r: ClassRef) -> String {
    let mut chain = vec![idx.class(r).name.to_string()];
    let mut cur = r;
    while let Some(from) = reached[&cur].from {
        chain.push(idx.class(from).name.to_string());
        cur = from;
        if chain.len() > 64 {
            break;
        }
    }
    chain.reverse();
    if chain.len() > 5 {
        let tail = chain.split_off(chain.len() - 2);
        chain.truncate(2);
        chain.push("...".into());
        chain.extend(tail);
    }
    format!("{}: {}", reached[&cur].root, chain.join(" -> "))
}

pub fn check(w: &Workspace) -> Vec<Finding> {
    let Some(cfg) = w.shape_boundaries.as_ref() else {
        return Vec::new();
    };
    let idx = Index::new(w);
    let sort = idx.sorts();
    let persisted = closure(&idx, &sort, &cfg.persisted, cfg);
    let api = closure(&idx, &sort, &cfg.api, cfg);
    let exempt: HashSet<String> = cfg.exempt.iter().map(|e| e.replacen(':', ".", 1)).collect();
    let mut out = Vec::new();
    for r in persisted.keys() {
        if !api.contains_key(r) {
            continue;
        }
        if sort[r] == Sort::Enum && !cfg.include_enums
            || sort[r] == Sort::Shape && !idx.class(*r).has_fields
        {
            continue;
        }
        let q = idx.qualified(*r);
        if exempt.contains(&q) {
            continue;
        }
        let c = idx.class(*r);
        out.push(finding_at(
            &w.sources[r.0].filename,
            c.line as usize,
            c.column as usize,
            "LIT108",
            format!(
                "`{}` is both a persisted shape ({}) and an API shape ({}); keep a stored class and an API class that translate through a domain value",
                c.name,
                path(&idx, &persisted, *r),
                path(&idx, &api, *r),
            ),
            Some(q),
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast;
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    #[test]
    fn generic_base_is_not_has_fields_and_closure_traverses_fieldless_bases() {
        let tree = ast::parse(
            "from typing import Generic, TypeVar\nfrom pydantic import BaseModel\nT = TypeVar('T')\nclass ConfigBase(BaseModel, Generic[T]):\n    pass\n",
        )
        .unwrap();
        let file = extract(&tree, "app.mod", Some("app"), &[]);
        assert!(!file.classes[0].has_fields);

        let dir = std::env::temp_dir().join(format!(
            "leesh_shapes_test_{}_{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src/app")).unwrap();
        fs::write(dir.join("pyproject.toml"), "[project]\nname = \"app\"\n").unwrap();
        fs::write(
            dir.join("leesh.toml"),
            "[shape_boundaries]\npersisted = [\"src/app/store.py\"]\napi = [\"src/app/api.py\"]\n",
        )
        .unwrap();
        fs::write(dir.join("src/app/__init__.py"), "").unwrap();
        fs::write(
            dir.join("src/app/shared.py"),
            "\
from typing import Generic, TypeVar
from pydantic import BaseModel
T = TypeVar('T')

class GenericConfig(BaseModel, Generic[T]):
    pass

class RootFields(BaseModel):
    id: int

class FieldlessMid(RootFields):
    pass
",
        )
        .unwrap();
        fs::write(
            dir.join("src/app/store.py"),
            "\
from app.shared import FieldlessMid, GenericConfig

class Stored(FieldlessMid, GenericConfig[int]):
    val: str
",
        )
        .unwrap();
        fs::write(
            dir.join("src/app/api.py"),
            "\
from app.shared import FieldlessMid, GenericConfig

class Response(FieldlessMid, GenericConfig[str]):
    label: str
",
        )
        .unwrap();
        let ws = crate::workspace::load(&dir).unwrap();
        let findings = check(&ws);
        let _ = fs::remove_dir_all(&dir);
        let targets: Vec<_> = findings.into_iter().filter_map(|f| f.target).collect();
        // RootFields is reached through FieldlessMid; GenericConfig is NOT reported as a shape.
        assert_eq!(targets, vec!["app.shared.RootFields"]);
    }
}
