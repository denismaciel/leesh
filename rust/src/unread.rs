//! `LIT515` unread-attribute: a constructor parameter stored on a private instance
//! attribute (`self._x = x` in `__init__`) that no method of the class, its workspace
//! ancestors or its subclasses reads, and that no other code reads by name.
use crate::{
    ast::{Node, child, items, kind, s},
    model::{Finding, Source, TopDefKind, finding_at},
    workspace::Workspace,
};
use std::collections::{HashMap, HashSet};

/// One `self._x = param` store in `__init__`.
#[derive(Debug, Clone)]
pub struct Stored {
    pub attr: Box<str>,
    pub param: Box<str>,
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, Default)]
pub struct ClassAttrs {
    pub name: Box<str>,
    pub stored: Box<[Stored]>,
    /// Private attributes the class reads on its own instance (`self._x`,
    /// `getattr(self, "_x")`, `self._x += 1`).
    pub self_reads: Box<[Box<str>]>,
    /// The class reads its instance generically (`vars(self)`, `self.__dict__`,
    /// `getattr` with a computed name, `__getattr__`), or is a dataclass.
    pub dynamic: bool,
}

/// Per-file input for `LIT515`.
#[derive(Debug, Clone, Default)]
pub struct UnreadSummary {
    /// Top-level classes.
    pub classes: Box<[ClassAttrs]>,
    /// Private attribute names this file reads on any receiver other than a method's
    /// own `self`, or names as string constants: every class keeps them.
    pub other_reads: Box<[Box<str>]>,
}

fn private(attr: &str) -> bool {
    attr.starts_with('_') && !(attr.starts_with("__") && attr.ends_with("__"))
}

fn first_param(def: &Node) -> Option<&str> {
    let args = child(def, "args");
    items(args, "posonlyargs")
        .first()
        .or_else(|| items(args, "args").first())
        .map(|a| s(a, "arg"))
}

fn params(def: &Node) -> HashSet<&str> {
    let args = child(def, "args");
    ["posonlyargs", "args", "kwonlyargs"]
        .iter()
        .flat_map(|f| items(args, f))
        .map(|a| s(a, "arg"))
        .collect()
}

fn is_name(n: &Node, id: &str) -> bool {
    kind(n) == "Name" && s(n, "id") == id
}

/// Reads of private attributes inside one method, split by receiver.
fn scan_reads(
    n: &Node,
    me: Option<&str>,
    own: &mut Vec<Box<str>>,
    other: &mut Vec<Box<str>>,
    dynamic: &mut bool,
) {
    match kind(n) {
        "Attribute" => {
            let attr = s(n, "attr");
            let value = child(n, "value");
            let mine = me.is_some_and(|m| is_name(value, m));
            if attr == "__dict__" && mine {
                *dynamic = true;
            }
            if private(attr) && kind(child(n, "ctx")) != "Store" {
                if mine {
                    own.push(attr.into());
                } else {
                    other.push(attr.into());
                }
            }
        }
        "AugAssign" => {
            let t = child(n, "target");
            if kind(t) == "Attribute" && private(s(t, "attr")) {
                if me.is_some_and(|m| is_name(child(t, "value"), m)) {
                    own.push(s(t, "attr").into());
                } else {
                    other.push(s(t, "attr").into());
                }
            }
        }
        "Call" => {
            let func = child(n, "func");
            let args = items(n, "args");
            if kind(func) == "Name" {
                match s(func, "id") {
                    "vars"
                        if args
                            .first()
                            .is_some_and(|a| me.is_some_and(|m| is_name(a, m))) =>
                    {
                        *dynamic = true;
                    }
                    "getattr" | "hasattr" | "setattr" => {
                        let mine = args
                            .first()
                            .is_some_and(|a| me.is_some_and(|m| is_name(a, m)));
                        match args.get(1).and_then(|a| child(a, "value").as_str()) {
                            Some(name) if mine => own.push(name.into()),
                            Some(name) => other.push(name.into()),
                            None if mine => *dynamic = true,
                            None => {}
                        }
                    }
                    _ => {}
                }
            }
        }
        "Constant" => {
            if let Some(text) = child(n, "value").as_str()
                && private(text)
                && !text.contains(char::is_whitespace)
            {
                other.push(text.into());
            }
        }
        _ => {}
    }
    crate::ast::for_each_child(n, |c| scan_reads(c, me, own, other, dynamic));
}

fn class_attrs(class: &Node, other: &mut Vec<Box<str>>) -> ClassAttrs {
    let mut stored = Vec::new();
    let mut own = Vec::new();
    let mut dynamic = items(class, "decorator_list").iter().any(|d| {
        let d = if kind(d) == "Call" {
            child(d, "func")
        } else {
            d
        };
        matches!(s(d, "id"), "dataclass") || matches!(s(d, "attr"), "dataclass")
    });
    for stmt in items(class, "body") {
        if !matches!(kind(stmt), "FunctionDef" | "AsyncFunctionDef") {
            scan_reads(stmt, None, &mut own, other, &mut dynamic);
            continue;
        }
        let name = s(stmt, "name");
        if name == "__getattr__" || name == "__getattribute__" {
            dynamic = true;
        }
        let me = first_param(stmt);
        if name == "__init__"
            && let Some(me) = me
        {
            let ps = params(stmt);
            for st in items(stmt, "body") {
                if kind(st) != "Assign" {
                    continue;
                }
                let value = child(st, "value");
                for t in items(st, "targets") {
                    if kind(t) == "Attribute"
                        && is_name(child(t, "value"), me)
                        && private(s(t, "attr"))
                        && kind(value) == "Name"
                        && ps.contains(s(value, "id"))
                        && s(value, "id") != me
                        && let Some((line, column)) = t.position()
                    {
                        stored.push(Stored {
                            attr: s(t, "attr").into(),
                            param: s(value, "id").into(),
                            line: line as u32,
                            column: column as u32,
                        });
                    }
                }
            }
        }
        for c in items(stmt, "decorator_list")
            .iter()
            .chain(std::iter::once(child(stmt, "args")))
        {
            scan_reads(c, None, &mut own, other, &mut dynamic);
        }
        for b in items(stmt, "body") {
            scan_reads(b, me, &mut own, other, &mut dynamic);
        }
    }
    own.sort_unstable();
    own.dedup();
    ClassAttrs {
        name: s(class, "name").into(),
        stored: stored.into_boxed_slice(),
        self_reads: own.into_boxed_slice(),
        dynamic,
    }
}

pub fn extract(tree: &Node) -> UnreadSummary {
    let mut other = Vec::new();
    let mut classes = Vec::new();
    let mut dynamic_unused = false;
    for stmt in items(tree, "body") {
        if kind(stmt) == "ClassDef" {
            classes.push(class_attrs(stmt, &mut other));
        } else {
            scan_reads(stmt, None, &mut Vec::new(), &mut other, &mut dynamic_unused);
        }
    }
    other.sort_unstable();
    other.dedup();
    UnreadSummary {
        classes: classes.into_boxed_slice(),
        other_reads: other.into_boxed_slice(),
    }
}

type ClassRef = (usize, usize);

fn summary(s: &Source) -> Option<&UnreadSummary> {
    s.unread.as_deref()
}

pub fn check(w: &Workspace) -> Vec<Finding> {
    // Tests reading private state do not keep it alive, but the finding says so.
    let mut other: HashSet<&str> = HashSet::new();
    let mut test_other: HashSet<&str> = HashSet::new();
    let mut by_name: HashMap<String, ClassRef> = HashMap::new();
    for (si, src) in w.sources.iter().enumerate() {
        let Some(u) = summary(src) else { continue };
        let reads = u.other_reads.iter().map(|a| &**a);
        if src.layer() == "test" {
            test_other.extend(reads);
        } else {
            other.extend(reads);
        }
        if let Some(module) = src.module.as_deref() {
            for (ci, c) in u.classes.iter().enumerate() {
                by_name.insert(format!("{module}.{}", c.name), (si, ci));
            }
        }
    }
    let mut by_simple: HashMap<&str, Vec<ClassRef>> = HashMap::new();
    for (si, src) in w.sources.iter().enumerate() {
        let Some(u) = summary(src) else { continue };
        for (ci, c) in u.classes.iter().enumerate() {
            by_simple.entry(&*c.name).or_default().push((si, ci));
        }
    }
    // Workspace base classes per class. A base that resolves to no defining module (a
    // re-export, say) links every workspace class of that name, which can only hide
    // findings.
    let mut parents: HashMap<ClassRef, Vec<ClassRef>> = HashMap::new();
    let mut children: HashMap<ClassRef, Vec<ClassRef>> = HashMap::new();
    for (si, src) in w.sources.iter().enumerate() {
        let Some(u) = summary(src) else { continue };
        for def in &src.top_defs {
            let TopDefKind::Class { bases, .. } = &def.kind else {
                continue;
            };
            let Some(ci) = u.classes.iter().position(|c| c.name == def.name) else {
                continue;
            };
            for base in bases {
                let mut found: Vec<ClassRef> = Vec::new();
                if let Some(l) = base.local_target.as_deref() {
                    found.extend(
                        u.classes
                            .iter()
                            .position(|c| &*c.name == l)
                            .map(|i| (si, i)),
                    );
                }
                for r in &base.resolved {
                    match by_name.get(&**r) {
                        Some(&exact) => found.push(exact),
                        None => {
                            let simple = r.rsplit('.').next().unwrap_or(r);
                            found.extend(by_simple.get(simple).into_iter().flatten());
                        }
                    }
                }
                for parent in found {
                    parents.entry((si, ci)).or_default().push(parent);
                    children.entry(parent).or_default().push((si, ci));
                }
            }
        }
    }
    let class = |r: ClassRef| &summary(&w.sources[r.0]).unwrap().classes[r.1];
    let related = |start: ClassRef| {
        let mut seen = HashSet::from([start]);
        for edges in [&parents, &children] {
            let mut stack = vec![start];
            while let Some(r) = stack.pop() {
                for &n in edges.get(&r).into_iter().flatten() {
                    if seen.insert(n) {
                        stack.push(n);
                    }
                }
            }
        }
        seen
    };
    let mut out = Vec::new();
    for (si, src) in w.sources.iter().enumerate() {
        let Some(u) = summary(src) else { continue };
        if src.layer() == "test" {
            continue;
        }
        for (ci, c) in u.classes.iter().enumerate() {
            if c.stored.is_empty() {
                continue;
            }
            let family = related((si, ci));
            if family.iter().any(|&r| class(r).dynamic) {
                continue;
            }
            for st in &c.stored {
                let read = other.contains(&*st.attr)
                    || family
                        .iter()
                        .any(|&r| class(r).self_reads.contains(&st.attr));
                if !read {
                    let mut f = finding_at(
                        &src.filename,
                        st.line as usize,
                        st.column as usize,
                        "LIT515",
                        format!(
                            "{}.__init__ stores parameter {} as self.{} but no method reads it; drop the parameter or use it",
                            c.name, st.param, st.attr
                        ),
                        Some(format!("{}.{}", c.name, st.attr)),
                    );
                    if test_other.contains(&*st.attr) {
                        f.test_only = Some(true);
                        f.reason = Some(format!("only tests read {} by name", st.attr));
                    }
                    out.push(f);
                }
            }
        }
    }
    out
}
