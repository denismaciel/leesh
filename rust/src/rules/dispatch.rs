//! LIT219: a catch-all branch over a closed enum hides members from the type checker.
use super::*;

/// A top-level enum. Each member is paired with the member it aliases, or itself.
#[derive(Clone, Debug)]
pub struct EnumDef {
    name: Box<str>,
    members: Box<[(Box<str>, Box<str>)]>,
}

#[derive(Clone, Debug)]
pub struct Dispatch {
    line: usize,
    column: usize,
    target: Box<str>,
    handled: Box<[Box<str>]>,
}

fn definition(class: &Node, syms: &symbols::Symbols) -> Option<EnumDef> {
    if !items(class, "bases").iter().any(|b| {
        matches!(
            syms.only_str(b),
            Some("enum.Enum" | "enum.IntEnum" | "enum.StrEnum")
        )
    }) {
        return None;
    }
    let mut members: Vec<(Box<str>, Box<str>)> = Vec::new();
    let mut values: HashMap<String, Box<str>> = HashMap::new();
    for stmt in items(class, "body") {
        let ("Assign", [target]) = (kind(stmt), items(stmt, "targets")) else {
            continue;
        };
        let name = s(target, "id");
        if name.is_empty() || name.starts_with('_') {
            continue;
        }
        let value = child(stmt, "value");
        let canonical = if kind(value) == "Constant" {
            values
                .entry(defaults::unparse(value))
                .or_insert_with(|| name.into())
                .clone()
        } else {
            name.into()
        };
        members.push((name.into(), canonical));
    }
    Some(EnumDef {
        name: s(class, "name").into(),
        members: members.into(),
    })
}

/// `Color.RED` as (`package.module.Color`, `RED`).
fn member<'a>(file: &FileContext<'_>, node: &'a Node) -> Option<(Box<str>, &'a str)> {
    if kind(node) != "Attribute" {
        return None;
    }
    let owner = child(node, "value");
    let qualified = match file.symbols.only_str(owner) {
        Some("?") if kind(owner) == "Name" => format!("{}.{}", file.module?, s(owner, "id")).into(),
        Some(name) if name.contains('.') => name.into(),
        _ => return None,
    };
    Some((qualified, s(node, "attr")))
}

fn asserts_never(file: &FileContext<'_>, body: &[Node]) -> bool {
    body.last().is_some_and(|stmt| {
        matches!(kind(stmt), "Expr" | "Return")
            && matches!(
                file.symbols.only_str(child(child(stmt, "value"), "func")),
                Some("typing.assert_never" | "typing_extensions.assert_never")
            )
    })
}

/// Members named before an irrefutable `case _`, when every other pattern names one enum.
fn match_members<'a>(file: &FileContext<'_>, node: &'a Node) -> Option<Vec<(Box<str>, &'a str)>> {
    let (last, named) = items(node, "cases").split_last()?;
    let wild = child(last, "pattern");
    if kind(wild) != "MatchAs"
        || !child(wild, "pattern").is_null()
        || !child(last, "guard").is_null()
        || asserts_never(file, items(last, "body"))
    {
        return None;
    }
    let mut out = Vec::new();
    for case in named {
        let mut pending = vec![child(case, "pattern")];
        while let Some(p) = pending.pop() {
            match kind(p) {
                "MatchOr" => pending.extend(items(p, "patterns")),
                "MatchSingleton" => {}
                "MatchValue" => {
                    let found = member(file, child(p, "value"))?;
                    // A guarded case can still fall through to the catch-all.
                    if child(case, "guard").is_null() {
                        out.push(found);
                    }
                }
                _ => return None,
            }
        }
    }
    Some(out)
}

/// Members compared before the final `else` of an if/elif chain over one subject.
fn chain_members<'a>(
    file: &FileContext<'_>,
    node: &'a Node,
    nested: &mut HashSet<usize>,
) -> Option<Vec<(Box<str>, &'a str)>> {
    let mut out = Vec::new();
    let mut subject: Option<String> = None;
    let mut same = true;
    let mut tests = 0;
    let mut current = node;
    loop {
        let test = child(current, "test");
        tests += 1;
        if let ("Compare", [op], [right]) =
            (kind(test), items(test, "ops"), items(test, "comparators"))
        {
            let left = defaults::unparse(child(test, "left"));
            same &= subject.get_or_insert_with(|| left.clone()) == &left;
            let values = match (kind(op), kind(right)) {
                ("Is" | "Eq", _) => std::slice::from_ref(right),
                ("In", "Set" | "Tuple" | "List") => items(right, "elts"),
                _ => &[],
            };
            same &= !values.is_empty();
            for value in values {
                match member(file, value) {
                    Some(found) => out.push(found),
                    None => same = false,
                }
            }
        } else {
            same = false;
        }
        match items(current, "orelse") {
            [next] if kind(next) == "If" => {
                nested.insert(ast::id(next));
                current = next;
            }
            [] => return None,
            body => return (same && tests > 1 && !asserts_never(file, body)).then_some(out),
        }
    }
}

pub(super) fn collect(file: &FileContext<'_>, policy: &Policy, deferred: &mut DeferredLocal) {
    if !policy.extra_rules.contains("LIT219") {
        return;
    }
    deferred.enums.extend(
        items(file.tree, "body")
            .iter()
            .filter(|n| kind(n) == "ClassDef")
            .filter_map(|n| definition(n, file.symbols)),
    );
    if file.layer().is_empty() || file.has_layer(&["test"]) {
        return;
    }
    let mut nested = HashSet::new();
    // Nodes are in breadth-first order, so a chain's head is seen before its elifs.
    for &node in file.nodes {
        let found = match kind(node) {
            "Match" => match_members(file, node),
            "If" if !nested.contains(&ast::id(node)) => chain_members(file, node, &mut nested),
            _ => None,
        };
        let Some(found) = found else { continue };
        let Some((target, _)) = found.first() else {
            continue;
        };
        if found.iter().any(|(t, _)| t != target) {
            continue;
        }
        let (line, column) = node.position().unwrap_or((1, 0));
        deferred.dispatches.push(Dispatch {
            line,
            column,
            target: target.clone(),
            handled: found.iter().map(|&(_, m)| m.into()).collect(),
        });
    }
}

fn resolve<'a>(ws: &'a Workspace, target: &str) -> Option<&'a EnumDef> {
    let mut target = target;
    for _ in 0..8 {
        let (module, name) = target.rsplit_once('.')?;
        if ws.ambiguous_module(module) {
            return None;
        }
        let src = ws.module_source(module)?;
        if let Some(found) = src.deferred_local.enums.iter().find(|e| *e.name == *name) {
            return Some(found);
        }
        target = src.top_defs.iter().find_map(|d| match &d.kind {
            crate::model::TopDefKind::Import { target } if *d.name == *name => Some(&**target),
            _ => None,
        })?;
    }
    None
}

pub(super) fn check(file: &Source, ws: &Workspace, out: &mut Vec<Finding>) {
    for case in &file.deferred_local.dispatches {
        let Some(def) = resolve(ws, &case.target) else {
            continue;
        };
        let handled: HashSet<&str> = def
            .members
            .iter()
            .filter(|(name, _)| case.handled.contains(name))
            .map(|(_, canonical)| &**canonical)
            .collect();
        let hidden: Vec<&str> = def
            .members
            .iter()
            .filter(|(name, canonical)| name == canonical && !handled.contains(&**name))
            .map(|(name, _)| &**name)
            .collect();
        if hidden.is_empty() {
            continue;
        }
        let shown = hidden[..hidden.len().min(4)].join(", ");
        let more = match hidden.len().saturating_sub(4) {
            0 => String::new(),
            n => format!(" and {n} more"),
        };
        out.push(finding_at(
            &file.filename,
            case.line,
            case.column,
            "LIT219",
            format!(
                "catch-all hides {}.{shown}{more}; name each member and end with assert_never",
                def.name
            ),
            Some(def.name.to_string()),
        ));
    }
}
