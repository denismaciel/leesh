use super::*;

const EFFECTFUL: &[&str] = &[
    "aiohttp.ClientSession",
    "aiohttp.client.ClientSession",
    "fsspec.AbstractFileSystem",
    "fsspec.spec.AbstractFileSystem",
    "httpx.AsyncClient",
    "httpx.Client",
    "io.BufferedIOBase",
    "io.IOBase",
    "io.RawIOBase",
    "io.TextIOBase",
    "io.TextIOWrapper",
    "psycopg.AsyncConnection",
    "psycopg.Connection",
    "requests.Session",
    "requests.sessions.Session",
    "sqlalchemy.engine.Connection",
    "sqlalchemy.engine.Engine",
    "sqlalchemy.ext.asyncio.AsyncSession",
    "sqlalchemy.ext.asyncio.session.AsyncSession",
    "sqlalchemy.orm.Session",
    "sqlalchemy.orm.session.Session",
    "sqlite3.Connection",
    "sqlite3.Cursor",
    "typing.BinaryIO",
    "typing.IO",
    "typing.TextIO",
];

fn for_each_nested_mut(n: &mut Node, f: &mut impl FnMut(&mut Node)) {
    for v in n.values_mut() {
        match v {
            Node::List(values) => {
                for item in values.iter_mut() {
                    f(item);
                }
            }
            other => f(other),
        }
    }
}

fn normalize(n: &mut Node) {
    if kind(n) == "Subscript" {
        let base_name = match kind(child(n, "value")) {
            "Name" => s(child(n, "value"), "id"),
            "Attribute" => s(child(n, "value"), "attr"),
            _ => "",
        };
        if base_name == "Literal" {
            return;
        }
        if base_name == "Annotated" {
            if let Some(slice) = n.get_mut("slice") {
                if kind(slice) == "Tuple" {
                    if let Some(Node::List(elts)) = slice.get_mut("elts")
                        && let Some(first) = elts.first_mut()
                    {
                        normalize(first);
                    }
                } else {
                    normalize(slice);
                }
            }
            return;
        }
    }
    if kind(n) == "Constant"
        && let Some(text) = n["value"].as_str()
        && let Some(mut parsed) = ast::parse_expression(text)
        && kind(&parsed) != "Constant"
    {
        normalize(&mut parsed);
        if let Some((line, column)) = n.position() {
            parsed.set_position(line, column);
        }
        *n = parsed;
        return;
    }
    for_each_nested_mut(n, &mut normalize);
}

fn reid(n: &mut Node, c: &mut usize) {
    if n.is_node() {
        n.set_id(*c);
        *c += 1;
    }
    for_each_nested_mut(n, &mut |child| reid(child, c));
}

fn is_cast(n: &Node, syms: &symbols::Symbols) -> bool {
    kind(n) == "Call"
        && syms.any(child(n, "func"), |v| {
            matches!(v, "typing.cast" | "typing_extensions.cast")
        })
}

fn rewrite_all(n: &mut Node, syms: &symbols::Symbols) {
    if matches!(kind(n), "arg" | "AnnAssign")
        && let Some(a) = n.get_mut("annotation")
    {
        normalize(a);
    } else if matches!(kind(n), "FunctionDef" | "AsyncFunctionDef")
        && let Some(r) = n.get_mut("returns")
    {
        normalize(r);
    } else if is_cast(n, syms)
        && let Some(Node::List(args)) = n.get_mut("args")
        && let Some(target) = args.first_mut()
    {
        normalize(target);
    }
    for_each_nested_mut(n, &mut |child| rewrite_all(child, syms));
}

fn has_string_constant(n: &Node) -> bool {
    if kind(n) == "Constant" && n["value"].is_string() {
        return true;
    }
    let mut found = false;
    for_each_child(n, |c| {
        if !found && has_string_constant(c) {
            found = true;
        }
    });
    found
}

pub(super) fn parsed_all_annotations(
    tree: &Node,
    nodes: &[&Node],
    package: Option<&str>,
    syms: &symbols::Symbols,
) -> Option<(Node, symbols::Symbols)> {
    // Alias bodies can contain forward references such as tuple["Any", ...].
    let alias_strings = items(tree, "body")
        .iter()
        .any(|stmt| is_alias_candidate(stmt) && has_string_constant(child(stmt, "value")));
    let has_strings = alias_strings
        || nodes.iter().any(|&n| {
            let ann = match kind(n) {
                "arg" | "AnnAssign" => child(n, "annotation"),
                "FunctionDef" | "AsyncFunctionDef" => child(n, "returns"),
                "Call" if is_cast(n, syms) => {
                    return items(n, "args").first().is_some_and(has_string_constant);
                }
                _ => return false,
            };
            !ann.is_null() && has_string_constant(ann)
        });
    if !has_strings {
        return None;
    }
    let mut cloned = tree.clone();
    if alias_strings && let Some(Node::List(body)) = cloned.get_mut("body") {
        for stmt in body.iter_mut().filter(|stmt| is_alias_candidate(stmt)) {
            if let Some(value) = stmt.get_mut("value") {
                normalize(value);
            }
        }
    }
    rewrite_all(&mut cloned, syms);
    reid(&mut cloned, &mut 1);
    let resolved = symbols::resolve(&cloned, package);
    Some((cloned, resolved))
}

fn is_type_subscript_base(n: &Node) -> bool {
    let name = match kind(n) {
        "Name" => s(n, "id"),
        "Attribute" => s(n, "attr"),
        _ => return false,
    };
    if name == "Literal" {
        return false;
    }
    matches!(
        name,
        "list" | "dict" | "set" | "frozenset" | "tuple" | "type" | "IO"
    ) || (name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.chars().any(|c| c.is_ascii_lowercase()))
}

fn is_alias_candidate(stmt: &Node) -> bool {
    match kind(stmt) {
        "TypeAlias" => true,
        "AnnAssign" => annotations::is_alias_annotation(stmt),
        "Assign" => {
            if !items(stmt, "targets").iter().all(|t| kind(t) == "Name") {
                return false;
            }
            let val = child(stmt, "value");
            match kind(val) {
                "BinOp" => kind(child(val, "op")) == "BitOr",
                "Subscript" => is_type_subscript_base(child(val, "value")),
                _ => false,
            }
        }
        _ => false,
    }
}

pub(super) fn check(
    file: &FileContext<'_>,
    policy: &Policy,
    view: &annotations::View,
    out: &mut Vec<Finding>,
) {
    if !file.has_layer(&["core"]) {
        return;
    }
    let (nodes, syms, aliases) = (view.nodes, view.syms, &view.aliases);
    let mut matched = BTreeSet::new();
    for &a in nodes {
        if kind(a) != "arg" {
            continue;
        }
        let ann = child(a, "annotation");
        if ann.is_null() {
            continue;
        }
        matched.clear();
        aliases.visit(ann, syms, &mut |n| {
            if !syms.is_unknown(n)
                && syms.all(n, |s| {
                    EFFECTFUL.contains(&s) || policy.effectful_types.contains(s)
                })
            {
                syms.for_each(n, |s| {
                    matched.insert(s.to_owned());
                });
            }
        });
        if !matched.is_empty() {
            let joined = matched.iter().cloned().collect::<Vec<_>>().join(", ");
            add(
                out,
                file,
                a,
                "LIT207",
                format!(
                    "core parameter '{}' receives effectful capability {joined}; pass observed values and execute returned decisions in the shell",
                    s(a, "arg"),
                ),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn non_alias_assigns_do_not_rewrite_string_literals_to_names() {
        let src = "\
from typing import Any
PATH = BASE / 'Any'
MSG = PREFIX + 'Any'
VAL = DATA['Any']
VAL2 = mapping['Any']
";
        let tree = ast::parse(src).unwrap();
        let nodes = ast::walk(&tree);
        assert!(
            parsed_all_annotations(&tree, &nodes, None, &symbols::resolve(&tree, None)).is_none()
        );

        // Real forward-ref alias IS still parsed and normalized.
        let alias_src = "\
from typing import Any
Alias = tuple['Any', ...]
";
        let tree2 = ast::parse(alias_src).unwrap();
        let nodes2 = ast::walk(&tree2);
        let (parsed, syms) =
            parsed_all_annotations(&tree2, &nodes2, None, &symbols::resolve(&tree2, None)).unwrap();
        let walked = ast::walk(&parsed);
        assert!(
            walked
                .iter()
                .any(|n| kind(n) == "Name" && syms.only(n, "typing.Any"))
        );
    }
}
