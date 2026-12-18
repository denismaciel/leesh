//! LIT513 facts that survive dropping a module's AST. Only follow a single
//! binding in a straight-line block, never arbitrary Python evaluation.
use super::*;

#[derive(Clone, Debug)]
pub struct Guard {
    line: usize,
    column: usize,
    helper: Box<str>,
}

fn always_falsy(value: &Node) -> bool {
    match kind(value) {
        "Tuple" => items(value, "elts").is_empty(),
        "Constant" => match &value["value"] {
            Node::Null | Node::Bool(false) | Node::Int(0) => true,
            Node::Str(text) => text.is_empty(),
            _ => false,
        },
        _ => false,
    }
}

/// Eligible definitions have no wrapper or control flow. A redefinition,
/// star import or dynamic module could change what an importer receives.
pub(crate) fn falsy_helpers(tree: &Node, bindings: &[Box<str>]) -> Vec<Box<str>> {
    let mut helpers = Vec::new();
    for def in items(tree, "body") {
        if kind(def) != "FunctionDef" || !items(def, "decorator_list").is_empty() {
            continue;
        }
        let ret = match items(def, "body") {
            [ret] => ret,
            [doc, ret] if kind(doc) == "Expr" && child(doc, "value")["value"].is_string() => ret,
            _ => continue,
        };
        if kind(ret) == "Return" && always_falsy(child(ret, "value")) {
            let name = s(def, "name");
            let first = bindings.partition_point(|n| n.as_ref() < name);
            if bindings.get(first).map(AsRef::as_ref) == Some(name)
                && bindings.get(first + 1).map(AsRef::as_ref) != Some(name)
            {
                helpers.push(name.into());
            }
        }
    }
    helpers
}

fn imported_call<'a>(file: &'a FileContext<'_>, value: &Node) -> Option<&'a str> {
    if kind(value) != "Call"
        || !items(value, "args").is_empty()
        || !items(value, "keywords").is_empty()
    {
        return None;
    }
    file.symbols
        .only_str(child(value, "func"))
        .filter(|name| name.contains('.') && !name.starts_with("builtins."))
}

pub(super) fn collect(file: &FileContext<'_>, guards: &mut Vec<Guard>, out: &mut Vec<Finding>) {
    for &node in file.nodes {
        if !matches!(
            kind(node),
            "FunctionDef"
                | "AsyncFunctionDef"
                | "If"
                | "For"
                | "While"
                | "With"
                | "AsyncWith"
                | "Try"
                | "ExceptHandler"
                | "AsyncFor"
        ) {
            continue;
        }
        for field in ["body", "orelse", "finalbody"] {
            let body = items(node, field);
            for (i, stmt) in body.iter().enumerate() {
                if kind(stmt) != "If" {
                    continue;
                }
                let test = child(stmt, "test");
                let value = if kind(test) == "Name" {
                    // Cross only assignments of scalar literals to unrelated names.
                    let mut source = None;
                    for prev in body[..i].iter().rev() {
                        let [target] = items(prev, "targets") else {
                            break;
                        };
                        if kind(prev) != "Assign" || kind(target) != "Name" {
                            break;
                        }
                        if s(target, "id") == s(test, "id") {
                            source = Some(child(prev, "value"));
                            break;
                        }
                        if kind(child(prev, "value")) != "Constant" {
                            break;
                        }
                    }
                    let Some(source) = source else { continue };
                    source
                } else {
                    test
                };
                if kind(test) == "Name" && always_falsy(value) {
                    add(
                        out,
                        file,
                        stmt,
                        "LIT513",
                        "condition tests a constant false value, so the branch is unreachable",
                    );
                } else if let Some(helper) = imported_call(file, value) {
                    let (line, column) = stmt.position().unwrap_or((1, 0));
                    guards.push(Guard {
                        line,
                        column,
                        helper: helper.into(),
                    });
                }
            }
        }
    }
}

pub(super) fn check(file: &Source, workspace: &Workspace, out: &mut Vec<Finding>) {
    for guard in &file.deferred_local.guards {
        let Some((module, name)) = guard.helper.rsplit_once('.') else {
            continue;
        };
        if !workspace.ambiguous_module(module)
            && let Some(source) = workspace.module_source(module)
            && source
                .module_names
                .falsy_helpers
                .iter()
                .any(|n| n.as_ref() == name)
        {
            out.push(finding_at(
                &file.filename,
                guard.line,
                guard.column,
                "LIT513",
                format!("'{name}' always returns a falsy constant, so the branch is unreachable"),
                None,
            ));
        }
    }
}
