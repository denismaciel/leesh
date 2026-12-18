//! Optional checks for type assertions and allocations that bypass a contract.
use super::*;

#[derive(Clone, Copy, Debug)]
pub enum Escape {
    Literal,
    Null,
    Allocate,
}

#[derive(Clone, Debug)]
pub struct Candidate {
    line: usize,
    column: usize,
    target: Box<str>,
    escape: Escape,
}

fn literal(node: &Node, syms: &symbols::Symbols) -> bool {
    kind(node) == "Subscript"
        && matches!(
            syms.only_str(child(node, "value")),
            Some("typing.Literal" | "typing_extensions.Literal")
        )
}

pub(super) fn collect(
    file: &FileContext<'_>,
    policy: &Policy,
    view: &annotations::View,
    deferred: &mut DeferredLocal,
    out: &mut Vec<Finding>,
) {
    let test = file.has_layer(&["test"]);
    let literals = policy.extra_rules.contains("LIT218");
    let nulls = test && policy.extra_rules.contains("LIT315");
    let allocations = test && policy.extra_rules.contains("LIT316");
    if !literals && !nulls && !allocations {
        return;
    }
    let syms = view.syms;
    if literals {
        for stmt in items(view.tree, "body") {
            if !literal(child(stmt, "value"), syms) {
                continue;
            }
            let target = match kind(stmt) {
                "Assign" if items(stmt, "targets").len() == 1 => &items(stmt, "targets")[0],
                "TypeAlias" => child(stmt, "name"),
                "AnnAssign" if annotations::is_alias_annotation(stmt) => child(stmt, "target"),
                _ => continue,
            };
            if kind(target) == "Name" {
                deferred.literal_aliases.push(s(target, "id").into());
            }
        }
    }
    for &node in view.nodes {
        if kind(node) != "Call" {
            continue;
        }
        let func = child(node, "func");
        let (target, escape) = if allocations
            && kind(func) == "Attribute"
            && s(func, "attr") == "__new__"
            && let [first, ..] = items(node, "args")
            && kind(first) == "Name"
            && (syms.only(child(func, "value"), "builtins.object")
                || (kind(child(func, "value")) == "Name"
                    && s(child(func, "value"), "id") == s(first, "id")))
        {
            (first, Escape::Allocate)
        } else if matches!(
            syms.only_str(func),
            Some("typing.cast" | "typing_extensions.cast")
        ) && let [ty, value] = items(node, "args")
        {
            if nulls && kind(value) == "Constant" && value["value"].is_null() {
                if matches!(
                    syms.only_str(ty),
                    Some("typing.Any" | "typing_extensions.Any")
                ) {
                    report(
                        file.filename,
                        node.position().unwrap_or((1, 0)),
                        Escape::Null,
                        "Any",
                        out,
                    );
                    continue;
                }
                (ty, Escape::Null)
            } else if literals && !test && !file.has_layer(&["core"]) {
                if literal(ty, syms) {
                    report(
                        file.filename,
                        node.position().unwrap_or((1, 0)),
                        Escape::Literal,
                        "Literal",
                        out,
                    );
                    continue;
                }
                (ty, Escape::Literal)
            } else {
                continue;
            }
        } else {
            continue;
        };
        if !matches!(kind(target), "Name" | "Attribute") {
            continue;
        }
        let qualified = match syms.only_str(target) {
            Some(name) if name.contains('.') && !name.starts_with("builtins.") => name.into(),
            Some("?")
                if kind(target) == "Name"
                    && let Some(module) = file.module =>
            {
                format!("{module}.{}", s(target, "id")).into()
            }
            _ => continue,
        };
        let (line, column) = node.position().unwrap_or((1, 0));
        deferred.escapes.push(Candidate {
            line,
            column,
            target: qualified,
            escape,
        });
    }
}

fn report(filename: &str, pos: (usize, usize), escape: Escape, name: &str, out: &mut Vec<Finding>) {
    let (code, message) = match escape {
        Escape::Literal => (
            "LIT218",
            format!("cast to '{name}' skips validation, narrow the value at its boundary"),
        ),
        Escape::Null => (
            "LIT315",
            format!(
                "casting None to '{name}' hides a missing test dependency, pass None directly or supply a fake"
            ),
        ),
        Escape::Allocate => (
            "LIT316",
            format!(
                "direct __new__ bypasses '{name}' initialization, use a constructor or fixture factory"
            ),
        ),
    };
    out.push(finding_at(
        filename,
        pos.0,
        pos.1,
        code,
        message,
        Some(name.into()),
    ));
}

pub(super) fn check(file: &Source, ws: &Workspace, out: &mut Vec<Finding>) {
    for case in &file.deferred_local.escapes {
        let Some((module, name)) = case.target.rsplit_once('.') else {
            continue;
        };
        if ws.ambiguous_module(module) {
            continue;
        }
        let Some(src) = ws.module_source(module) else {
            continue;
        };
        let matches = match case.escape {
            Escape::Literal => src
                .deferred_local
                .literal_aliases
                .iter()
                .any(|n| n.as_ref() == name),
            Escape::Null | Escape::Allocate => src.top_defs.iter().any(|d| {
                d.name.as_ref() == name && matches!(d.kind, crate::model::TopDefKind::Class { .. })
            }),
        };
        if matches {
            report(
                &file.filename,
                (case.line, case.column),
                case.escape,
                name,
                out,
            );
        }
    }
}
