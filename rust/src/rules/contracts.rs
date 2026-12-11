use super::*;
use annotations::Aliases;

pub(super) fn check(
    file: &FileContext<'_>,
    policy: &Policy,
    view: &annotations::View,
    out: &mut Vec<Finding>,
) {
    let core = file.has_layer(&["core"]);
    let outer = file.has_layer(&["shell", "adapter"]);
    if !core && !outer && !file.has_layer(&["port"]) {
        return;
    }
    let (tree, syms, aliases) = (view.tree, view.syms, &view.aliases);
    if policy.typing {
        if outer {
            api(file, out);
        } else {
            for &n in file.nodes {
                if kind(n) == "TypeIgnore"
                    || items(n, "decorator_list").iter().any(|d| {
                        file.symbols.any(d, |v| {
                            matches!(
                                v,
                                "typing.no_type_check" | "typing_extensions.no_type_check"
                            )
                        })
                    })
                {
                    add(
                        out,
                        file,
                        n,
                        "LIT210",
                        "avoid blanket type suppression; fix the annotation or name the specific diagnostic",
                    );
                }
            }
        }
    }
    for stmt in items(tree, "body") {
        if core && kind(stmt) == "ClassDef" && (policy.record_style || policy.domain_modeling) {
            record(file, policy, stmt, syms, out);
        }
        if !matches!(kind(stmt), "FunctionDef" | "AsyncFunctionDef") {
            continue;
        }
        if core && policy.typing {
            union_matches(file, tree, stmt, aliases, syms, out);
        }
        if s(stmt, "name").starts_with('_') {
            continue;
        }
        if core && policy.immutable_signatures {
            for arg in parameters(stmt) {
                signature(
                    file,
                    arg,
                    child(arg, "annotation"),
                    false,
                    aliases,
                    syms,
                    out,
                );
            }
            signature(file, stmt, child(stmt, "returns"), true, aliases, syms, out);
        }
        if policy.domain_modeling {
            if core {
                ambiguous_args(file, stmt, out);
                let ret = child(stmt, "returns");
                if kind(ret) == "Subscript"
                    && syms.any(child(ret, "value"), |v| {
                        matches!(v, "builtins.tuple" | "typing.Tuple")
                    })
                    && let [flag, payload] = items(child(ret, "slice"), "elts")
                    && syms.only(flag, "builtins.bool")
                    && optional(payload, syms)
                {
                    add(
                        out,
                        file,
                        stmt,
                        "LIT409",
                        "replace the boolean and optional payload pair with named result variants",
                    );
                }
            }
            if core || file.has_layer(&["shell"]) {
                decisions(file, tree, stmt, syms, core, out);
            }
        }
    }
}

fn api(file: &FileContext<'_>, out: &mut Vec<Finding>) {
    let receivers = strict::method_receivers(file.nodes, file.symbols);
    for top in items(file.tree, "body") {
        if s(top, "name").starts_with('_') {
            continue;
        }
        let defs = if kind(top) == "ClassDef" {
            items(top, "body")
        } else {
            std::slice::from_ref(top)
        };
        for def in defs {
            if !matches!(kind(def), "FunctionDef" | "AsyncFunctionDef")
                || s(def, "name").starts_with('_')
            {
                continue;
            }
            let args = child(def, "args");
            let mut missing: Vec<_> = parameters(def)
                .into_iter()
                .chain([child(args, "vararg"), child(args, "kwarg")])
                .filter(|a| {
                    !a.is_null()
                        && child(a, "annotation").is_null()
                        && !receivers.contains(&ast::id(a))
                })
                .map(|a| s(a, "arg"))
                .collect();
            if child(def, "returns").is_null() {
                missing.push("return");
            }
            if !missing.is_empty() {
                add(
                    out,
                    file,
                    def,
                    "LIT217",
                    format!(
                        "annotate public API '{}' ({})",
                        s(def, "name"),
                        missing.join(", ")
                    ),
                );
            }
        }
    }
}

fn signature<'a>(
    file: &FileContext<'_>,
    owner: &Node,
    ann: &'a Node,
    output: bool,
    aliases: &Aliases<'a>,
    syms: &symbols::Symbols,
    out: &mut Vec<Finding>,
) {
    let mut opaque = false;
    let mut mutable = false;
    aliases.visit_data(ann, syms, &mut |n| {
        if kind(n) != "Subscript" {
            return;
        }
        let base = child(n, "value");
        mutable |= simple::mutable(syms, base);
        if syms.any(base, |v| {
            matches!(
                v,
                "builtins.dict" | "typing.Dict" | "typing.Mapping" | "collections.abc.Mapping"
            )
        }) && let [key, value] = items(child(n, "slice"), "elts")
            && syms.only(key, "builtins.str")
            && syms.only(value, "builtins.object")
        {
            opaque = true;
        }
    });
    if opaque {
        add(
            out,
            file,
            owner,
            "LIT213",
            "model string-keyed object payloads as typed records at the boundary",
        );
    } else if mutable {
        if output {
            add(
                out,
                file,
                owner,
                "LIT215",
                "return immutable collections from public core functions",
            );
        } else {
            add(
                out,
                file,
                owner,
                "LIT214",
                "accept a read-only collection interface in public core functions",
            );
        }
    }
}

fn ambiguous_args(file: &FileContext<'_>, def: &Node, out: &mut Vec<Finding>) {
    let args = child(def, "args");
    let mut seen = HashMap::new();
    for a in items(args, "posonlyargs").iter().chain(items(args, "args")) {
        let ann = child(a, "annotation");
        if kind(ann) == "Name"
            && let Some(prev) = seen.insert(s(ann, "id"), s(a, "arg"))
        {
            add(
                out,
                file,
                a,
                "LIT407",
                format!(
                    "'{prev}' and '{}' both take {}; make them keyword-only",
                    s(a, "arg"),
                    s(ann, "id")
                ),
            );
            break;
        }
    }
}

fn keyword<'a>(call: &'a Node, name: &str) -> Option<&'a Node> {
    items(call, "keywords")
        .iter()
        .find(|kw| s(kw, "arg") == name)
        .map(|kw| child(kw, "value"))
}

fn optional(ann: &Node, syms: &symbols::Symbols) -> bool {
    (kind(ann) == "BinOp"
        && kind(child(ann, "op")) == "BitOr"
        && ["left", "right"].iter().any(|k| {
            let v = child(ann, k);
            kind(v) == "Constant" && child(v, "value").is_null()
        }))
        || (kind(ann) == "Subscript" && syms.only(child(ann, "value"), "typing.Optional"))
}

fn record(
    file: &FileContext<'_>,
    policy: &Policy,
    cls: &Node,
    syms: &symbols::Symbols,
    out: &mut Vec<Finding>,
) {
    let Some(dec) = items(cls, "decorator_list").iter().find(|d| {
        syms.only(
            if kind(d) == "Call" {
                child(d, "func")
            } else {
                d
            },
            "dataclasses.dataclass",
        )
    }) else {
        return;
    };
    let flag = |name| keyword(dec, name).and_then(|v| v["value"].as_bool());
    let mut kw = flag("kw_only") == Some(true);
    let mut positional = false;
    let mut success = false;
    let mut failure = false;
    let mut custom_init = flag("init") == Some(false);
    for field in items(cls, "body") {
        if kind(field) == "FunctionDef" && s(field, "name") == "__init__" {
            custom_init = true;
        }
        if kind(field) != "AnnAssign" {
            continue;
        }
        let ann = child(field, "annotation");
        if syms.only(ann, "dataclasses.KW_ONLY") {
            kw = true;
            continue;
        }
        if syms.only(child(ann, "value"), "typing.ClassVar") {
            continue;
        }
        let name = s(child(field, "target"), "id");
        success |=
            matches!(name, "success" | "ok" | "succeeded") && syms.only(ann, "builtins.bool");
        failure |= matches!(name, "error" | "failure" | "error_message") && optional(ann, syms);
        let value = child(field, "value");
        if syms.only(child(value, "func"), "dataclasses.field") {
            if keyword(value, "init").and_then(|v| v["value"].as_bool()) == Some(false) {
                continue;
            }
            positional |= !keyword(value, "kw_only")
                .and_then(|v| v["value"].as_bool())
                .unwrap_or(kw);
        } else {
            positional |= !kw;
        }
    }
    if policy.record_style {
        if positional && !custom_init {
            add(
                out,
                file,
                cls,
                "LIT408",
                "declare keyword-only dataclass fields with kw_only=True",
            );
        }
        if flag("slots") != Some(true)
            && !items(cls, "body").iter().any(|n| {
                items(n, "targets")
                    .iter()
                    .any(|t| s(t, "id") == "__slots__")
            })
        {
            add(out, file, cls, "LIT410", "use slots=True for core records");
        }
    }
    if policy.domain_modeling && success && failure {
        add(
            out,
            file,
            cls,
            "LIT413",
            "replace the success flag and optional error with separate result variants",
        );
    }
}

// Restrict decisions to direct tests of parameters. Nested functions and
// reassigned variables require their own scope and narrowing information.
fn decisions(
    file: &FileContext<'_>,
    tree: &Node,
    def: &Node,
    syms: &symbols::Symbols,
    core: bool,
    out: &mut Vec<Finding>,
) {
    let args = parameters(def);
    for stmt in items(def, "body") {
        if kind(stmt) != "If" {
            continue;
        }
        let test = child(stmt, "test");
        if core {
            if kind(test) != "Compare"
                || !matches!(items(test, "ops").first().map(kind), Some("Eq" | "NotEq"))
            {
                continue;
            }
            let [right] = items(test, "comparators") else {
                continue;
            };
            let left = child(test, "left");
            let (param, string) = if kind(left) == "Name" {
                (left, right)
            } else {
                (right, left)
            };
            if kind(string) != "Constant" || !string["value"].is_string() {
                continue;
            }
            let Some(a) = args.iter().find(|a| s(a, "arg") == s(param, "id")) else {
                continue;
            };
            let name = s(child(a, "annotation"), "id");
            if items(tree, "body").iter().any(|cls| {
                kind(cls) == "ClassDef"
                    && s(cls, "name") == name
                    && items(cls, "bases")
                        .iter()
                        .any(|b| syms.any(b, |v| matches!(v, "enum.StrEnum" | "enum.Enum")))
            }) {
                add(
                    out,
                    file,
                    test,
                    "LIT411",
                    format!("compare against a {name} member instead of a string"),
                );
            }
        } else {
            let flag = if kind(child(test, "op")) == "Not" {
                child(test, "operand")
            } else {
                test
            };
            if kind(flag) == "Name"
                && args.iter().any(|a| {
                    s(a, "arg") == s(flag, "id")
                        && syms.only(child(a, "annotation"), "builtins.bool")
                })
            {
                add(
                    out,
                    file,
                    test,
                    "LIT412",
                    format!(
                        "replace branching flag '{}' with an explicit policy or separate actions",
                        s(flag, "id")
                    ),
                );
            }
        }
    }
}

fn union_matches<'a>(
    file: &FileContext<'_>,
    tree: &Node,
    def: &'a Node,
    aliases: &Aliases<'a>,
    syms: &symbols::Symbols,
    out: &mut Vec<Finding>,
) {
    // A leading match avoids assumptions about earlier narrowing and assignments.
    let Some(stmt) = items(def, "body")
        .iter()
        .find(|n| !(kind(n) == "Expr" && child(n, "value")["value"].is_string()))
    else {
        return;
    };
    if kind(stmt) != "Match" {
        return;
    }
    let subject = s(child(stmt, "subject"), "id");
    let Some(arg) = parameters(def).into_iter().find(|a| s(a, "arg") == subject) else {
        return;
    };
    let mut variants = BTreeSet::new();
    let mut pending = vec![child(arg, "annotation")];
    let mut seen = HashSet::new();
    while let Some(n) = pending.pop() {
        if let Some(value) = aliases.get(n) {
            if seen.insert(ast::id(value)) {
                pending.push(value);
            }
        } else if kind(n) == "BinOp" && kind(child(n, "op")) == "BitOr" {
            pending.extend([child(n, "left"), child(n, "right")]);
        } else if kind(n) == "Subscript" && syms.only(child(n, "value"), "typing.Union") {
            pending.extend(items(child(n, "slice"), "elts"));
        } else if kind(n) == "Name"
            && items(tree, "body")
                .iter()
                .any(|c| kind(c) == "ClassDef" && s(c, "name") == s(n, "id"))
        {
            variants.insert(s(n, "id"));
        } else {
            return;
        }
    }
    if variants.len() < 2 {
        return;
    }
    let mut fallback = false;
    for case in items(stmt, "cases") {
        if !child(case, "guard").is_null() {
            continue;
        }
        let mut patterns = vec![child(case, "pattern")];
        while let Some(p) = patterns.pop() {
            match kind(p) {
                "MatchOr" => patterns.extend(items(p, "patterns")),
                "MatchAs" if !child(p, "pattern").is_null() => patterns.push(child(p, "pattern")),
                "MatchClass"
                    if items(p, "patterns")
                        .iter()
                        .chain(items(p, "kwd_patterns"))
                        .all(|pat| kind(pat) == "MatchAs" && child(pat, "pattern").is_null()) =>
                {
                    variants.remove(s(child(p, "cls"), "id"));
                }
                "MatchAs" => {
                    let checked = if let [expr] = items(case, "body") {
                        let call = child(expr, "value");
                        matches!(kind(expr), "Expr" | "Return")
                            && kind(call) == "Call"
                            && syms.any(child(call, "func"), |v| {
                                matches!(
                                    v,
                                    "typing.assert_never" | "typing_extensions.assert_never"
                                )
                            })
                            && matches!(items(call,"args"),[arg] if kind(arg)=="Name" && (s(arg,"id")==subject || s(arg,"id")==s(child(case,"pattern"),"name")))
                    } else {
                        false
                    };
                    fallback = !checked;
                }
                // Refutable class patterns can collectively cover a variant.
                _ => return,
            }
        }
    }
    if !variants.is_empty() || fallback {
        let detail = if variants.is_empty() {
            "replace catch-all with assert_never".into()
        } else {
            format!(
                "explicitly handle {}",
                variants.into_iter().collect::<Vec<_>>().join(", ")
            )
        };
        add(
            out,
            file,
            stmt,
            "LIT216",
            format!("closed union match: {detail}"),
        );
    }
}
