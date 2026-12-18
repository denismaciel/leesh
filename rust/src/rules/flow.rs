use super::*;

/// Ways to leave an exception handler without propagating an error.
/// Keep loop exits separate so a break in a nested loop can precede a re-raise.
#[derive(Clone, Copy, Default)]
struct Exits {
    next: bool,
    returns: bool,
    breaks: bool,
    continues: bool,
}

impl Exits {
    const NEXT: Self = Self {
        next: true,
        returns: false,
        breaks: false,
        continues: false,
    };

    fn union(self, other: Self) -> Self {
        Self {
            next: self.next || other.next,
            returns: self.returns || other.returns,
            breaks: self.breaks || other.breaks,
            continues: self.continues || other.continues,
        }
    }

    fn then(self, other: Self) -> Self {
        if self.next {
            Self {
                next: false,
                ..self
            }
            .union(other)
        } else {
            self
        }
    }
}

pub(super) fn can_swallow(body: &[Node]) -> bool {
    let exits = block(body);
    exits.next || exits.returns || exits.breaks || exits.continues
}

fn block(body: &[Node]) -> Exits {
    let mut exits = Exits::NEXT;
    for stmt in body {
        if !exits.next {
            break;
        }
        exits = exits.then(statement(stmt));
    }
    exits
}

fn statement(stmt: &Node) -> Exits {
    let body = || block(items(stmt, "body"));
    let otherwise = || block(items(stmt, "orelse"));
    match kind(stmt) {
        "Raise" => Exits::default(),
        "Return" => Exits {
            returns: true,
            ..Exits::default()
        },
        "Break" => Exits {
            breaks: true,
            ..Exits::default()
        },
        "Continue" => Exits {
            continues: true,
            ..Exits::default()
        },
        "If" => match child(stmt, "test")["value"].as_bool() {
            Some(true) => body(),
            Some(false) => otherwise(),
            None => body().union(otherwise()),
        },
        "Match" => {
            let mut exits = Exits::default();
            for case in items(stmt, "cases") {
                exits = exits.union(block(items(case, "body")));
                let pattern = child(case, "pattern");
                if child(case, "guard").is_null()
                    && kind(pattern) == "MatchAs"
                    && child(pattern, "pattern").is_null()
                {
                    return exits;
                }
            }
            exits.union(Exits::NEXT)
        }
        "Try" | "TryStar" => {
            let mut exits = body().then(otherwise());
            for handler in items(stmt, "handlers") {
                exits = exits.union(block(items(handler, "body")));
            }
            // A terminating finally overrides even a pending return or raise.
            let cleanup = block(items(stmt, "finalbody"));
            cleanup.then(exits)
        }
        "For" | "AsyncFor" | "While" => {
            let inner = body();
            let broken = Exits {
                next: inner.breaks,
                returns: inner.returns,
                breaks: false,
                continues: false,
            };
            if kind(stmt) == "While" && child(stmt, "test")["value"].as_bool() == Some(true) {
                broken
            } else {
                broken.union(otherwise())
            }
        }
        // __exit__ can suppress a raise.
        "With" | "AsyncWith" => body().union(Exits::NEXT),
        _ => Exits::NEXT,
    }
}

pub(super) fn check(file: &FileContext<'_>, out: &mut Vec<Finding>) {
    if file.layer().is_empty() || file.has_layer(&["marker", "test"]) {
        return;
    }
    let edge = file.has_layer(&["boundary", "router", "adapter"]);
    for &node in file.nodes {
        if edge && matches!(kind(node), "FunctionDef" | "AsyncFunctionDef") {
            check_input_assertion(file, node, out);
        }
        match kind(node) {
            "ExceptHandler" => {
                for stmt in items(node, "body") {
                    check_chaining(file, stmt, s(node, "name"), out);
                }
            }
            "Call"
                if file.symbols.only(child(node, "func"), "builtins.zip")
                    && (items(node, "args").len() >= 2
                        || items(node, "args").iter().any(|arg| kind(arg) == "Starred"))
                    && !items(node, "keywords")
                        .iter()
                        .any(|kw| matches!(s(kw, "arg"), "" | "strict")) =>
            {
                add(
                    out,
                    file,
                    node,
                    "LIT311",
                    "zip silently truncates unequal inputs; pass strict=True or explicitly choose strict=False",
                );
            }
            "FunctionDef" | "AsyncFunctionDef" if implicit_return(file, node) => {
                add(
                    out,
                    file,
                    node,
                    "LIT312",
                    format!(
                        "'{}' can implicitly return None; return a value or raise on every path",
                        s(node, "name")
                    ),
                );
            }
            _ => {}
        }
    }
    // Core and port already prohibit these calls under LIT202.
    if !file.has_layer(&["core", "port"]) {
        check_import_io(file, file.tree, out);
    }
}

fn check_chaining(file: &FileContext<'_>, node: &Node, caught: &str, out: &mut Vec<Finding>) {
    match kind(node) {
        // Nested handlers get their own check with their own exception name.
        "ExceptHandler" | "FunctionDef" | "AsyncFunctionDef" | "ClassDef" => {}
        "Raise" => {
            let exc = child(node, "exc");
            if !exc.is_null()
                && child(node, "cause").is_null()
                && !(kind(exc) == "Name" && s(exc, "id") == caught)
            {
                add(
                    out,
                    file,
                    node,
                    "LIT310",
                    "chain translated exceptions with 'raise ... from exc' or explicitly use 'from None'",
                );
            }
        }
        _ => for_each_child(node, |c| check_chaining(file, c, caught, out)),
    }
}

// Limit this check to known non-nullable results and simple branches. Terminal
// calls can be NoReturn, and an apparently incomplete match may be exhaustive.
fn implicit_return(file: &FileContext<'_>, func: &Node) -> bool {
    let annotation = child(func, "returns");
    let ty = if kind(annotation) == "Subscript" {
        child(annotation, "value")
    } else {
        annotation
    };
    if !matches!(
        file.symbols.only_str(ty),
        Some(
            "builtins.int"
                | "builtins.bool"
                | "builtins.float"
                | "builtins.str"
                | "builtins.bytes"
                | "builtins.list"
                | "builtins.dict"
                | "builtins.set"
                | "builtins.tuple"
                | "builtins.frozenset"
        )
    ) {
        return false;
    }
    let body = items(func, "body");
    if !body.last().is_some_and(|stmt| kind(stmt) == "If") || !simple_branches(body) {
        return false;
    }
    let exits = block(body);
    exits.next && exits.returns
}

fn simple_branches(body: &[Node]) -> bool {
    body.iter().all(|stmt| match kind(stmt) {
        "If" => simple_branches(items(stmt, "body")) && simple_branches(items(stmt, "orelse")),
        "Return" | "Raise" | "Pass" | "Assign" | "AnnAssign" | "AugAssign" => true,
        "Expr" => kind(child(stmt, "value")) == "Constant",
        _ => false,
    })
}

fn check_import_io(file: &FileContext<'_>, node: &Node, out: &mut Vec<Finding>) {
    match kind(node) {
        "FunctionDef" | "AsyncFunctionDef" | "Lambda" => {
            let args = child(node, "args");
            for expr in items(node, "decorator_list")
                .iter()
                .chain(items(args, "defaults"))
                .chain(items(args, "kw_defaults"))
            {
                check_import_io(file, expr, out);
            }
            return;
        }
        "GeneratorExp" => {
            // Generator bodies are lazy. Only the outermost iterable is eager.
            if let Some(first) = items(node, "generators").first() {
                check_import_io(file, child(first, "iter"), out);
            }
            return;
        }
        "If" if dead_code_local::is_main_guard(node)
            || file.symbols.any(child(node, "test"), |name| {
                matches!(
                    name,
                    "typing.TYPE_CHECKING" | "typing_extensions.TYPE_CHECKING"
                )
            })
            || child(node, "test")["value"].as_bool() == Some(false) =>
        {
            for stmt in items(node, "orelse") {
                check_import_io(file, stmt, out);
            }
            return;
        }
        "TypeAlias" => return,
        "AnnAssign" => {
            check_import_io(file, child(node, "value"), out);
            return;
        }
        "Call" if file.symbols.all(child(node, "func"), eager_io) => {
            let text = file.symbols.joined(child(node, "func"));
            out.push(finding(
                file,
                node,
                "LIT313",
                format!("{text} performs I/O during import; defer it to a function"),
                Some(text),
            ));
        }
        _ => {}
    }
    for_each_child(node, |c| check_import_io(file, c, out));
}

// effects::io also covers references to client types, logger factories and
// entire packages. At import time require a known operation, not a namespace.
fn eager_io(name: &str) -> bool {
    let (module, member) = name.rsplit_once('.').unwrap_or_default();
    match module {
        "pathlib.Path" | "pathlib.PosixPath" | "pathlib.WindowsPath" => {
            // Path setup (e.g. Path(__file__).resolve()) and lazy traversal
            // are common import-time declarations. Focus on reads and writes.
            effects::PATH_EFFECTS.contains(&member)
                && !matches!(
                    member,
                    "absolute"
                        | "cwd"
                        | "expanduser"
                        | "home"
                        | "resolve"
                        | "glob"
                        | "rglob"
                        | "iterdir"
                        | "walk"
                )
        }
        "requests" | "httpx" => matches!(
            member,
            "get" | "put" | "post" | "patch" | "delete" | "head" | "options" | "request"
        ),
        "subprocess" => matches!(
            member,
            "run"
                | "Popen"
                | "call"
                | "check_call"
                | "check_output"
                | "getoutput"
                | "getstatusoutput"
        ),
        _ => matches!(
            name,
            "builtins.open"
                | "builtins.print"
                | "builtins.input"
                | "io.open"
                | "io.FileIO"
                | "io.open_code"
                | "urllib.request.urlopen"
                | "socket.create_connection"
                | "sqlite3.connect"
                | "psycopg.connect"
                | "psycopg2.connect"
                | "os.listdir"
                | "os.scandir"
                | "os.system"
                | "os.stat"
                | "os.mkdir"
                | "os.makedirs"
                | "os.remove"
                | "os.unlink"
                | "os.replace"
                | "os.rename"
        ),
    }
}

// Only inspect the first executable statement. Assertions on already-parsed
// values further into the function may be legitimate internal invariants.
fn check_input_assertion(file: &FileContext<'_>, func: &Node, out: &mut Vec<Finding>) {
    let Some(stmt) = items(func, "body")
        .iter()
        .find(|stmt| !(kind(stmt) == "Expr" && child(stmt, "value")["value"].is_string()))
    else {
        return;
    };
    if kind(stmt) != "Assert" {
        return;
    }
    let test = child(stmt, "test");
    if !file
        .symbols
        .only(child(test, "func"), "builtins.isinstance")
    {
        return;
    }
    let [value, _] = items(test, "args") else {
        return;
    };
    if kind(value) == "Name"
        && parameters(func).iter().any(|a| {
            s(a, "arg") == s(value, "id")
                && file.symbols.any(child(a, "annotation"), |v| {
                    matches!(
                        v,
                        "builtins.object" | "typing.Any" | "typing_extensions.Any"
                    )
                })
        })
    {
        add(
            out,
            file,
            stmt,
            "LIT314",
            "assertions can be disabled; parse the input or reject it explicitly",
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exits_distinguishes_break_from_continue() {
        let cont_raises =
            ast::parse("for x in xs:\n    if x:\n        continue\n    raise\nelse:\n    raise\n")
                .unwrap();
        assert!(!can_swallow(items(&cont_raises, "body")));

        let while_cont = ast::parse("while True:\n    continue\n").unwrap();
        assert!(!can_swallow(items(&while_cont, "body")));

        let brk_swallows =
            ast::parse("for x in xs:\n    if x:\n        break\nelse:\n    raise\n").unwrap();
        assert!(can_swallow(items(&brk_swallows, "body")));

        let outer_cont = ast::parse("continue\n").unwrap();
        assert!(can_swallow(items(&outer_cont, "body")));
    }
}
