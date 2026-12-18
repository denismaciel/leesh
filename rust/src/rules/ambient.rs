use super::*;

const STATEFUL_LAYERS: &[&str] = &["core", "port", "shell", "adapter", "router"];
const STATEFUL_CONSTRUCTORS: &[&str] = &[
    "aiohttp.ClientSession",
    "aiohttp.client.ClientSession",
    "asyncio.Event",
    "asyncio.Lock",
    "asyncio.Queue",
    "asyncio.Semaphore",
    "boto3.client",
    "boto3.resource",
    "builtins.bytearray",
    "builtins.dict",
    "builtins.iter",
    "builtins.list",
    "builtins.set",
    "collections.ChainMap",
    "collections.Counter",
    "collections.OrderedDict",
    "collections.defaultdict",
    "collections.deque",
    "httpx.AsyncClient",
    "httpx.Client",
    "itertools.count",
    "itertools.cycle",
    "queue.LifoQueue",
    "queue.PriorityQueue",
    "queue.Queue",
    "redis.Redis",
    "redis.asyncio.Redis",
    "requests.Session",
    "requests.sessions.Session",
    "threading.BoundedSemaphore",
    "threading.Condition",
    "threading.Event",
    "threading.Lock",
    "threading.RLock",
    "threading.Semaphore",
    "types.SimpleNamespace",
];
const CACHE_DECORATORS: &[&str] = &["functools.cache", "functools.lru_cache"];

fn collect_scope<'a>(n: &'a Node, out: &mut Vec<&'a Node>) {
    out.push(n);
    if !matches!(
        kind(n),
        "FunctionDef" | "AsyncFunctionDef" | "ClassDef" | "Lambda"
    ) {
        for_each_child(n, |c| collect_scope(c, out));
    }
}

fn collect_locals<'a>(n: &'a Node, result: &mut HashSet<&'a str>) {
    match kind(n) {
        "Name" if kind(child(n, "ctx")) == "Store" => {
            result.insert(s(n, "id"));
        }
        "ExceptHandler" | "MatchAs" | "MatchStar" => {
            let name = s(n, "name");
            if !name.is_empty() {
                result.insert(name);
            }
        }
        "MatchMapping" => {
            let rest = s(n, "rest");
            if !rest.is_empty() {
                result.insert(rest);
            }
        }
        "FunctionDef" | "AsyncFunctionDef" | "ClassDef" => {
            result.insert(s(n, "name"));
            return;
        }
        "Lambda" | "ListComp" | "SetComp" | "DictComp" | "GeneratorExp" => return,
        "Import" | "ImportFrom" => {
            let is_import = kind(n) == "Import";
            for a in items(n, "names") {
                let asname = s(a, "asname");
                let name = if !asname.is_empty() {
                    asname
                } else if is_import {
                    s(a, "name").split('.').next().unwrap_or("")
                } else {
                    s(a, "name")
                };
                result.insert(name);
            }
            return;
        }
        _ => (),
    }
    for_each_child(n, |c| collect_locals(c, result));
}

fn collect_stored<'a>(n: &'a Node, out: &mut Vec<&'a str>) {
    if kind(n) == "Name" {
        if kind(child(n, "ctx")) == "Store" {
            out.push(s(n, "id"));
        }
        return;
    }
    for_each_child(n, |c| collect_stored(c, out));
}

#[allow(clippy::too_many_arguments)]
fn check_scope_names<'a>(
    node: &'a Node,
    file: &FileContext<'_>,
    external: &HashSet<&'a str>,
    globals: &HashSet<&'a str>,
    check_globals: bool,
    shadowed: &mut HashSet<&'a str>,
    out: &mut Vec<Finding>,
) {
    match kind(node) {
        "FunctionDef" | "AsyncFunctionDef" | "ClassDef" | "Lambda" => return,
        "ListComp" | "SetComp" | "DictComp" | "GeneratorExp" => {
            let mut added: Vec<&'a str> = Vec::new();
            for gen_ in items(node, "generators") {
                check_scope_names(
                    child(gen_, "iter"),
                    file,
                    external,
                    globals,
                    check_globals,
                    shadowed,
                    out,
                );
                let mut target_names = Vec::new();
                collect_stored(child(gen_, "target"), &mut target_names);
                for name in target_names {
                    if shadowed.insert(name) {
                        added.push(name);
                    }
                }
                for cond in items(gen_, "ifs") {
                    check_scope_names(cond, file, external, globals, check_globals, shadowed, out);
                }
            }
            if kind(node) == "DictComp" {
                check_scope_names(
                    child(node, "key"),
                    file,
                    external,
                    globals,
                    check_globals,
                    shadowed,
                    out,
                );
                check_scope_names(
                    child(node, "value"),
                    file,
                    external,
                    globals,
                    check_globals,
                    shadowed,
                    out,
                );
            } else {
                check_scope_names(
                    child(node, "elt"),
                    file,
                    external,
                    globals,
                    check_globals,
                    shadowed,
                    out,
                );
            }
            for name in added {
                shadowed.remove(name);
            }
            return;
        }
        "Name" => {
            let name = s(node, "id");
            let ctx = kind(child(node, "ctx"));
            if (ctx == "Store" || ctx == "Del") && external.contains(name) {
                add(
                    out,
                    file,
                    node,
                    "LIT203",
                    format!("write to global/nonlocal '{name}'; return the updated state instead"),
                );
            } else if check_globals
                && ctx == "Load"
                && globals.contains(name)
                && !shadowed.contains(name)
            {
                add(
                    out,
                    file,
                    node,
                    "LIT203",
                    format!(
                        "mutable module state '{name}'; use an immutable constant or pass a snapshot"
                    ),
                );
            }
            return;
        }
        _ => {}
    }
    for_each_child(node, |c| {
        check_scope_names(c, file, external, globals, check_globals, shadowed, out);
    });
}

fn locals_in_body<'a>(body: &'a [Node], result: &mut HashSet<&'a str>) {
    for n in body {
        collect_locals(n, result);
    }
}

pub(super) fn check(file: &FileContext<'_>, out: &mut Vec<Finding>) {
    if !file.has_layer(STATEFUL_LAYERS) {
        return;
    }
    let inner = file.has_layer(&["core", "port"]);
    let is_core = file.has_layer(&["core"]);

    let mut globals: HashSet<&str> = HashSet::new();
    for st in items(file.tree, "body") {
        let sk = kind(st);
        if sk != "Assign" && sk != "AnnAssign" {
            continue;
        }
        let v = child(st, "value");
        let vk = kind(v);
        let is_stateful = matches!(
            vk,
            "List" | "Dict" | "Set" | "ListComp" | "DictComp" | "SetComp"
        ) || (vk == "Call"
            && file
                .symbols
                .only_str(child(v, "func"))
                .is_some_and(|n| STATEFUL_CONSTRUCTORS.contains(&n)));
        if is_stateful {
            if sk == "Assign" {
                for t in items(st, "targets") {
                    if kind(t) == "Name" {
                        globals.insert(s(t, "id"));
                    }
                }
            } else {
                let t = child(st, "target");
                if kind(t) == "Name" {
                    globals.insert(s(t, "id"));
                }
            }
        }
    }

    // Only build parent map when mutable module globals exist.
    let parents: Option<HashMap<usize, &Node>> = if !globals.is_empty() {
        let mut map = HashMap::with_capacity(file.nodes.len());
        for &n in file.nodes {
            for_each_child(n, |c| {
                map.insert(ast::id(c), n);
            });
        }
        Some(map)
    } else {
        None
    };

    let mut localnodes: Vec<&Node> = Vec::new();
    let mut external: HashSet<&str> = HashSet::new();
    let mut shadowed: HashSet<&str> = HashSet::new();

    for &n in file.nodes {
        if inner
            && loaded(file, n)
            && !file.symbols.is_unknown(n)
            && file.symbols.all(n, effects::ambient)
        {
            let text = file.symbols.joined(n);
            out.push(finding(
                file,
                n,
                "LIT203",
                format!(
                    "{text} uses ambient state; pass an explicit value or policy into the core"
                ),
                Some(text),
            ));
        }
        let k = kind(n);
        if !matches!(k, "FunctionDef" | "AsyncFunctionDef" | "Lambda") {
            continue;
        }
        if !is_core && k != "Lambda" {
            for dec in items(n, "decorator_list") {
                let target = if kind(dec) == "Call" {
                    child(dec, "func")
                } else {
                    dec
                };
                if !file.symbols.is_unknown(target)
                    && file.symbols.all(target, |v| CACHE_DECORATORS.contains(&v))
                {
                    let text = file.symbols.joined(target);
                    out.push(finding(
                        file,
                        dec,
                        "LIT203",
                        format!(
                            "{text} caches process-wide state; pass explicit state or cache at a boundary"
                        ),
                        Some(text),
                    ));
                }
            }
        }
        localnodes.clear();
        if k == "Lambda" {
            collect_scope(child(n, "body"), &mut localnodes);
        } else {
            for stmt in items(n, "body") {
                collect_scope(stmt, &mut localnodes);
            }
        }
        external.clear();
        for &ln in &localnodes {
            let lk = kind(ln);
            if lk == "Global" || (inner && lk == "Nonlocal") {
                for name_node in items(ln, "names") {
                    if let Some(name) = name_node.as_str() {
                        external.insert(name);
                    }
                }
            }
        }
        let check_globals = !globals.is_empty();
        if !check_globals && external.is_empty() {
            continue;
        }
        if check_globals {
            shadowed.clear();
            if k != "Lambda" {
                locals_in_body(items(n, "body"), &mut shadowed);
            }
            let args = child(n, "args");
            for a in items(args, "posonlyargs")
                .iter()
                .chain(items(args, "args"))
                .chain(items(args, "kwonlyargs"))
            {
                shadowed.insert(s(a, "arg"));
            }
            for variadic in [child(args, "vararg"), child(args, "kwarg")] {
                if !variadic.is_null() {
                    shadowed.insert(s(variadic, "arg"));
                }
            }
            if let Some(ref parents) = parents {
                let mut child_id = ast::id(n);
                let mut parent = parents.get(&child_id);
                while let Some(&p) = parent {
                    let pk = kind(p);
                    if matches!(pk, "FunctionDef" | "AsyncFunctionDef" | "Lambda") {
                        let pa = child(p, "args");
                        for a in items(pa, "posonlyargs")
                            .iter()
                            .chain(items(pa, "args"))
                            .chain(items(pa, "kwonlyargs"))
                        {
                            shadowed.insert(s(a, "arg"));
                        }
                        for variadic in [child(pa, "vararg"), child(pa, "kwarg")] {
                            if !variadic.is_null() {
                                shadowed.insert(s(variadic, "arg"));
                            }
                        }
                        if pk != "Lambda" {
                            locals_in_body(items(p, "body"), &mut shadowed);
                        }
                    } else if matches!(pk, "ListComp" | "SetComp" | "DictComp" | "GeneratorExp") {
                        for gen_ in items(p, "generators") {
                            let in_iter = ast::walk(child(gen_, "iter"))
                                .iter()
                                .any(|m| ast::id(m) == child_id);
                            if in_iter {
                                break;
                            }
                            let mut target_names = Vec::new();
                            collect_stored(child(gen_, "target"), &mut target_names);
                            shadowed.extend(target_names);
                        }
                    }
                    child_id = ast::id(p);
                    parent = parents.get(&child_id);
                }
            }
            if !external.is_empty() {
                shadowed.retain(|name| !external.contains(name));
            }
        }
        if k == "Lambda" {
            check_scope_names(
                child(n, "body"),
                file,
                &external,
                &globals,
                check_globals,
                &mut shadowed,
                out,
            );
        } else {
            for stmt in items(n, "body") {
                check_scope_names(
                    stmt,
                    file,
                    &external,
                    &globals,
                    check_globals,
                    &mut shadowed,
                    out,
                );
            }
        }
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
    fn respects_comp_targets_except_match_enclosing_varargs_and_visits_lambdas() {
        let src = "\
CACHE = []

def shadowed_cases(items):
    a = [CACHE for CACHE in items]
    try:
        work()
    except Exception as CACHE:
        use(CACHE)
    match items:
        case [CACHE]:
            use(CACHE)
    return a

def outer(*CACHE):
    def inner():
        return CACHE
    return inner

def uses_lambda():
    return lambda: CACHE
";
        // Only line 20 (`lambda: CACHE`) reads the mutable module global `CACHE`.
        assert_eq!(lines(src), vec![20]);
    }
}
