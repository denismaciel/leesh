//! LIT317: work awaited inside a transaction that does not use the transaction.
use super::*;

/// Names and dotted paths that lead to the open transaction.
type Handles = HashSet<String>;

fn mentions(node: &Node, handles: &Handles) -> bool {
    walk(node).iter().any(|n| match kind(n) {
        "Name" => handles.contains(s(n, "id")),
        "Attribute" => handles.contains(&defaults::unparse(n)),
        _ => false,
    })
}

fn bind(target: &Node, handles: &mut Handles) {
    for n in walk(target) {
        if kind(n) == "Name" && kind(child(n, "ctx")) == "Store" {
            handles.insert(s(n, "id").to_owned());
        }
    }
}

/// The receiver of `<receiver>.transaction()` or `<receiver>.begin()`. A savepoint
/// (`begin_nested`) opens inside a transaction that is already held, so it adds nothing.
fn opened(expr: &Node) -> Option<&Node> {
    let func = child(expr, "func");
    (kind(expr) == "Call"
        && kind(func) == "Attribute"
        && matches!(s(func, "attr"), "transaction" | "begin"))
    .then(|| child(func, "value"))
}

struct Visitor<'a, 'b> {
    file: &'a FileContext<'b>,
    out: &'a mut Vec<Finding>,
    functions: HashMap<&'a str, &'a Node>,
    /// Methods of the class being visited.
    methods: HashMap<&'a str, &'a Node>,
    /// Helpers already followed, with the parameters that carried the transaction.
    followed: HashSet<(usize, Vec<String>)>,
    reported: HashSet<usize>,
}

fn named(body: &[Node]) -> HashMap<&str, &Node> {
    body.iter()
        .filter(|n| matches!(kind(n), "FunctionDef" | "AsyncFunctionDef"))
        .map(|n| (s(n, "name"), n))
        .collect()
}

impl<'a> Visitor<'a, '_> {
    /// Continue into a helper of the same file that receives the transaction.
    fn follow(&mut self, call: &Node, handles: &Handles) {
        let func = child(call, "func");
        let (helper, bound) = match kind(func) {
            "Name" => (self.functions.get(s(func, "id")), false),
            "Attribute" if matches!(s(child(func, "value"), "id"), "self" | "cls") => {
                (self.methods.get(s(func, "attr")), true)
            }
            _ => return,
        };
        let Some(&helper) = helper else { return };
        let is_static = items(helper, "decorator_list")
            .iter()
            .any(|d| s(d, "id") == "staticmethod");
        let args = child(helper, "args");
        let positional = items(args, "posonlyargs")
            .iter()
            .chain(items(args, "args"))
            .skip(usize::from(bound && !is_static));
        let mut carried: Vec<String> = positional
            .zip(items(call, "args"))
            .filter(|(_, value)| mentions(value, handles))
            .map(|(param, _)| s(param, "arg").to_owned())
            .chain(
                items(call, "keywords")
                    .iter()
                    .filter(|k| !s(k, "arg").is_empty() && mentions(child(k, "value"), handles))
                    .map(|k| s(k, "arg").to_owned()),
            )
            .collect();
        carried.sort();
        if !carried.is_empty() && self.followed.insert((ast::id(helper), carried.clone())) {
            let mut inner = Some(carried.into_iter().collect());
            self.body(items(helper, "body"), &mut inner);
        }
    }

    fn body(&mut self, body: &'a [Node], handles: &mut Option<Handles>) {
        for stmt in body {
            self.visit(stmt, handles);
        }
    }

    fn visit(&mut self, node: &'a Node, handles: &mut Option<Handles>) {
        match kind(node) {
            // A nested function runs whenever it is called, not where it is defined.
            "FunctionDef" | "AsyncFunctionDef" | "Lambda" => {
                for_each_child(child(node, "body"), |n| self.visit(n, &mut None));
                self.body(items(node, "body"), &mut None);
                return;
            }
            "ClassDef" => {
                let outer = std::mem::replace(&mut self.methods, named(items(node, "body")));
                self.body(items(node, "body"), &mut None);
                self.methods = outer;
                return;
            }
            "AsyncWith" => {
                let mut inner = handles.clone();
                for item in items(node, "items") {
                    let expr = child(item, "context_expr");
                    self.visit(expr, &mut inner);
                    if let Some(receiver) = opened(expr) {
                        let set = inner.get_or_insert_default();
                        set.insert(defaults::unparse(receiver));
                        bind(child(item, "optional_vars"), set);
                    } else if let Some(set) = &mut inner
                        && mentions(expr, set)
                    {
                        bind(child(item, "optional_vars"), set);
                    }
                }
                self.body(items(node, "body"), &mut inner);
                return;
            }
            "Await" => {
                let call = child(node, "value");
                if let Some(set) = handles
                    && kind(call) == "Call"
                {
                    if mentions(call, set) {
                        let set = set.clone();
                        self.follow(call, &set);
                    } else if self.reported.insert(ast::id(node)) {
                        let name = defaults::unparse(child(call, "func"));
                        self.out.push(finding(
                        self.file,
                        node,
                        "LIT317",
                        format!(
                            "awaiting {name} holds the transaction open for unrelated work; run it before or after the transaction"
                        ),
                        Some(name),
                    ));
                    }
                }
            }
            _ => {}
        }
        for_each_child(node, |n| self.visit(n, handles));
        let Some(set) = handles else { return };
        // `artifact = await repos.artifact.get(...)` is a loaded value, not a handle.
        let (target, value) = match kind(node) {
            "Assign" => (node.get("targets"), child(node, "value")),
            "AnnAssign" | "NamedExpr" => (node.get("target"), child(node, "value")),
            _ => return,
        };
        if let Some(target) = target
            && mentions(value, set)
            && !walk(value).iter().any(|n| kind(n) == "Await")
        {
            match target {
                Node::List(targets) => targets.iter().for_each(|t| bind(t, set)),
                target => bind(target, set),
            }
        }
    }
}

pub(super) fn check(file: &FileContext<'_>, policy: &Policy, out: &mut Vec<Finding>) {
    if !policy.extra_rules.contains("LIT317")
        || file.layer().is_empty()
        || file.has_layer(&["test"])
    {
        return;
    }
    let body = items(file.tree, "body");
    Visitor {
        file,
        out,
        functions: named(body),
        methods: HashMap::new(),
        followed: HashSet::new(),
        reported: HashSet::new(),
    }
    .body(body, &mut None);
}

/// LIT318: `model_copy(update=...)` skips validation and hides field names from type checkers.
pub(super) fn copies(file: &FileContext<'_>, policy: &Policy, out: &mut Vec<Finding>) {
    if !policy.extra_rules.contains("LIT318")
        || file.layer().is_empty()
        || file.has_layer(&["test"])
    {
        return;
    }
    for &node in file.nodes {
        let func = child(node, "func");
        if kind(node) == "Call"
            && kind(func) == "Attribute"
            && s(func, "attr") == "model_copy"
            && items(node, "keywords")
                .iter()
                .any(|k| s(k, "arg") == "update")
        {
            add(
                out,
                file,
                node,
                "LIT318",
                "model_copy(update=...) accepts misspelled fields and wrong types; use copy.replace(model, field=value) so type checkers can check both",
            );
        }
    }
}
