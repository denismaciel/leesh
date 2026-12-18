use super::*;

pub(super) struct View<'a> {
    pub tree: &'a Node,
    pub nodes: &'a [&'a Node],
    pub syms: &'a symbols::Symbols,
    pub aliases: Aliases<'a>,
}

/// Module-level type aliases, expanded only when referenced by an annotation.
#[derive(Default)]
pub(super) struct Aliases<'a>(HashMap<&'a str, &'a Node>);

impl<'a> Aliases<'a> {
    pub(super) fn new(tree: &'a Node) -> Self {
        let mut aliases = HashMap::new();
        for stmt in items(tree, "body") {
            let value = child(stmt, "value");
            let targets = match kind(stmt) {
                "TypeAlias" => std::slice::from_ref(child(stmt, "name")),
                "AnnAssign" if is_alias_annotation(stmt) => {
                    std::slice::from_ref(child(stmt, "target"))
                }
                "Assign" if matches!(kind(value), "Name" | "Attribute" | "Subscript" | "BinOp") => {
                    items(stmt, "targets")
                }
                _ => continue,
            };
            for target in targets {
                if kind(target) == "Name" && !value.is_null() {
                    aliases.insert(s(target, "id"), value);
                }
            }
        }
        Self(aliases)
    }

    pub(super) fn get(&self, name: &Node) -> Option<&'a Node> {
        if kind(name) != "Name" {
            return None;
        }
        self.0.get(s(name, "id")).copied()
    }

    /// Visit each alias body at most once, even for recursive or diamond-shaped types.
    /// A subscript is itself the parameterized type. Never visit its base as a bare type.
    pub(super) fn visit(&self, n: &'a Node, syms: &symbols::Symbols, f: &mut impl FnMut(&'a Node)) {
        self.walk(n, syms, Traversal::Nested, f);
    }

    /// Skip callback signatures, class objects and predicate narrowing targets.
    pub(super) fn visit_data(
        &self,
        n: &'a Node,
        syms: &symbols::Symbols,
        f: &mut impl FnMut(&'a Node),
    ) {
        self.walk(n, syms, Traversal::Data, f);
    }

    /// A JSON scalar union is data, not a policy flag. Only bool and optional bool count.
    pub(super) fn has_bool(&self, n: &'a Node, syms: &symbols::Symbols) -> bool {
        let mut found = false;
        let mut stack = vec![n];
        let mut seen = HashSet::new();
        while let Some(node) = stack.pop() {
            if let Some(value) = self.get(node) {
                if seen.insert(ast::id(value)) {
                    stack.push(value);
                }
                continue;
            }
            match kind(node) {
                "BinOp" if kind(child(node, "op")) == "BitOr" => {
                    stack.extend([child(node, "left"), child(node, "right")]);
                }
                "Subscript"
                    if syms.any(node, |v| {
                        matches!(
                            v,
                            "typing.Union"
                                | "typing.Optional"
                                | "typing_extensions.Union"
                                | "typing_extensions.Optional"
                        )
                    }) =>
                {
                    let slice = child(node, "slice");
                    if kind(slice) == "Tuple" {
                        stack.extend(items(slice, "elts"));
                    } else {
                        stack.push(slice);
                    }
                }
                "Subscript" if annotated(node, syms) => stack.push(first_argument(node)),
                "Constant" if child(node, "value").is_null() => (),
                _ if syms.contains(node, "builtins.bool") => found = true,
                _ => return false,
            }
        }
        found
    }

    fn walk(
        &self,
        n: &'a Node,
        syms: &symbols::Symbols,
        traversal: Traversal,
        f: &mut impl FnMut(&'a Node),
    ) {
        let mut stack = vec![n];
        let mut seen = HashSet::new();
        while let Some(node) = stack.pop() {
            if let Some(value) = self.get(node) {
                if seen.insert(ast::id(value)) {
                    stack.push(value);
                }
                continue;
            }
            f(node);
            if kind(node) == "Subscript" {
                let base = child(node, "value");
                let slice = child(node, "slice");
                if syms.any(base, |v| {
                    matches!(v, "typing.Literal" | "typing_extensions.Literal")
                }) {
                    continue;
                }
                if annotated(node, syms) {
                    stack.push(first_argument(node));
                    continue;
                }
                if matches!(traversal, Traversal::Data)
                    && syms.any(base, |v| {
                        matches!(
                            v,
                            "typing.Callable"
                                | "collections.abc.Callable"
                                | "typing.TypeGuard"
                                | "typing.TypeIs"
                                | "typing_extensions.TypeGuard"
                                | "typing_extensions.TypeIs"
                                | "typing.Type"
                                | "builtins.type"
                        )
                    })
                {
                    continue;
                }
                if let Some(body) = self.get(base)
                    && matches!(kind(body), "Subscript" | "BinOp")
                    && seen.insert(ast::id(body))
                {
                    stack.push(body);
                }
                stack.push(slice);
            } else {
                for_each_child(node, |c| stack.push(c));
            }
        }
    }
}

enum Traversal {
    Nested,
    Data,
}

pub(super) fn is_alias_annotation(stmt: &Node) -> bool {
    let annotation = child(stmt, "annotation");
    s(annotation, "id") == "TypeAlias" || s(annotation, "attr") == "TypeAlias"
}

fn annotated(node: &Node, syms: &symbols::Symbols) -> bool {
    syms.any(child(node, "value"), |v| {
        matches!(v, "typing.Annotated" | "typing_extensions.Annotated")
    })
}

fn first_argument(node: &Node) -> &Node {
    let slice = child(node, "slice");
    items(slice, "elts").first().unwrap_or(slice)
}
