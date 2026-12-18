//! `LIT107` unresolved-import: `from M import X` where `M` is a workspace module that neither
//! binds `X` at module level nor has a submodule `X`.
//!
//! Each file contributes a [`ModuleNames`] summary while its tree is alive: every name the
//! module body can bind (in any branch, including `TYPE_CHECKING` and `try` blocks), its star
//! imports, whether its namespace is dynamic, and which of its own imports are guarded by an
//! `ImportError` handler.
use crate::{
    ast::{Node, child, for_each_child, items, kind, s},
    model::{Finding, Source, finding_at},
    symbols,
    workspace::Workspace,
};
use std::collections::HashSet;

/// Module-level bindings of one file, for resolving `from M import X` against it.
#[derive(Debug, Clone, Default)]
pub struct ModuleNames {
    pub falsy_helpers: Vec<Box<str>>,
    /// Sorted, deduplicated names the module body may bind.
    pub names: Box<[Box<str>]>,
    /// Absolute modules of `from S import *` statements at module level.
    pub stars: Box<[Box<str>]>,
    /// String entries of a literal `__all__` (star imports export them, submodules included).
    pub all: Box<[Box<str>]>,
    /// Whether the module assigns or mutates `__all__`.
    pub has_all: bool,
    /// Whether `__all__` contains non-literal/dynamic entries (e.g. `["a"] + dyn`).
    pub all_dynamic: bool,
    /// The namespace can gain names at run time: a module `__getattr__`, `globals()`,
    /// `sys.modules`, `exec`, or module-level `vars()`/`locals()`.
    pub dynamic: bool,
    /// `(line, column)` of `ImportFrom` statements whose failure is handled
    /// (`try` with an `ImportError` handler, `contextlib.suppress(ImportError)`).
    pub guarded: Box<[(u32, u32)]>,
}

impl ModuleNames {
    fn binds(&self, name: &str) -> bool {
        self.names.binary_search_by(|n| (**n).cmp(name)).is_ok()
    }
}

struct Collector<'a> {
    package: Option<&'a str>,
    names: Vec<Box<str>>,
    stars: Vec<Box<str>>,
    all: Vec<Box<str>>,
    has_all: bool,
    all_dynamic: bool,
    dynamic: bool,
    guarded: Vec<(u32, u32)>,
}

pub fn extract(tree: &Node, nodes: &[&Node], package: Option<&str>) -> ModuleNames {
    let mut c = Collector {
        package,
        names: Vec::new(),
        stars: Vec::new(),
        all: Vec::new(),
        has_all: false,
        all_dynamic: false,
        dynamic: false,
        guarded: Vec::new(),
    };
    c.block(items(tree, "body"), false);
    for &node in nodes {
        match kind(node) {
            "Call" => {
                let func = child(node, "func");
                if kind(func) == "Name" && matches!(s(func, "id"), "globals" | "exec") {
                    c.dynamic = true;
                }
            }
            "Attribute" => {
                let value = child(node, "value");
                if s(node, "attr") == "modules" && kind(value) == "Name" && s(value, "id") == "sys"
                {
                    c.dynamic = true;
                }
            }
            "Global" => {
                for n in items(node, "names") {
                    if let Some(n) = n.as_str() {
                        c.names.push(n.into());
                    }
                }
            }
            _ => {}
        }
    }
    guarded_imports(items(tree, "body"), false, &mut c.guarded);
    c.names.sort_unstable();
    let falsy_helpers = if !c.dynamic && c.stars.is_empty() {
        crate::rules::constant_guards::falsy_helpers(tree, &c.names)
    } else {
        Vec::new()
    };
    c.names.dedup();
    ModuleNames {
        falsy_helpers,
        names: c.names.into_boxed_slice(),
        stars: c.stars.into_boxed_slice(),
        all: c.all.into_boxed_slice(),
        has_all: c.has_all,
        all_dynamic: c.all_dynamic,
        dynamic: c.dynamic,
        guarded: c.guarded.into_boxed_slice(),
    }
}

fn type_checking(test: &Node) -> bool {
    match kind(test) {
        "Name" => s(test, "id") == "TYPE_CHECKING",
        "Attribute" => s(test, "attr") == "TYPE_CHECKING",
        "BoolOp" if kind(child(test, "op")) == "And" => {
            items(test, "values").iter().any(type_checking)
        }
        _ => false,
    }
}

fn negated_type_checking(test: &Node) -> bool {
    kind(test) == "UnaryOp"
        && kind(child(test, "op")) == "Not"
        && type_checking(child(test, "operand"))
}

impl Collector<'_> {
    fn bind(&mut self, name: &str) {
        if !name.is_empty() {
            self.names.push(name.into());
        }
    }

    fn target(&mut self, node: &Node) {
        match kind(node) {
            "Name" => self.bind(s(node, "id")),
            "Tuple" | "List" => {
                for e in items(node, "elts") {
                    self.target(e);
                }
            }
            "Starred" => self.target(child(node, "value")),
            _ => {}
        }
        self.walrus(node);
    }

    fn pattern(&mut self, node: &Node) {
        match kind(node) {
            "MatchAs" | "MatchStar" => self.bind(s(node, "name")),
            "MatchMapping" => self.bind(s(node, "rest")),
            _ => {}
        }
        for_each_child(node, |c| {
            if kind(c).starts_with("Match") {
                self.pattern(c);
            }
        });
    }

    /// Walrus targets in a module-level expression bind module names; lambdas and nested
    /// scopes keep theirs. Also detects module-level `vars()` / `locals()` mutations.
    fn walrus(&mut self, node: &Node) {
        match kind(node) {
            "Lambda" | "FunctionDef" | "AsyncFunctionDef" | "ClassDef" => {}
            "NamedExpr" => {
                self.target(child(node, "target"));
                self.walrus(child(node, "value"));
            }
            "Call" => {
                let func = child(node, "func");
                if kind(func) == "Name" && matches!(s(func, "id"), "vars" | "locals") {
                    self.dynamic = true;
                }
                for_each_child(node, |c| self.walrus(c));
            }
            _ => for_each_child(node, |c| self.walrus(c)),
        }
    }

    fn all_entries(&mut self, value: &Node) {
        self.has_all = true;
        match kind(value) {
            "List" | "Tuple" | "Set" => {
                for e in items(value, "elts") {
                    if kind(e) == "Constant"
                        && let Some(v) = child(e, "value").as_str()
                    {
                        self.all.push(v.into());
                    } else {
                        self.all_dynamic = true;
                    }
                }
            }
            "BinOp" if kind(child(value, "op")) == "Add" => {
                self.all_entries(child(value, "left"));
                self.all_entries(child(value, "right"));
            }
            _ => {
                self.all_dynamic = true;
            }
        }
    }

    fn block(&mut self, body: &[Node], in_type_checking: bool) {
        for stmt in body {
            self.stmt(stmt, in_type_checking);
        }
    }

    fn stmt(&mut self, stmt: &Node, in_type_checking: bool) {
        match kind(stmt) {
            "FunctionDef" | "AsyncFunctionDef" | "ClassDef" => {
                let name = s(stmt, "name");
                if name == "__getattr__" {
                    self.dynamic = true;
                }
                self.bind(name);
                for d in items(stmt, "decorator_list") {
                    self.walrus(d);
                }
            }
            "Assign" => {
                for t in items(stmt, "targets") {
                    if kind(t) == "Name" && matches!(s(t, "id"), "__all__") {
                        self.all_entries(child(stmt, "value"));
                    }
                    if kind(t) == "Name" && s(t, "id") == "__getattr__" {
                        self.dynamic = true;
                    }
                    self.target(t);
                }
                self.walrus(child(stmt, "value"));
            }
            "AugAssign" => {
                let t = child(stmt, "target");
                if kind(t) == "Name" && s(t, "id") == "__all__" {
                    self.all_entries(child(stmt, "value"));
                }
                self.target(t);
                self.walrus(child(stmt, "value"));
            }
            "AnnAssign" => {
                // A bare annotation binds nothing at run time; under TYPE_CHECKING it
                // declares a name for type checkers, so accept it there.
                let t = child(stmt, "target");
                let v = child(stmt, "value");
                if !v.is_null() {
                    if kind(t) == "Name" && s(t, "id") == "__all__" {
                        self.all_entries(v);
                    }
                    self.target(t);
                } else if in_type_checking {
                    self.target(t);
                }
                self.walrus(v);
            }
            "TypeAlias" => self.target(child(stmt, "name")),
            "For" | "AsyncFor" => {
                self.target(child(stmt, "target"));
                self.walrus(child(stmt, "iter"));
                self.block(items(stmt, "body"), in_type_checking);
                self.block(items(stmt, "orelse"), in_type_checking);
            }
            "While" => {
                self.walrus(child(stmt, "test"));
                self.block(items(stmt, "body"), in_type_checking);
                self.block(items(stmt, "orelse"), in_type_checking);
            }
            "If" => {
                let test = child(stmt, "test");
                self.walrus(test);
                let body_tc = in_type_checking || type_checking(test);
                let else_tc = in_type_checking || negated_type_checking(test);
                self.block(items(stmt, "body"), body_tc);
                self.block(items(stmt, "orelse"), else_tc);
            }
            "With" | "AsyncWith" => {
                for item in items(stmt, "items") {
                    self.walrus(child(item, "context_expr"));
                    self.target(child(item, "optional_vars"));
                }
                self.block(items(stmt, "body"), in_type_checking);
            }
            "Try" | "TryStar" => {
                self.block(items(stmt, "body"), in_type_checking);
                for h in items(stmt, "handlers") {
                    self.bind(s(h, "name"));
                    self.block(items(h, "body"), in_type_checking);
                }
                self.block(items(stmt, "orelse"), in_type_checking);
                self.block(items(stmt, "finalbody"), in_type_checking);
            }
            "Match" => {
                self.walrus(child(stmt, "subject"));
                for case in items(stmt, "cases") {
                    self.pattern(child(case, "pattern"));
                    self.walrus(child(case, "guard"));
                    self.block(items(case, "body"), in_type_checking);
                }
            }
            "Import" => {
                for alias in items(stmt, "names") {
                    let asname = s(alias, "asname");
                    if asname.is_empty() {
                        self.bind(s(alias, "name").split('.').next().unwrap_or(""));
                    } else {
                        self.bind(asname);
                    }
                }
            }
            "ImportFrom" => {
                for alias in items(stmt, "names") {
                    let name = s(alias, "name");
                    if name == "*" {
                        match symbols::absolute_module(stmt, self.package) {
                            Some(m) => self.stars.push(m.into()),
                            // A star import from an unresolvable module can bind anything.
                            None => self.dynamic = true,
                        }
                    } else {
                        let asname = s(alias, "asname");
                        self.bind(if asname.is_empty() { name } else { asname });
                    }
                }
            }
            "Expr" => {
                let value = child(stmt, "value");
                if kind(value) == "Call" {
                    let func = child(value, "func");
                    let receiver = child(func, "value");
                    if kind(func) == "Attribute"
                        && kind(receiver) == "Name"
                        && s(receiver, "id") == "__all__"
                        && matches!(s(func, "attr"), "append" | "extend")
                    {
                        self.has_all = true;
                        let is_append = s(func, "attr") == "append";
                        for a in items(value, "args") {
                            if is_append {
                                if kind(a) == "Constant"
                                    && let Some(v) = child(a, "value").as_str()
                                {
                                    self.all.push(v.into());
                                } else {
                                    self.all_dynamic = true;
                                }
                            } else {
                                self.all_entries(a);
                            }
                        }
                    }
                }
                self.walrus(value);
            }
            _ => self.walrus(stmt),
        }
    }
}

fn catches_import_error(handler_type: &Node) -> bool {
    match kind(handler_type) {
        "" => true,
        "Name" => matches!(
            s(handler_type, "id"),
            "ImportError" | "ModuleNotFoundError" | "Exception" | "BaseException"
        ),
        "Attribute" => matches!(
            s(handler_type, "attr"),
            "ImportError" | "ModuleNotFoundError" | "Exception" | "BaseException"
        ),
        "Tuple" => items(handler_type, "elts").iter().any(catches_import_error),
        _ => false,
    }
}

fn suppresses_import_error(item: &Node) -> bool {
    let call = child(item, "context_expr");
    if kind(call) != "Call" {
        return false;
    }
    let func = child(call, "func");
    let name = match kind(func) {
        "Name" => s(func, "id"),
        "Attribute" => s(func, "attr"),
        _ => "",
    };
    name == "suppress" && items(call, "args").iter().any(catches_import_error)
}

fn guarded_imports(body: &[Node], guarded: bool, out: &mut Vec<(u32, u32)>) {
    for stmt in body {
        match kind(stmt) {
            "ImportFrom" => {
                if guarded && let Some((line, col)) = stmt.position() {
                    out.push((line as u32, col as u32));
                }
            }
            "Try" | "TryStar" => {
                let handled = items(stmt, "handlers")
                    .iter()
                    .any(|h| catches_import_error(child(h, "type")));
                guarded_imports(items(stmt, "body"), guarded || handled, out);
                for h in items(stmt, "handlers") {
                    guarded_imports(items(h, "body"), guarded, out);
                }
                guarded_imports(items(stmt, "orelse"), guarded, out);
                guarded_imports(items(stmt, "finalbody"), guarded, out);
            }
            "With" | "AsyncWith" => {
                let handled = items(stmt, "items").iter().any(suppresses_import_error);
                guarded_imports(items(stmt, "body"), guarded || handled, out);
            }
            "FunctionDef" | "AsyncFunctionDef" | "ClassDef" => {
                guarded_imports(items(stmt, "body"), false, out);
            }
            "Match" => {
                for case in items(stmt, "cases") {
                    guarded_imports(items(case, "body"), guarded, out);
                }
            }
            _ => {
                for field in ["body", "orelse", "finalbody"] {
                    guarded_imports(items(stmt, field), guarded, out);
                }
            }
        }
    }
}

/// Whether `module` (a workspace source) provides attribute `name`.
fn provides(
    ws: &Workspace,
    module: &str,
    idx: usize,
    name: &str,
    seen: &mut HashSet<usize>,
) -> bool {
    if !seen.insert(idx) {
        return false;
    }
    let source = &ws.sources[idx];
    let names = &source.module_names;
    if names.dynamic || names.binds(name) || name.starts_with("__") && name.ends_with("__") {
        return true;
    }
    if submodule(ws, module, source, name) {
        return true;
    }
    names.stars.iter().any(|star| match ws.module_index(star) {
        None => true,
        Some(_) if ws.ambiguous_module(star) => true,
        Some(star_idx) => {
            let star_names = &ws.sources[star_idx].module_names;
            let exported = if !star_names.has_all {
                !name.starts_with('_')
            } else if star_names.all_dynamic {
                true
            } else {
                star_names.all.iter().any(|a| &**a == name)
            };
            exported && provides(ws, star, star_idx, name, seen)
        }
    })
}

/// `name` is a submodule or subpackage of the package `module`: a workspace module, or any
/// importable `.py`/`.pyi`/extension module or subpackage directory next to `__init__.py`.
fn submodule(ws: &Workspace, module: &str, source: &Source, name: &str) -> bool {
    if !source.is_marker_file {
        return false;
    }
    let qualified = format!("{module}.{name}");
    if ws.module_index(&qualified).is_some() {
        return true;
    }
    let Some(dir) = source.path.parent() else {
        return false;
    };
    if dir.join(name).is_dir() {
        return true;
    }
    if dir.join(format!("{name}.py")).is_file() || dir.join(format!("{name}.pyi")).is_file() {
        return true;
    }
    let prefix = format!("{name}.");
    std::fs::read_dir(dir).is_ok_and(|entries| {
        entries.flatten().any(|e| {
            e.file_name().to_str().is_some_and(|f| {
                f.starts_with(&prefix) && (f.ends_with(".so") || f.ends_with(".pyd"))
            })
        })
    })
}

pub fn check(file: &Source, ws: &Workspace, out: &mut Vec<Finding>) {
    for stmt in &file.all_imports {
        let Some(module) = stmt.resolved_module.as_deref().filter(|_| stmt.is_from) else {
            continue;
        };
        if file
            .module_names
            .guarded
            .contains(&(stmt.line, stmt.column))
            || ws.ambiguous_module(module)
        {
            continue;
        }
        let Some(idx) = ws.module_index(module) else {
            continue;
        };
        for name in &stmt.names {
            if &**name == "*" {
                continue;
            }
            let mut seen = HashSet::new();
            if !provides(ws, module, idx, name, &mut seen) {
                out.push(finding_at(
                    &file.filename,
                    stmt.line as usize,
                    stmt.column as usize,
                    "LIT107",
                    format!(
                        "cannot import name {name} from {module}: it neither binds {name} nor has a submodule {name}"
                    ),
                    Some(format!("{module}.{name}")),
                ));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast;
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    #[test]
    fn extract_distinguishes_all_vars_guarded_and_negated_type_checking() {
        let empty_all = ast::parse("__all__ = []\ndef f(): pass\n").unwrap();
        let m = extract(&empty_all, &ast::walk(&empty_all), None);
        assert!(m.has_all && !m.all_dynamic && m.all.is_empty());

        let dyn_all = ast::parse("__all__ = ['a'] + EXTRA\n").unwrap();
        let m = extract(&dyn_all, &ast::walk(&dyn_all), None);
        assert!(m.has_all && m.all_dynamic);

        let vars_sub = ast::parse("vars()['X'] = 1\n").unwrap();
        assert!(extract(&vars_sub, &ast::walk(&vars_sub), None).dynamic);

        let locals_sub = ast::parse("locals()['Y'] = 1\n").unwrap();
        assert!(extract(&locals_sub, &ast::walk(&locals_sub), None).dynamic);

        let neg_tc = ast::parse(
            "from typing import TYPE_CHECKING\nif not TYPE_CHECKING:\n    A: int\nelse:\n    B: int\n",
        )
        .unwrap();
        let m = extract(&neg_tc, &ast::walk(&neg_tc), None);
        assert!(!m.binds("A"));
        assert!(m.binds("B"));

        let guarded_def = ast::parse(
            "try:\n    def f():\n        from pkg import missing\nexcept ImportError:\n    pass\n",
        )
        .unwrap();
        let m = extract(&guarded_def, &ast::walk(&guarded_def), None);
        assert!(m.guarded.is_empty());
    }

    #[test]
    fn check_handles_empty_all_dynamic_all_and_non_python_files() {
        let dir = std::env::temp_dir().join(format!(
            "leesh_members_test_{}_{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src/pkg")).unwrap();
        fs::write(dir.join("pyproject.toml"), "[project]\nname = \"pkg\"\n").unwrap();
        fs::write(dir.join("leesh.toml"), "").unwrap();
        fs::write(dir.join("src/pkg/__init__.py"), "").unwrap();
        fs::write(dir.join("src/pkg/readme.txt"), "not a module").unwrap();
        fs::write(dir.join("src/pkg/empty_all.py"), "__all__ = []\nX = 1\n").unwrap();
        fs::write(
            dir.join("src/pkg/dyn_all.py"),
            "EXTRA = ['Y']\n__all__ = ['X'] + EXTRA\nX = 1\nY = 2\n",
        )
        .unwrap();
        fs::write(
            dir.join("src/pkg/reexp.py"),
            "from pkg.empty_all import *\nfrom pkg.dyn_all import *\n",
        )
        .unwrap();
        fs::write(
            dir.join("src/pkg/use.py"),
            "\
from pkg import readme
from pkg.reexp import X, Y
from pkg.empty_all import X as EX
",
        )
        .unwrap();
        let ws = crate::workspace::load(&dir).unwrap();
        let use_src = ws
            .sources
            .iter()
            .find(|s| s.filename.ends_with("pkg/use.py"))
            .unwrap();
        let mut out = Vec::new();
        check(use_src, &ws, &mut out);
        let _ = fs::remove_dir_all(&dir);
        let targets: Vec<_> = out.into_iter().map(|f| (f.line, f.target)).collect();
        // Line 1: `readme.txt` is not a Python module.
        // Line 2: `X` and `Y` ARE exported via `dyn_all` (even though `empty_all` has `__all__ = []`).
        // Verify empty_all alone rejects star export below.
        assert_eq!(targets, vec![(1, Some("pkg.readme".to_owned()))]);

        // Also verify `from pkg.empty_all import *` alone does NOT export `X`.
        let dir2 = std::env::temp_dir().join(format!(
            "leesh_members_test2_{}_{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir2);
        fs::create_dir_all(dir2.join("src/pkg")).unwrap();
        fs::write(dir2.join("pyproject.toml"), "[project]\nname = \"pkg\"\n").unwrap();
        fs::write(dir2.join("leesh.toml"), "").unwrap();
        fs::write(dir2.join("src/pkg/__init__.py"), "").unwrap();
        fs::write(dir2.join("src/pkg/empty_all.py"), "__all__ = []\nX = 1\n").unwrap();
        fs::write(
            dir2.join("src/pkg/reexp.py"),
            "from pkg.empty_all import *\n",
        )
        .unwrap();
        fs::write(dir2.join("src/pkg/use.py"), "from pkg.reexp import X\n").unwrap();
        let ws2 = crate::workspace::load(&dir2).unwrap();
        let use_src2 = ws2
            .sources
            .iter()
            .find(|s| s.filename.ends_with("pkg/use.py"))
            .unwrap();
        let mut out2 = Vec::new();
        check(use_src2, &ws2, &mut out2);
        let _ = fs::remove_dir_all(&dir2);
        assert_eq!(
            out2.into_iter()
                .map(|f| (f.line, f.target))
                .collect::<Vec<_>>(),
            vec![(1, Some("pkg.reexp.X".to_owned()))]
        );
    }
}
