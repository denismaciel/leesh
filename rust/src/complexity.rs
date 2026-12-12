//! Native per-function branch and cyclomatic complexity inventory.
//!
//! Parses files independently; needs no manifest and imports nothing.
use crate::ast::{self, Node};
use rayon::prelude::*;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

const IGNORED: &[&str] = &[
    ".direnv",
    ".git",
    ".mypy_cache",
    ".pytest_cache",
    ".ruff_cache",
    ".tox",
    ".venv",
    "__pycache__",
    "build",
    "dist",
    "node_modules",
    "target",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decision {
    pub line: usize,
    pub column: usize,
    pub kind: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub path: String,
    pub name: String,
    pub line: usize,
    pub column: usize,
    /// One per If, IfExp, BoolOp, match_case, For/AsyncFor, While, ExceptHandler, comprehension.
    pub branches: usize,
    /// McCabe: 1 + decision points; a BoolOp adds one per extra operand and a
    /// comprehension adds one plus one per `if` filter.
    pub complexity: usize,
    pub max_nesting: usize,
    pub decisions: Vec<Decision>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub path: String,
    pub line: usize,
    pub column: usize,
    pub message: String,
}

#[derive(Debug, Default)]
pub struct Inventory {
    pub files: usize,
    pub functions: Vec<Function>,
    pub errors: Vec<ParseError>,
}

/// Branch kind and cyclomatic weight, or `None` if `n` is not a branch.
fn decision(n: &Node) -> Option<(&'static str, usize)> {
    Some(match ast::kind(n) {
        "If" => ("If", 1),
        "IfExp" => ("IfExp", 1),
        "match_case" => ("match_case", 1),
        "For" => ("For", 1),
        "AsyncFor" => ("AsyncFor", 1),
        "While" => ("While", 1),
        "ExceptHandler" => ("ExceptHandler", 1),
        "BoolOp" => ("BoolOp", ast::items(n, "values").len().saturating_sub(1)),
        "comprehension" => ("comprehension", 1 + ast::items(n, "ifs").len()),
        _ => return None,
    })
}

fn is_block(kind: &str) -> bool {
    matches!(
        kind,
        "If" | "For" | "AsyncFor" | "While" | "Try" | "TryStar" | "With" | "AsyncWith" | "Match"
    )
}

/// Walk `n`, attributing decisions to `current` (if any) and queueing every
/// nested def as its own function so nothing is counted twice.
fn scan<'a>(
    n: &'a Node,
    prefix: &str,
    depth: usize,
    current: &mut Option<Function>,
    nested: &mut Vec<(&'a Node, String)>,
) {
    let kind = ast::kind(n);
    match kind {
        "FunctionDef" | "AsyncFunctionDef" => {
            nested.push((n, format!("{prefix}{}", ast::s(n, "name"))));
            return;
        }
        "ClassDef" => {
            let prefix = format!("{prefix}{}.", ast::s(n, "name"));
            ast::for_each_child(n, |c| scan(c, &prefix, depth, current, nested));
            return;
        }
        _ => {}
    }
    let mut inner = depth;
    if let Some(f) = current.as_mut() {
        if let Some((kind, w)) = decision(n) {
            let (line, column) = n.position().unwrap_or((1, 0));
            f.branches += 1;
            f.complexity += w;
            f.decisions.push(Decision {
                line,
                column: column + 1,
                kind,
            });
        }
        if is_block(kind) {
            inner = depth + 1;
            f.max_nesting = f.max_nesting.max(inner);
        }
    }
    if kind == "If" {
        // `elif` is a lone If in orelse: keep it at the parent's depth.
        let orelse = ast::items(n, "orelse");
        for c in std::iter::once(ast::child(n, "test")).chain(ast::items(n, "body")) {
            scan(c, prefix, inner, current, nested);
        }
        let elif = orelse.len() == 1 && ast::kind(&orelse[0]) == "If";
        for c in orelse {
            scan(c, prefix, if elif { depth } else { inner }, current, nested);
        }
        return;
    }
    ast::for_each_child(n, |c| scan(c, prefix, inner, current, nested));
}

fn function_metrics(def: &Node, name: String, path: &str, out: &mut Vec<Function>) {
    let (line, column) = def.position().unwrap_or((1, 0));
    let mut current = Some(Function {
        path: path.to_owned(),
        name: name.clone(),
        line,
        column: column + 1,
        branches: 0,
        complexity: 1,
        max_nesting: 0,
        decisions: Vec::new(),
    });
    let mut nested = Vec::new();
    let prefix = format!("{name}.");
    ast::for_each_child(def, |c| scan(c, &prefix, 0, &mut current, &mut nested));
    out.push(current.take().unwrap());
    for (n, qual) in nested {
        function_metrics(n, qual, path, out);
    }
}

/// Every function, method and nested function in one module, in source order.
pub fn analyze_tree(tree: &Node, path: &str) -> Vec<Function> {
    let mut nested = Vec::new();
    let mut none = None;
    ast::for_each_child(tree, |c| scan(c, "", 0, &mut none, &mut nested));
    let mut out = Vec::new();
    for (n, qual) in nested {
        function_metrics(n, qual, path, &mut out);
    }
    out
}

pub fn analyze_source(source: &str, path: &str) -> Result<Vec<Function>, ParseError> {
    ast::parse(source)
        .map(|tree| analyze_tree(&tree, path))
        .map_err(|e| ParseError {
            path: path.to_owned(),
            line: e.line,
            column: e.column + 1,
            message: e.message,
        })
}

fn relative(path: &Path, root: &Path) -> String {
    let s = path.strip_prefix(root).unwrap_or(path).to_string_lossy();
    s.replace(std::path::MAIN_SEPARATOR, "/")
}

/// Python files under `paths` (files are taken as given), sorted and unique.
pub fn discover(paths: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for p in paths {
        let p = std::path::absolute(p).unwrap_or_else(|_| p.clone());
        if !p.exists() {
            return Err(format!("no such file or directory: {}", p.display()));
        }
        let p = p.canonicalize().map_err(|e| e.to_string())?;
        if p.is_file() {
            files.push(p);
            continue;
        }
        let walker = walkdir::WalkDir::new(&p).into_iter().filter_entry(|e| {
            e.depth() == 0
                || !(e.file_type().is_dir()
                    && (IGNORED.contains(&e.file_name().to_string_lossy().as_ref())
                        || e.path().join("pyvenv.cfg").is_file()))
        });
        for e in walker.filter_map(Result::ok) {
            if e.file_type().is_file() && e.path().extension().is_some_and(|x| x == "py") {
                files.push(e.into_path());
            }
        }
    }
    files.sort();
    files.dedup();
    Ok(files)
}

pub fn inventory(files: &[PathBuf], root: &Path) -> Inventory {
    let results: Vec<_> = files
        .par_iter()
        .map(|file| {
            let name = relative(file, root);
            match std::fs::read_to_string(file) {
                Ok(source) => analyze_source(&source, &name),
                Err(e) => Err(ParseError {
                    path: name,
                    line: 1,
                    column: 1,
                    message: e.to_string(),
                }),
            }
        })
        .collect();
    let mut inv = Inventory {
        files: files.len(),
        ..Inventory::default()
    };
    for r in results {
        match r {
            Ok(functions) => inv.functions.extend(functions),
            Err(e) => inv.errors.push(e),
        }
    }
    inv.functions.sort_by(|a, b| {
        (&a.path, a.line, a.column, &a.name).cmp(&(&b.path, b.line, b.column, &b.name))
    });
    inv
}

fn totals(inv: &Inventory) -> Value {
    let f = &inv.functions;
    json!({
        "files": inv.files,
        "functions": f.len(),
        "branches": f.iter().map(|f| f.branches).sum::<usize>(),
        "complexity": f.iter().map(|f| f.complexity).sum::<usize>(),
        "max_complexity": f.iter().map(|f| f.complexity).max().unwrap_or(0),
        "max_nesting": f.iter().map(|f| f.max_nesting).max().unwrap_or(0),
        "parse_errors": inv.errors.len(),
    })
}

/// Most complex first; ties by location for determinism.
fn ranked(inv: &Inventory, top: usize) -> Vec<&Function> {
    let mut v: Vec<_> = inv.functions.iter().collect();
    v.sort_by(|a, b| {
        b.complexity
            .cmp(&a.complexity)
            .then(b.branches.cmp(&a.branches))
            .then((&a.path, a.line, &a.name).cmp(&(&b.path, b.line, &b.name)))
    });
    if top > 0 {
        v.truncate(top);
    }
    v
}

/// A function over the cap that is new or more complex than its baseline.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Regression {
    pub path: String,
    pub name: String,
    pub line: usize,
    /// `None` for a function absent from the baseline.
    pub before: Option<usize>,
    pub after: usize,
}

/// Active ratchet: cap plus baseline `(path, name, complexity)` rows, if any.
pub struct Ratchet {
    pub max_complexity: usize,
    pub baseline: Option<Vec<(String, String, usize)>>,
}

/// Read a complete, error-free `--format json` inventory.
pub fn load_baseline(file: &Path) -> Result<Vec<(String, String, usize)>, String> {
    let bad = |why: &str| format!("invalid complexity baseline {}: {why}", file.display());
    let text = std::fs::read_to_string(file).map_err(|e| bad(&e.to_string()))?;
    let v: Value = serde_json::from_str(&text).map_err(|e| bad(&e.to_string()))?;
    let functions = v["functions"]
        .as_array()
        .ok_or_else(|| bad("missing functions"))?;
    if v["totals"]["functions"].as_u64() != Some(functions.len() as u64) {
        return Err(bad("incomplete: totals.functions does not match functions"));
    }
    if v["totals"]["parse_errors"].as_u64() != Some(0)
        || v["errors"].as_array().is_none_or(|e| !e.is_empty())
    {
        return Err(bad("recorded parse errors; fix them and regenerate"));
    }
    functions
        .iter()
        .map(|f| {
            let path = f["path"]
                .as_str()
                .ok_or_else(|| bad("function without path"))?;
            if path.starts_with('/') || path.split('/').any(|p| p == "..") {
                return Err(bad(&format!("{path} is not relative to the root")));
            }
            Ok((
                path.to_owned(),
                f["name"]
                    .as_str()
                    .ok_or_else(|| bad("function without name"))?
                    .to_owned(),
                f["complexity"]
                    .as_u64()
                    .ok_or_else(|| bad("function without complexity"))? as usize,
            ))
        })
        .collect()
}

/// Duplicated `(path, name)` keys pair most-complex first; surplus current
/// entries are new, so a duplicate can only add failures, never mask one.
pub fn regressions(inv: &Inventory, ratchet: &Ratchet) -> Vec<Regression> {
    use std::collections::BTreeMap;
    let mut before: BTreeMap<(&str, &str), Vec<usize>> = BTreeMap::new();
    for (p, n, c) in ratchet.baseline.iter().flatten() {
        before.entry((p.as_str(), n.as_str())).or_default().push(*c);
    }
    let mut current: BTreeMap<(&str, &str), Vec<&Function>> = BTreeMap::new();
    for f in &inv.functions {
        current
            .entry((f.path.as_str(), f.name.as_str()))
            .or_default()
            .push(f);
    }
    let mut out = Vec::new();
    for (key, mut fs) in current {
        fs.sort_by(|a, b| b.complexity.cmp(&a.complexity).then(a.line.cmp(&b.line)));
        let mut old = before.get(&key).cloned().unwrap_or_default();
        old.sort_by(|a, b| b.cmp(a));
        for (i, f) in fs.into_iter().enumerate() {
            let prior = if ratchet.baseline.is_some() {
                old.get(i).copied()
            } else {
                None
            };
            if f.complexity > ratchet.max_complexity && prior.is_none_or(|p| f.complexity > p) {
                out.push(Regression {
                    path: f.path.clone(),
                    name: f.name.clone(),
                    line: f.line,
                    before: prior,
                    after: f.complexity,
                });
            }
        }
    }
    out.sort_by(|a, b| (&a.path, a.line, &a.name).cmp(&(&b.path, b.line, &b.name)));
    out
}

pub fn render_json(inv: &Inventory) -> String {
    render_json_with(inv, None)
}

fn render_json_with(inv: &Inventory, ratchet: Option<(&Ratchet, &[Regression])>) -> String {
    let functions: Vec<Value> = inv
        .functions
        .iter()
        .map(|f| {
            json!({
                "path": f.path,
                "name": f.name,
                "line": f.line,
                "column": f.column,
                "branches": f.branches,
                "complexity": f.complexity,
                "max_nesting": f.max_nesting,
                "decisions": f.decisions.iter().map(|d| json!({
                    "line": d.line, "column": d.column, "kind": d.kind,
                })).collect::<Vec<_>>(),
            })
        })
        .collect();
    let errors: Vec<Value> = inv
        .errors
        .iter()
        .map(|e| json!({"path": e.path, "line": e.line, "column": e.column, "message": e.message}))
        .collect();
    let mut out = json!({
        "functions": functions,
        "totals": totals(inv),
        "errors": errors,
    });
    if let Some((r, found)) = ratchet {
        out["ratchet"] = json!({
            "max_complexity": r.max_complexity,
            "baseline": r.baseline.is_some(),
            "regressions": found.iter().map(|g| json!({
                "path": g.path, "name": g.name, "line": g.line,
                "before": g.before, "after": g.after,
            })).collect::<Vec<_>>(),
        });
    }
    serde_json::to_string_pretty(&out).unwrap()
}

fn render_regressions(r: &Ratchet, found: &[Regression]) -> String {
    let mut lines = vec![format!(
        "{} complexity regressions (max {}{})",
        found.len(),
        r.max_complexity,
        if r.baseline.is_some() {
            ", baseline"
        } else {
            ""
        }
    )];
    for g in found {
        let before = g.before.map_or("new".to_owned(), |b| b.to_string());
        lines.push(format!(
            "  {}:{} {}: {before} -> {}",
            g.path, g.line, g.name, g.after
        ));
    }
    lines.join("\n")
}

pub fn render_text(inv: &Inventory, top: usize) -> String {
    let mut lines = vec![format!(
        "{:>10}  {:>8}  {:>7}  function",
        "complexity", "branches", "nesting"
    )];
    for f in ranked(inv, top) {
        lines.push(format!(
            "{:>10}  {:>8}  {:>7}  {}:{} {}",
            f.complexity, f.branches, f.max_nesting, f.path, f.line, f.name
        ));
    }
    let t = totals(inv);
    lines.push(format!(
        "{} functions in {} files: {} branches, total complexity {}, max complexity {}",
        t["functions"], t["files"], t["branches"], t["complexity"], t["max_complexity"]
    ));
    lines.join("\n")
}

/// `leesh complexity`: exit 1 on parse errors or ratchet regressions,
/// 2 (via `Err`) on invalid paths or baselines.
pub fn run(
    paths: &[PathBuf],
    root: &Path,
    format: &str,
    top: usize,
    baseline: Option<&Path>,
    max_complexity: Option<usize>,
) -> Result<u8, String> {
    let root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let ratchet = match (baseline, max_complexity) {
        (None, None) => None,
        (b, n) => Some(Ratchet {
            max_complexity: n.unwrap_or(0),
            baseline: b.map(load_baseline).transpose()?,
        }),
    };
    let selected = if paths.is_empty() {
        vec![root.clone()]
    } else {
        paths.to_vec()
    };
    let files = discover(&selected)?;
    let inv = inventory(&files, &root);
    if let Some(Ratchet {
        baseline: Some(old),
        ..
    }) = &ratchet
    {
        if let Some(f) = inv
            .functions
            .iter()
            .find(|f| Path::new(&f.path).is_absolute())
        {
            return Err(format!(
                "{} is outside the root {}; baseline paths are root-relative",
                f.path,
                root.display()
            ));
        }
        if !old.is_empty()
            && !inv.functions.is_empty()
            && !inv
                .functions
                .iter()
                .any(|f| old.iter().any(|(p, _, _)| *p == f.path))
        {
            return Err(format!(
                "no baseline path matches a scanned file; was it written with a different --root than {}?",
                root.display()
            ));
        }
    }
    let found = ratchet
        .as_ref()
        .map(|r| regressions(&inv, r))
        .unwrap_or_default();
    let active = ratchet.as_ref().map(|r| (r, found.as_slice()));
    if format == "json" {
        println!("{}", render_json_with(&inv, active));
    } else {
        println!("{}", render_text(&inv, top));
        if let Some((r, found)) = active {
            println!("{}", render_regressions(r, found));
        }
        for e in &inv.errors {
            eprintln!("{}:{}:{}: {}", e.path, e.line, e.column, e.message);
        }
    }
    Ok(u8::from(!inv.errors.is_empty() || !found.is_empty()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn one(source: &str) -> Vec<Function> {
        analyze_source(source, "m.py").unwrap()
    }

    #[test]
    fn counts_branches_and_complexity_separately() {
        let f = &one(
            "def f(xs):\n    if a and b and c:\n        return [x for x in xs if x if x > 1]\n    elif b:\n        pass\n    return 1 if a else 2\n",
        )[0];
        let kinds: Vec<_> = f.decisions.iter().map(|d| d.kind).collect();
        assert_eq!(
            kinds,
            ["If", "BoolOp", "comprehension", "If", "IfExp"],
            "{f:?}"
        );
        assert_eq!(f.branches, 5);
        // 1 + If + BoolOp(2) + comprehension(1+2) + elif + IfExp
        assert_eq!(f.complexity, 1 + 1 + 2 + 3 + 1 + 1);
        assert_eq!(f.max_nesting, 1, "elif stays at the if's depth");
        assert_eq!((f.decisions[0].line, f.decisions[0].column), (2, 5));
    }

    #[test]
    fn methods_and_nested_functions_are_separate() {
        let fs = one(
            "class C:\n    def m(self):\n        def inner():\n            while x:\n                pass\n        for y in z:\n            try:\n                pass\n            except E:\n                pass\n",
        );
        let names: Vec<_> = fs
            .iter()
            .map(|f| (f.name.as_str(), f.branches, f.max_nesting))
            .collect();
        assert_eq!(names, [("C.m", 2, 2), ("C.m.inner", 1, 1)]);
    }

    #[test]
    fn match_cases_and_async_for_count() {
        let f = &one(
            "async def f(x):\n    match x:\n        case 1:\n            pass\n        case _:\n            async for y in x:\n                pass\n",
        )[0];
        assert_eq!(f.branches, 3);
        assert_eq!(f.complexity, 4);
        assert_eq!(f.max_nesting, 2);
    }

    #[test]
    fn ratchet_pairs_duplicates_conservatively() {
        let src = "if c:\n    def f(x):\n        if x: pass\n        if x: pass\nelse:\n    def f(x):\n        if x: pass\n";
        let inv = Inventory {
            files: 1,
            functions: one(src),
            errors: vec![],
        };
        let row = |c| ("m.py".to_owned(), "f".to_owned(), c);
        let check = |baseline: Option<Vec<_>>, max| {
            regressions(
                &inv,
                &Ratchet {
                    max_complexity: max,
                    baseline,
                },
            )
            .iter()
            .map(|g| (g.before, g.after))
            .collect::<Vec<_>>()
        };
        assert!(check(Some(vec![row(3), row(2)]), 0).is_empty());
        assert_eq!(check(Some(vec![row(3)]), 0), [(None, 2)]);
        assert_eq!(check(Some(vec![row(2), row(2)]), 0), [(Some(2), 3)]);
        assert!(check(Some(vec![row(2), row(2)]), 3).is_empty());
        assert_eq!(check(None, 2), [(None, 3)]);
    }

    #[test]
    fn parse_errors_are_one_based() {
        let e = analyze_source("def broken(:\n", "bad.py").unwrap_err();
        assert_eq!((e.line, e.column), (1, 12));
    }
}
