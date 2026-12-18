//! Formal verification subsystem: Python `#@` specs -> IR -> Dafny 4.11 -> `dafny verify`.

mod audit;
pub mod counterexample;
pub mod emit_dafny;
pub mod ir;
pub mod ir_ops;
pub mod lint;
pub mod lower;
pub mod mutate;
pub(crate) mod profile;
pub mod runner;
pub mod setup;
pub mod spec;
pub mod spec_dsl;
mod strategies;
pub mod trust;

pub use mutate::{MutateOptions, run_mutate};
pub use trust::{DEFAULT_TRUST_LOCKFILE, TrustMode, TrustOptions, run_trust};

use crate::workspace;
use lower::VerifyError;
use rayon::prelude::*;
use ruff_python_ast as py;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Default)]
pub struct VerifyOptions {
    pub paths: Vec<PathBuf>,
    pub root: Option<PathBuf>,
    pub out: Option<PathBuf>,
    pub dafny: Option<PathBuf>,
    pub jobs: Option<usize>,
    pub timeout_seconds: Option<u64>,
    pub forbid_auto_axioms: bool,
    pub forbid_all_axioms: bool,
    /// `None` = all targets; `Some(None)` = git working-tree changes vs `HEAD`;
    /// `Some(Some(base))` = git diff `<base>...HEAD` + working-tree changes.
    pub changed: Option<Option<String>>,
    pub auto_setup: bool,
    /// `None` = follow `[verify].counterexamples` (default `true`); `Some(false)` disables.
    pub counterexamples: Option<bool>,
    pub summary: bool,
    pub analyze_proofs: bool,
    pub proof_stats: bool,
}

#[derive(Debug, Clone, Default)]
pub struct LintOptions {
    pub paths: Vec<PathBuf>,
    pub root: Option<PathBuf>,
    pub changed: Option<Option<String>>,
    pub strict: bool,
}

#[derive(Debug, Clone, Default)]
pub struct StubOptions {
    pub paths: Vec<PathBuf>,
    pub root: Option<PathBuf>,
}

#[derive(Debug, Clone)]
pub struct SummaryOptions {
    pub paths: Vec<PathBuf>,
    pub root: Option<PathBuf>,
    pub jobs: Option<usize>,
    pub changed: Option<Option<String>>,
    pub format: String,
}

impl Default for SummaryOptions {
    fn default() -> Self {
        Self {
            paths: Vec::new(),
            root: None,
            jobs: None,
            changed: None,
            format: "text".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct InspectOptions {
    pub paths: Vec<PathBuf>,
    pub root: Option<PathBuf>,
}

const SKIP_DIRS: &[&str] = &[
    "tests",
    "migrations",
    ".venv",
    "venv",
    "__pycache__",
    ".git",
    ".hg",
    ".svn",
    "node_modules",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".tox",
    ".nox",
    ".leesh-cache",
    "target",
    "build",
    "dist",
    "verify",
];

pub(crate) fn default_verify_jobs() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(4)
}

pub(crate) fn resolve_config_dafny(root: &Path, config_dafny: Option<&Path>) -> Option<PathBuf> {
    config_dafny.map(|p| {
        if p.is_relative() && p.components().count() > 1 {
            root.join(p)
        } else {
            p.to_path_buf()
        }
    })
}

fn ensure_writable_dir(dir: &Path) -> bool {
    if std::fs::create_dir_all(dir).is_err() {
        return false;
    }
    let probe = dir.join(format!(".leesh-write-probe-{}", std::process::id()));
    match std::fs::write(&probe, b"") {
        Ok(()) => {
            let _ = std::fs::remove_file(&probe);
            true
        }
        Err(_) => false,
    }
}

/// Resolve the `.dfy.gen` output directory for `leesh verify check`, returning
/// `(out_dir, fallback_companion_root)`.
///
/// When both `--out` and `[verify].out_dir` are omitted, defaults to
/// `<root>/.leesh-cache/verify` (falling back to a workspace-keyed temp dir if
/// `<root>` is read-only) while still discovering companion `.dfy` files under
/// `<root>/verify`.
fn resolve_out_dir_for_check(
    root: &Path,
    explicit_out: Option<&Path>,
    config_out: Option<&Path>,
) -> (PathBuf, Option<PathBuf>) {
    if let Some(p) = explicit_out {
        let dir = if p.is_absolute() {
            p.to_path_buf()
        } else {
            absolute(p)
        };
        return (dir, None);
    }
    if let Some(p) = config_out {
        let dir = if p.is_absolute() {
            p.to_path_buf()
        } else {
            root.join(p)
        };
        return (dir, None);
    }
    let cache_dir = root.join(".leesh-cache").join("verify");
    let out_dir = if ensure_writable_dir(&cache_dir) {
        cache_dir
    } else {
        let root_hash = setup::sha256_hex(root.to_string_lossy().as_bytes());
        std::env::temp_dir()
            .join("leesh-verify")
            .join(&root_hash[..16])
    };
    (out_dir, Some(root.join("verify")))
}

/// Resolve the `.dfy.gen` output directory for `leesh verify gen`, defaulting
/// to `[verify].out_dir` or `<root>/verify`.
fn resolve_out_dir_for_gen(
    root: &Path,
    explicit_out: Option<&Path>,
    config_out: Option<&Path>,
) -> PathBuf {
    if let Some(p) = explicit_out {
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            absolute(p)
        }
    } else if let Some(p) = config_out {
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            root.join(p)
        }
    } else {
        root.join("verify")
    }
}

fn print_transparency_notes(source_rel_path: &str, report: &lower::LowerReport) {
    if let Some(sidecar) = &report.sidecar_path
        && let Some(name) = sidecar.file_name().and_then(|n| n.to_str())
    {
        eprintln!("note: {source_rel_path}: loaded sidecar proofs from {name}");
    }
    if !report.has_verify_markers && !report.skipped_class_methods.is_empty() {
        eprintln!(
            "note: {source_rel_path}: skipped {} class method(s) without `#@ verify` ({})",
            report.skipped_class_methods.len(),
            report.skipped_class_methods.join(", ")
        );
    } else if report.has_verify_markers && !report.skipped_unmarked_callables.is_empty() {
        eprintln!(
            "note: {source_rel_path}: selective `#@ verify` mode skipped {} unmarked callable(s)",
            report.skipped_unmarked_callables.len()
        );
    }
    if !report.auto_axioms.is_empty() {
        eprintln!(
            "note: {source_rel_path}: auto-stubbed {} `{{:axiom}}` callable(s): {}",
            report.auto_axioms.len(),
            report.auto_axioms.join(", ")
        );
    }
}

fn parse_dafny_counts(summary: &str) -> (usize, usize) {
    // Parse "Dafny program verifier finished with N verified, M errors"
    let verified = summary
        .split(" verified")
        .next()
        .and_then(|prefix| prefix.split_whitespace().last())
        .and_then(|n| n.parse::<usize>().ok())
        .unwrap_or(0);
    let errors = summary
        .split(" error")
        .next()
        .and_then(|prefix| prefix.split_whitespace().last())
        .and_then(|n| n.parse::<usize>().ok())
        .unwrap_or(0);
    (verified, errors)
}

fn report_skipped_count(report: &lower::LowerReport) -> usize {
    if report.has_verify_markers {
        report.skipped_unmarked_callables.len()
    } else {
        report.skipped_class_methods.len()
    }
}

fn format_trust_categories(info: &trust::ModuleTrustInfo) -> String {
    if info.total_axioms() == 0 {
        return "0 axioms".to_string();
    }
    let mut parts: Vec<String> = Vec::new();
    if !info.auto_axioms.is_empty() {
        parts.push(format!(
            "{} auto-axiom(s): {}",
            info.auto_axioms.len(),
            info.auto_axioms.join(", ")
        ));
    }
    if !info.assume_pure.is_empty() {
        let items: Vec<String> = info
            .assume_pure
            .iter()
            .map(|e| format!("{} ({} ensures)", e.name, e.ensures.len()))
            .collect();
        parts.push(format!(
            "{} assume_pure: {}",
            info.assume_pure.len(),
            items.join(", ")
        ));
    }
    if !info.generated_axioms.is_empty() {
        parts.push(format!(
            "{} generated axiom(s): {}",
            info.generated_axioms.len(),
            info.generated_axioms.join(", ")
        ));
    }
    parts.join("; ")
}

fn print_trust_table(reports: &[(&lower::LowerReport, String)], root: Option<&Path>) {
    println!("Trust summary:");
    let mut total_verified = 0usize;
    let mut total_skipped = 0usize;
    let mut total_auto = 0usize;
    let mut total_assume_pure = 0usize;
    let mut total_generated = 0usize;
    let mut axiom_modules = 0usize;
    let mut sidecar_modules = 0usize;
    for (r, rel_mod) in reports {
        let info = trust::extract_module_trust(r, rel_mod, root);
        let verified = r.verified_callables.len();
        let skipped = report_skipped_count(r);
        total_verified += verified;
        total_skipped += skipped;
        total_auto += info.auto_axioms.len();
        total_assume_pure += info.assume_pure.len();
        total_generated += info.generated_axioms.len();
        if info.total_axioms() > 0 {
            axiom_modules += 1;
        }
        let sidecar = if r.sidecar_path.is_some() {
            sidecar_modules += 1;
            " +sidecar"
        } else {
            ""
        };
        let axiom_str = format_trust_categories(&info);
        println!(
            "  {}: {verified} verified, {skipped} skipped, {axiom_str}{sidecar}",
            r.ir.source_rel_path
        );
    }
    let total_all_axioms = total_auto + total_assume_pure + total_generated;
    println!(
        "Total: {} module(s) ({sidecar_modules} with sidecar) | {total_verified} verified callable(s), {total_skipped} skipped | {total_auto} auto-axiom(s), {total_assume_pure} assume_pure, {total_generated} generated axiom(s) ({total_all_axioms} trusted axiom(s) across {axiom_modules} module(s))",
        reports.len()
    );
}

#[derive(serde::Serialize)]
struct SummaryModuleJson {
    module: String,
    source_path: String,
    verified_callables: usize,
    skipped_callables: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    sidecar_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    sidecar_sha256: Option<String>,
    auto_axioms: Vec<String>,
    assume_pure: Vec<trust::AssumePureEntry>,
    generated_axioms: Vec<String>,
}

#[derive(serde::Serialize)]
struct SummaryTotalsJson {
    modules: usize,
    sidecar_modules: usize,
    verified_callables: usize,
    skipped_callables: usize,
    auto_axioms: usize,
    assume_pure: usize,
    generated_axioms: usize,
    total_axioms: usize,
    axiom_modules: usize,
}

#[derive(serde::Serialize)]
struct SummaryJson {
    version: u32,
    modules: Vec<SummaryModuleJson>,
    totals: SummaryTotalsJson,
}

fn render_trust_json(
    reports: &[(&lower::LowerReport, String)],
    root: Option<&Path>,
) -> Result<String, String> {
    let mut modules = Vec::with_capacity(reports.len());
    let mut totals = SummaryTotalsJson {
        modules: reports.len(),
        sidecar_modules: 0,
        verified_callables: 0,
        skipped_callables: 0,
        auto_axioms: 0,
        assume_pure: 0,
        generated_axioms: 0,
        total_axioms: 0,
        axiom_modules: 0,
    };
    for (r, rel_mod) in reports {
        let info = trust::extract_module_trust(r, rel_mod, root);
        let verified = r.verified_callables.len();
        let skipped = report_skipped_count(r);
        totals.verified_callables += verified;
        totals.skipped_callables += skipped;
        totals.auto_axioms += info.auto_axioms.len();
        totals.assume_pure += info.assume_pure.len();
        totals.generated_axioms += info.generated_axioms.len();
        totals.total_axioms += info.total_axioms();
        if info.total_axioms() > 0 {
            totals.axiom_modules += 1;
        }
        if info.sidecar_path.is_some() {
            totals.sidecar_modules += 1;
        }
        modules.push(SummaryModuleJson {
            module: info.module,
            source_path: info.source_path,
            verified_callables: verified,
            skipped_callables: skipped,
            sidecar_path: info.sidecar_path,
            sidecar_sha256: info.sidecar_sha256,
            auto_axioms: info.auto_axioms,
            assume_pure: info.assume_pure,
            generated_axioms: info.generated_axioms,
        });
    }
    modules.sort_by(|a, b| a.source_path.cmp(&b.source_path));
    serde_json::to_string_pretty(&SummaryJson {
        version: 1,
        modules,
        totals,
    })
    .map_err(|e| format!("failed to serialize summary json: {e}"))
}

fn run_git_lines(cwd: &Path, args: &[&str]) -> Result<Vec<String>, String> {
    let output = std::process::Command::new("git")
        .args(args)
        .current_dir(cwd)
        .output()
        .map_err(|e| format!("failed to run `git {}`: {e}", args.join(" ")))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "`git {}` failed: {}",
            args.join(" "),
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    Ok(stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect())
}

struct GitChangedFiles {
    py_files: BTreeSet<PathBuf>,
    sidecar_files: BTreeSet<PathBuf>,
}

fn collect_git_changed_files(root: &Path, base: Option<&str>) -> Result<GitChangedFiles, String> {
    let git_root_lines = run_git_lines(root, &["rev-parse", "--show-toplevel"])?;
    let git_root = PathBuf::from(
        git_root_lines
            .first()
            .ok_or_else(|| "cannot determine git repository root for --changed".to_owned())?,
    );
    let mut raw_paths: BTreeSet<String> = BTreeSet::new();
    let mut deleted_paths: BTreeSet<String> = BTreeSet::new();
    if let Some(base_ref) = base {
        let range = format!("{base_ref}...HEAD");
        for p in run_git_lines(
            &git_root,
            &["diff", "--name-only", "--diff-filter=ACMRTUXB", &range],
        )? {
            raw_paths.insert(p);
        }
        for p in run_git_lines(
            &git_root,
            &["diff", "--name-only", "--diff-filter=D", &range],
        )? {
            deleted_paths.insert(p);
        }
    }
    for p in run_git_lines(
        &git_root,
        &["diff", "--cached", "--name-only", "--diff-filter=ACMRTUXB"],
    )? {
        raw_paths.insert(p);
    }
    for p in run_git_lines(
        &git_root,
        &["diff", "--cached", "--name-only", "--diff-filter=D"],
    )? {
        deleted_paths.insert(p);
    }
    for p in run_git_lines(
        &git_root,
        &["diff", "--name-only", "--diff-filter=ACMRTUXB"],
    )? {
        raw_paths.insert(p);
    }
    for p in run_git_lines(&git_root, &["diff", "--name-only", "--diff-filter=D"])? {
        deleted_paths.insert(p);
    }
    for p in run_git_lines(&git_root, &["ls-files", "--others", "--exclude-standard"])? {
        raw_paths.insert(p);
    }

    let mut changed_py: BTreeSet<PathBuf> = BTreeSet::new();
    let mut changed_sidecars: BTreeSet<PathBuf> = BTreeSet::new();
    for rel in raw_paths {
        let abs = git_root.join(&rel);
        if let Some(stem_rel) = rel.strip_suffix(".py") {
            if abs.is_file() {
                changed_py.insert(abs.canonicalize().unwrap_or(abs));
            }
            let sibling_sc = git_root.join(format!("{stem_rel}.verify.dfy"));
            if sibling_sc.is_file() {
                changed_sidecars.insert(sibling_sc.canonicalize().unwrap_or(sibling_sc));
            }
        } else if let Some(stem_rel) = rel.strip_suffix(".verify.dfy") {
            if abs.is_file() {
                changed_sidecars.insert(abs.canonicalize().unwrap_or(abs));
            }
            let paired_py = git_root.join(format!("{stem_rel}.py"));
            if paired_py.is_file() {
                changed_py.insert(paired_py.canonicalize().unwrap_or(paired_py));
            }
        }
    }
    for rel in deleted_paths {
        if let Some(stem_rel) = rel.strip_suffix(".py") {
            let sibling_sc = git_root.join(format!("{stem_rel}.verify.dfy"));
            if sibling_sc.is_file() {
                changed_sidecars.insert(sibling_sc.canonicalize().unwrap_or(sibling_sc));
            }
        }
    }
    Ok(GitChangedFiles {
        py_files: changed_py,
        sidecar_files: changed_sidecars,
    })
}

fn dotted_module_for_py(
    py_path: &Path,
    root: &Path,
    src_roots: &[PathBuf],
) -> Option<(String, bool)> {
    let best_src = src_roots
        .iter()
        .filter(|sr| py_path.starts_with(sr))
        .max_by_key(|sr| sr.components().count());
    let rel = best_src
        .and_then(|sr| py_path.strip_prefix(sr).ok())
        .or_else(|| py_path.strip_prefix(root).ok())?;
    let is_init = rel.file_name().and_then(|n| n.to_str()) == Some("__init__.py");
    let no_ext = rel.with_extension("");
    let mut parts: Vec<String> = no_ext
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(s) => s.to_str().map(ToOwned::to_owned),
            _ => None,
        })
        .collect();
    if is_init && parts.last().is_some_and(|p| p == "__init__") {
        parts.pop();
    }
    if parts.is_empty() {
        None
    } else {
        Some((parts.join("."), is_init))
    }
}

fn collect_imports_from_stmts(
    stmts: &[py::Stmt],
    current_mod: &str,
    current_is_init: bool,
    module_to_file: &HashMap<String, PathBuf>,
    imported_out: &mut BTreeSet<PathBuf>,
) {
    for stmt in stmts {
        match stmt {
            py::Stmt::Import(imp) => {
                for alias in &imp.names {
                    let full = alias.name.as_str();
                    if let Some(p) = module_to_file.get(full) {
                        imported_out.insert(p.clone());
                    }
                    // Also check package prefixes (e.g. `import pkg.sub` -> `pkg/__init__.py`).
                    let mut prefix = full;
                    while let Some((parent, _)) = prefix.rsplit_once('.') {
                        if let Some(p) = module_to_file.get(parent) {
                            imported_out.insert(p.clone());
                        }
                        prefix = parent;
                    }
                }
            }
            py::Stmt::ImportFrom(imp) => {
                let base_mod: Option<String> = if imp.level == 0 {
                    imp.module.as_ref().map(|m| m.as_str().to_string())
                } else {
                    let mut pkg_parts: Vec<&str> = if current_mod.is_empty() {
                        Vec::new()
                    } else {
                        current_mod.split('.').collect()
                    };
                    if !current_is_init && !pkg_parts.is_empty() {
                        pkg_parts.pop();
                    }
                    let ascend = (imp.level as usize).saturating_sub(1);
                    if ascend > pkg_parts.len() {
                        None
                    } else {
                        pkg_parts.truncate(pkg_parts.len() - ascend);
                        if let Some(m) = &imp.module {
                            pkg_parts.extend(m.as_str().split('.'));
                        }
                        Some(pkg_parts.join("."))
                    }
                };
                if let Some(ref bm) = base_mod {
                    if !bm.is_empty()
                        && let Some(p) = module_to_file.get(bm)
                    {
                        imported_out.insert(p.clone());
                    }
                    for alias in &imp.names {
                        let name = alias.name.as_str();
                        if name == "*" {
                            continue;
                        }
                        let cand = if bm.is_empty() {
                            name.to_string()
                        } else {
                            format!("{bm}.{name}")
                        };
                        if let Some(p) = module_to_file.get(&cand) {
                            imported_out.insert(p.clone());
                        }
                    }
                }
            }
            py::Stmt::If(node) => {
                collect_imports_from_stmts(
                    &node.body,
                    current_mod,
                    current_is_init,
                    module_to_file,
                    imported_out,
                );
                for clause in &node.elif_else_clauses {
                    collect_imports_from_stmts(
                        &clause.body,
                        current_mod,
                        current_is_init,
                        module_to_file,
                        imported_out,
                    );
                }
            }
            py::Stmt::Try(node) => {
                collect_imports_from_stmts(
                    &node.body,
                    current_mod,
                    current_is_init,
                    module_to_file,
                    imported_out,
                );
                for h in &node.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    collect_imports_from_stmts(
                        &eh.body,
                        current_mod,
                        current_is_init,
                        module_to_file,
                        imported_out,
                    );
                }
                collect_imports_from_stmts(
                    &node.orelse,
                    current_mod,
                    current_is_init,
                    module_to_file,
                    imported_out,
                );
                collect_imports_from_stmts(
                    &node.finalbody,
                    current_mod,
                    current_is_init,
                    module_to_file,
                    imported_out,
                );
            }
            py::Stmt::FunctionDef(node) => {
                collect_imports_from_stmts(
                    &node.body,
                    current_mod,
                    current_is_init,
                    module_to_file,
                    imported_out,
                );
            }
            py::Stmt::ClassDef(node) => {
                collect_imports_from_stmts(
                    &node.body,
                    current_mod,
                    current_is_init,
                    module_to_file,
                    imported_out,
                );
            }
            py::Stmt::With(node) => {
                collect_imports_from_stmts(
                    &node.body,
                    current_mod,
                    current_is_init,
                    module_to_file,
                    imported_out,
                );
            }
            _ => {}
        }
    }
}

/// Build a reverse workspace import dependency map (`imported_file -> set of importing files`)
/// and return the transitive closure of `direct_changed`.
pub(crate) fn expand_changed_py_transitively(
    resolved_root: &Path,
    direct_changed: &BTreeSet<PathBuf>,
) -> BTreeSet<PathBuf> {
    if direct_changed.is_empty() {
        return BTreeSet::new();
    }
    let src_roots = discover_src_roots(resolved_root);
    let mut all_py: BTreeSet<PathBuf> = BTreeSet::new();
    for sr in discover_verify_roots(resolved_root) {
        if let Ok(files) = walk_py_files(&sr, false, resolved_root) {
            all_py.extend(files);
        }
    }

    let mut module_to_file: HashMap<String, PathBuf> = HashMap::with_capacity(all_py.len());
    let mut file_info: Vec<(PathBuf, String, bool)> = Vec::with_capacity(all_py.len());
    for py_path in &all_py {
        if let Some((mod_name, is_init)) = dotted_module_for_py(py_path, resolved_root, &src_roots)
        {
            module_to_file
                .entry(mod_name.clone())
                .or_insert_with(|| py_path.clone());
            file_info.push((py_path.clone(), mod_name, is_init));
        }
    }

    let mut reverse_deps: HashMap<PathBuf, BTreeSet<PathBuf>> = HashMap::new();
    for (py_path, mod_name, is_init) in &file_info {
        let Ok(src) = std::fs::read_to_string(py_path) else {
            continue;
        };
        if !src.contains("import") {
            continue;
        }
        let Ok(parsed) = ruff_python_parser::parse_module(&src) else {
            continue;
        };
        let stmts: Vec<py::Stmt> = parsed.into_syntax().body.into_iter().collect();
        let mut imported = BTreeSet::new();
        collect_imports_from_stmts(&stmts, mod_name, *is_init, &module_to_file, &mut imported);
        for dep in imported {
            if dep != *py_path {
                reverse_deps.entry(dep).or_default().insert(py_path.clone());
            }
        }
    }

    let mut visited: BTreeSet<PathBuf> = BTreeSet::new();
    let mut queue: VecDeque<PathBuf> = VecDeque::new();
    for p in direct_changed {
        let canon = p.canonicalize().unwrap_or_else(|_| p.clone());
        if visited.insert(canon.clone()) {
            queue.push_back(canon);
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(importers) = reverse_deps.get(&cur) {
            for imp in importers {
                if visited.insert(imp.clone()) {
                    queue.push_back(imp.clone());
                }
            }
        }
    }
    visited
}

pub(crate) fn apply_changed_filter(
    py_files: Vec<PathBuf>,
    resolved_root: &Path,
    changed: &Option<Option<String>>,
) -> Result<Vec<PathBuf>, String> {
    let (filtered, _) = apply_changed_filter_with_sidecars(py_files, resolved_root, changed)?;
    Ok(filtered)
}

fn apply_changed_filter_with_sidecars(
    py_files: Vec<PathBuf>,
    resolved_root: &Path,
    changed: &Option<Option<String>>,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    let Some(base_opt) = changed else {
        return Ok((py_files, Vec::new()));
    };
    let git_changed = collect_git_changed_files(resolved_root, base_opt.as_deref())?;
    let expanded = expand_changed_py_transitively(resolved_root, &git_changed.py_files);
    let filtered_py = py_files
        .into_iter()
        .filter(|p| {
            let canon = p.canonicalize().unwrap_or_else(|_| p.clone());
            expanded.contains(&canon)
        })
        .collect();
    let changed_sidecars: Vec<PathBuf> = git_changed.sidecar_files.into_iter().collect();
    Ok((filtered_py, changed_sidecars))
}

fn lower_and_emit_unit(
    py_path: &Path,
    resolved_root: &Path,
    src_roots: &[PathBuf],
    out_dir: &Path,
    fallback_companion_root: Option<&Path>,
) -> Result<(runner::GeneratedUnit, lower::LowerReport), VerifyError> {
    lower_selected_unit(
        py_path,
        resolved_root,
        src_roots,
        out_dir,
        fallback_companion_root,
        lower::Selection::Contracts,
        &[],
    )
}

fn lower_selected_unit(
    py_path: &Path,
    resolved_root: &Path,
    src_roots: &[PathBuf],
    out_dir: &Path,
    fallback_companion_root: Option<&Path>,
    mode: lower::Selection,
    names: &[String],
) -> Result<(runner::GeneratedUnit, lower::LowerReport), VerifyError> {
    let (rel_module_no_ext, source_rel_path) =
        compute_module_paths(py_path, resolved_root, src_roots);
    let cache_rel_no_ext =
        compute_cache_rel_path(py_path, resolved_root, src_roots, &rel_module_no_ext);
    let report = lower::lower_selected(
        py_path,
        &rel_module_no_ext,
        &source_rel_path,
        src_roots.to_vec(),
        Some(resolved_root), mode, names,
    )
    .map_err(|err| {
        if mode == lower::Selection::Contracts && !lower::file_has_verify_markers(py_path) {
            VerifyError::new(format!(
                "{}\ntip: `{source_rel_path}` has no `#@ verify` markers (all top-level functions are lowered). Add `#@ verify` above specific functions/methods for selective mode, or run `leesh verify inspect {source_rel_path}` to see which callables are READY vs BLOCKED.",
                err.message
            ))
        } else {
            err
        }
    })?;
    let cache_rel_no_ext = if mode == lower::Selection::Contracts {
        cache_rel_no_ext
    } else {
        format!("__python__/{cache_rel_no_ext}/{}", names[0])
    };
    let emitted = emit_dafny::emit_module_with_map(&report.ir);
    let label = if mode == lower::Selection::Contracts {
        rel_module_no_ext
    } else {
        audit::validate(&report, &emitted.code)?;
        format!("{rel_module_no_ext}::{}", names[0])
    };
    let unit = runner::write_generated_dfy_with_cache_key(
        out_dir,
        fallback_companion_root,
        &label,
        &cache_rel_no_ext,
        py_path,
        &emitted.code,
        emitted.source_map,
    )?;
    if mode != lower::Selection::Contracts && unit.companion_path.is_some() {
        return Err(VerifyError::new(
            "automatic verification requires the generated file, not a companion".to_owned(),
        ));
    }
    Ok((unit, report))
}

/// Generate `.dfy.gen` files for all target Python modules.
/// Returns process exit code (`0` on success).
pub fn run_gen(opts: &VerifyOptions) -> Result<u8, String> {
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let verify_cfg = workspace::load_verify_config(&resolved_root)?;
    let py_files = collect_verify_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?;
    let py_files = apply_changed_filter(py_files, &resolved_root, &opts.changed)?;
    if py_files.is_empty() {
        if opts.changed.is_some() {
            println!("No changed files with #@ verify annotations found.");
        } else {
            println!("No files with #@ verify annotations found.");
        }
        return Ok(0);
    }

    let src_roots = discover_src_roots(&resolved_root);
    let out_dir = resolve_out_dir_for_gen(
        &resolved_root,
        opts.out.as_deref(),
        verify_cfg.out_dir.as_deref(),
    );
    let jobs = opts
        .jobs
        .or(verify_cfg.jobs)
        .unwrap_or_else(default_verify_jobs)
        .max(1);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .build()
        .map_err(|e| format!("failed to build thread pool: {e}"))?;

    let results: Vec<Result<(runner::GeneratedUnit, lower::LowerReport), VerifyError>> = pool
        .install(|| {
            py_files
                .par_iter()
                .map(|py_path| {
                    lower_and_emit_unit(py_path, &resolved_root, &src_roots, &out_dir, None)
                })
                .collect()
        });

    for res in results {
        let (unit, report) = res.map_err(|e| e.message)?;
        println!("generated {}", unit.gen_path.display());
        print_transparency_notes(&report.ir.source_rel_path, &report);
    }
    Ok(0)
}

fn print_lint_findings(findings: &[lint::VerifyLintFinding]) {
    for f in findings {
        match f.severity {
            lint::LintSeverity::Error => {
                eprintln!("error[{}] {}:{}: {}", f.code, f.path, f.line, f.message);
            }
            lint::LintSeverity::Warning => {
                eprintln!("warning[{}] {}:{}: {}", f.code, f.path, f.line, f.message);
            }
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum BranchSlot {
    TopLevel(usize),
    DataclassMethod(usize, usize),
    EnumMethod(usize, usize),
}

#[derive(Debug, Clone, Copy)]
enum BranchArm {
    Then,
    Else,
}

fn get_branch_fn(ir: &ir::ModuleIr, slot: BranchSlot) -> &ir::FunctionDecl {
    match slot {
        BranchSlot::TopLevel(i) => &ir.functions[i],
        BranchSlot::DataclassMethod(d, m) => &ir.dataclasses[d].methods[m],
        BranchSlot::EnumMethod(e, m) => &ir.enums[e].methods[m],
    }
}

fn get_branch_fn_mut(ir: &mut ir::ModuleIr, slot: BranchSlot) -> &mut ir::FunctionDecl {
    match slot {
        BranchSlot::TopLevel(i) => &mut ir.functions[i],
        BranchSlot::DataclassMethod(d, m) => &mut ir.dataclasses[d].methods[m],
        BranchSlot::EnumMethod(e, m) => &mut ir.enums[e].methods[m],
    }
}

fn collect_branch_arms_body(
    body: &ir::FnBody,
    file: &str,
    line: usize,
    out: &mut Vec<(String, usize, BranchArm)>,
) {
    match body {
        ir::FnBody::Expr(e) => collect_branch_arms_expr(e, file, line, out),
        ir::FnBody::Stmts(stmts) => collect_branch_arms_stmts(stmts, file, line, out),
    }
}

fn collect_branch_arms_stmts(
    stmts: &[ir::Stmt],
    file: &str,
    line: usize,
    out: &mut Vec<(String, usize, BranchArm)>,
) {
    for stmt in stmts {
        match stmt {
            ir::Stmt::Located(loc, inner) => {
                collect_branch_arms_stmts(
                    std::slice::from_ref(inner.as_ref()),
                    &loc.path,
                    loc.line,
                    out,
                );
            }
            ir::Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                out.push((file.to_string(), line, BranchArm::Then));
                if !else_body.is_empty() {
                    out.push((file.to_string(), line, BranchArm::Else));
                }
                collect_branch_arms_stmts(then_body, file, line, out);
                collect_branch_arms_stmts(else_body, file, line, out);
            }
            ir::Stmt::Match { arms, .. } => {
                for (_, arm_stmts) in arms {
                    collect_branch_arms_stmts(arm_stmts, file, line, out);
                }
            }
            ir::Stmt::While { body, .. } => {
                collect_branch_arms_stmts(body, file, line, out);
            }
            _ => {}
        }
    }
}

fn collect_branch_arms_expr(
    expr: &ir::Expr,
    file: &str,
    line: usize,
    out: &mut Vec<(String, usize, BranchArm)>,
) {
    match expr {
        ir::Expr::If {
            then_br, else_br, ..
        } => {
            out.push((file.to_string(), line, BranchArm::Then));
            out.push((file.to_string(), line, BranchArm::Else));
            collect_branch_arms_expr(then_br, file, line, out);
            collect_branch_arms_expr(else_br, file, line, out);
        }
        ir::Expr::Let { val, body, .. } => {
            collect_branch_arms_expr(val, file, line, out);
            collect_branch_arms_expr(body, file, line, out);
        }
        ir::Expr::Match { arms, .. } => {
            for (_, arm) in arms {
                collect_branch_arms_expr(arm, file, line, out);
            }
        }
        ir::Expr::Assert { body, loc, .. } => {
            let (f, l) = loc
                .as_ref()
                .map(|s| (s.path.as_str(), s.line))
                .unwrap_or((file, line));
            collect_branch_arms_expr(body, f, l, out);
        }
        _ => {}
    }
}

fn inject_assert_false_entry(body: &mut ir::FnBody) {
    match body {
        ir::FnBody::Expr(e) => {
            let orig = e.clone();
            *e = ir::Expr::Assert {
                expr: "false".to_string(),
                body: Box::new(orig),
                loc: None,
            };
        }
        ir::FnBody::Stmts(stmts) => {
            stmts.insert(0, ir::Stmt::Assert("false".to_string()));
        }
    }
}

fn inject_assert_false_nth_arm_body(
    body: &mut ir::FnBody,
    target: usize,
    cursor: &mut usize,
) -> bool {
    match body {
        ir::FnBody::Expr(e) => inject_assert_false_nth_arm_expr(e, target, cursor),
        ir::FnBody::Stmts(stmts) => inject_assert_false_nth_arm_stmts(stmts, target, cursor),
    }
}

fn inject_assert_false_nth_arm_stmts(
    stmts: &mut [ir::Stmt],
    target: usize,
    cursor: &mut usize,
) -> bool {
    for stmt in stmts {
        match stmt {
            ir::Stmt::Located(_, inner) => {
                if inject_assert_false_nth_arm_stmts(
                    std::slice::from_mut(inner.as_mut()),
                    target,
                    cursor,
                ) {
                    return true;
                }
            }
            ir::Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if *cursor == target {
                    then_body.insert(0, ir::Stmt::Assert("false".to_string()));
                    return true;
                }
                *cursor += 1;
                if !else_body.is_empty() {
                    if *cursor == target {
                        else_body.insert(0, ir::Stmt::Assert("false".to_string()));
                        return true;
                    }
                    *cursor += 1;
                }
                if inject_assert_false_nth_arm_stmts(then_body, target, cursor)
                    || inject_assert_false_nth_arm_stmts(else_body, target, cursor)
                {
                    return true;
                }
            }
            ir::Stmt::Match { arms, .. } => {
                for (_, arm_stmts) in arms {
                    if inject_assert_false_nth_arm_stmts(arm_stmts, target, cursor) {
                        return true;
                    }
                }
            }
            ir::Stmt::While { body, .. } => {
                if inject_assert_false_nth_arm_stmts(body, target, cursor) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn inject_assert_false_nth_arm_expr(
    expr: &mut ir::Expr,
    target: usize,
    cursor: &mut usize,
) -> bool {
    match expr {
        ir::Expr::If {
            then_br, else_br, ..
        } => {
            if *cursor == target {
                let orig = then_br.as_ref().clone();
                **then_br = ir::Expr::Assert {
                    expr: "false".to_string(),
                    body: Box::new(orig),
                    loc: None,
                };
                return true;
            }
            *cursor += 1;
            if *cursor == target {
                let orig = else_br.as_ref().clone();
                **else_br = ir::Expr::Assert {
                    expr: "false".to_string(),
                    body: Box::new(orig),
                    loc: None,
                };
                return true;
            }
            *cursor += 1;
            inject_assert_false_nth_arm_expr(then_br, target, cursor)
                || inject_assert_false_nth_arm_expr(else_br, target, cursor)
        }
        ir::Expr::Let { val, body, .. } => {
            inject_assert_false_nth_arm_expr(val, target, cursor)
                || inject_assert_false_nth_arm_expr(body, target, cursor)
        }
        ir::Expr::Match { arms, .. } => {
            for (_, arm) in arms {
                if inject_assert_false_nth_arm_expr(arm, target, cursor) {
                    return true;
                }
            }
            false
        }
        ir::Expr::Assert { body, .. } => inject_assert_false_nth_arm_expr(body, target, cursor),
        _ => false,
    }
}

fn dafny_proves_assert_false(
    dafny_bin: &Path,
    probe_ir: &ir::ModuleIr,
    filter_symbol: &str,
    timeout_seconds: u64,
) -> bool {
    let dfy = emit_dafny::emit_module(probe_ir);
    let filter_arg = format!("--filter-symbol={filter_symbol}");
    let Ok(output) =
        runner::run_dafny_stdin(dafny_bin, &dfy, Some(timeout_seconds), &[&filter_arg])
    else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}\n{stderr}");
    // Soundness guard: only treat as proven dead if Dafny actually verified >= 1 obligation.
    let (verified, errors) = combined
        .lines()
        .rev()
        .find(|l| l.contains("Dafny program verifier finished"))
        .map(parse_dafny_counts)
        .unwrap_or((0, 1));
    verified > 0 && errors == 0
}

/// Probe explicit `if`/`else` arms in verified target-file callables for static unreachability
/// (e.g., dead NaN/Inf branches caused by `#@ assume_pure` axioms or over-constrained `requires`).
pub(crate) fn check_dead_branches_for_report(
    dafny_bin: &Path,
    report: &lower::LowerReport,
    timeout_seconds: Option<u64>,
) -> Vec<String> {
    const MAX_PROBES_PER_MODULE: usize = 16;
    let probe_timeout = timeout_seconds.unwrap_or(10).min(10);
    let ir = &report.ir;
    let verified_set: BTreeSet<&str> = report
        .verified_callables
        .iter()
        .map(String::as_str)
        .collect();

    let mut targets: Vec<(BranchSlot, String)> = Vec::new();
    for (i, f) in ir.functions.iter().enumerate() {
        if !f.assume_pure
            && f.body.is_some()
            && verified_set.contains(f.name.as_str())
            && f.loc.as_ref().is_some_and(|l| l.path == ir.source_rel_path)
        {
            targets.push((BranchSlot::TopLevel(i), f.name.clone()));
        }
    }
    for (d, dc) in ir.dataclasses.iter().enumerate() {
        for (m, method) in dc.methods.iter().enumerate() {
            let qual = format!("{}.{}", dc.name, method.name);
            if !method.assume_pure
                && method.body.is_some()
                && verified_set.contains(qual.as_str())
                && method
                    .loc
                    .as_ref()
                    .is_some_and(|l| l.path == ir.source_rel_path)
            {
                targets.push((BranchSlot::DataclassMethod(d, m), qual));
            }
        }
    }
    for (e, en) in ir.enums.iter().enumerate() {
        for (m, method) in en.methods.iter().enumerate() {
            let qual = format!("{}.{}", en.name, method.name);
            if !method.assume_pure
                && method.body.is_some()
                && verified_set.contains(qual.as_str())
                && method
                    .loc
                    .as_ref()
                    .is_some_and(|l| l.path == ir.source_rel_path)
            {
                targets.push((BranchSlot::EnumMethod(e, m), qual));
            }
        }
    }

    let mut warnings = Vec::new();
    let mut probes_used = 0usize;

    for (slot, callable) in targets {
        if probes_used >= MAX_PROBES_PER_MODULE {
            break;
        }
        let decl = get_branch_fn(ir, slot);
        let Some(body) = &decl.body else {
            continue;
        };
        let default_file = decl
            .loc
            .as_ref()
            .map(|l| l.path.clone())
            .unwrap_or_else(|| ir.source_rel_path.clone());
        let default_line = decl.loc.as_ref().map(|l| l.line).unwrap_or(1);

        let mut arms = Vec::new();
        collect_branch_arms_body(body, &default_file, default_line, &mut arms);
        if arms.is_empty() {
            continue;
        }

        let filter_symbol = format!("{}.{callable}.", ir.module_name);

        // First check if the callable's entry itself is contradictory (already covered by Dafny's
        // `--analyze-proofs` contradictory-precondition check); skip noisy per-arm warnings if so.
        let mut entry_ir = ir.clone();
        if let Some(b) = get_branch_fn_mut(&mut entry_ir, slot).body.as_mut() {
            inject_assert_false_entry(b);
        }
        if dafny_proves_assert_false(dafny_bin, &entry_ir, &filter_symbol, probe_timeout) {
            continue;
        }

        for (arm_idx, (file, line, arm_kind)) in arms.into_iter().enumerate() {
            if probes_used >= MAX_PROBES_PER_MODULE {
                break;
            }
            probes_used += 1;
            let mut probe_ir = ir.clone();
            let mut cursor = 0usize;
            if let Some(b) = get_branch_fn_mut(&mut probe_ir, slot).body.as_mut()
                && inject_assert_false_nth_arm_body(b, arm_idx, &mut cursor)
                && dafny_proves_assert_false(dafny_bin, &probe_ir, &filter_symbol, probe_timeout)
            {
                let arm_label = match arm_kind {
                    BranchArm::Then => "`if` then-branch",
                    BranchArm::Else => "`else` branch",
                };
                warnings.push(format!(
                    "Warning: {file}:{line}: {arm_label} in `{callable}` is statically unreachable (dead branch — check preconditions or `#@ assume_pure` axioms)"
                ));
            }
        }
    }

    warnings
}

/// Generate `.dfy.gen` files and formally verify each target with `dafny verify` in parallel.
/// Returns exit code: `0` if all verified, `1` if verification failed, `Err` (-> exit 2) on tool/parse error.
pub fn run_check(opts: &VerifyOptions) -> Result<u8, String> {
    run_selected_check(opts, lower::Selection::Contracts, &[], None)
}

pub fn run_selected_check(
    opts: &VerifyOptions,
    mode: lower::Selection,
    names: &[String],
    report_path: Option<&Path>,
) -> Result<u8, String> {
    use lower::Selection;
    if mode == Selection::Contracts && report_path.is_some() {
        return Err("--report requires --auto or --python-tests".into());
    }
    if let Some(path) = report_path
        && (path.is_symlink()
            || path.extension().is_some_and(|ext| {
                ext.eq_ignore_ascii_case("py") || ext.eq_ignore_ascii_case("pyi")
            }))
    {
        return Err("--report cannot overwrite Python source or a symbolic link".into());
    }
    let mut audit = Vec::new();
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let verify_cfg = workspace::load_verify_config(&resolved_root)?;
    if mode != Selection::Contracts && opts.changed.is_some() {
        return Err("--changed only supports contract verification".into());
    }
    let mut targets = Vec::new();
    let workspace = if mode == Selection::Automatic {
        Some(workspace::load_metadata(&resolved_root)?)
    } else {
        None
    };
    let translation_mode = if workspace.as_ref().is_some_and(|w| w.policy.verified) {
        Selection::Verified
    } else {
        mode
    };
    let py_files = if mode == Selection::Contracts {
        if !names.is_empty() {
            return Err("--function requires --auto or --python-tests".into());
        }
        collect_verify_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?
    } else {
        targets = python_targets(&opts.paths, &resolved_root, mode, names, workspace.as_ref())?;
        targets
            .iter()
            .map(|(path, _)| path.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    };
    let (py_files, changed_sidecars) =
        apply_changed_filter_with_sidecars(py_files, &resolved_root, &opts.changed)?;

    // Run meta-linter before invoking Dafny so VER001/VER002 fail fast without wasting solver cycles.
    let lint_findings = lint::lint_workspace_or_targets_with_sidecars(
        &resolved_root,
        &py_files,
        &opts.paths,
        opts.changed.is_some(),
        &changed_sidecars,
    );
    if !lint_findings.is_empty() {
        print_lint_findings(&lint_findings);
        if lint_findings
            .iter()
            .any(|f| f.severity == lint::LintSeverity::Error)
        {
            return Ok(1);
        }
    }

    if py_files.is_empty() {
        if opts.changed.is_some() {
            println!("No changed files with #@ verify annotations found.");
        } else {
            println!("No files with #@ verify annotations found.");
        }
        return Ok(0);
    }

    let config_dafny = resolve_config_dafny(&resolved_root, verify_cfg.dafny.as_deref());
    let auto_setup = opts.auto_setup || verify_cfg.auto_setup.unwrap_or(false);
    let dafny_bin = runner::resolve_dafny_bin_or_setup(
        opts.dafny.as_deref(),
        config_dafny.as_deref(),
        auto_setup,
    )
    .map_err(|e| e.message)?;

    let src_roots = discover_src_roots(&resolved_root);
    let (out_dir, fallback_companion_root) = resolve_out_dir_for_check(
        &resolved_root,
        opts.out.as_deref(),
        verify_cfg.out_dir.as_deref(),
    );
    let jobs = opts
        .jobs
        .or(verify_cfg.jobs)
        .unwrap_or_else(default_verify_jobs)
        .max(1);
    let timeout_seconds = opts.timeout_seconds.or(verify_cfg.timeout_seconds);
    let forbid_auto_axioms =
        opts.forbid_auto_axioms || verify_cfg.forbid_auto_axioms.unwrap_or(false);
    let forbid_all_axioms = opts.forbid_all_axioms || mode != Selection::Contracts;
    let extract_counterexamples = opts
        .counterexamples
        .or(verify_cfg.counterexamples)
        .unwrap_or(true);
    let run_opts = runner::RunDafnyOptions {
        timeout_seconds,
        extract_counterexamples,
        analyze_proofs: opts.analyze_proofs,
        proof_stats: opts.proof_stats,
    };

    let pool = rayon::ThreadPoolBuilder::new()
        // Deeply nested Python and transitive type resolution can exceed
        // Rayon's default worker stack, especially in debug builds.
        .stack_size(32 * 1024 * 1024)
        .num_threads(jobs)
        .build()
        .map_err(|e| format!("failed to build thread pool: {e}"))?;

    struct CheckUnitResult {
        outcome: runner::CheckOutcome,
        report: lower::LowerReport,
        dead_branch_warnings: Vec<String>,
    }

    if mode == Selection::Contracts {
        targets.extend(py_files.into_iter().map(|path| (path, Vec::new())));
    }
    let results: Vec<Result<CheckUnitResult, VerifyError>> = pool.install(|| {
        targets
            .par_iter()
            .map(|(py_path, names)| {
                let (unit, report) = lower_selected_unit(
                    py_path,
                    &resolved_root,
                    &src_roots,
                    &out_dir,
                    fallback_companion_root.as_deref(),
                    translation_mode,
                    names,
                )?;
                let outcome = runner::verify_unit_with_run_options(&dafny_bin, unit, run_opts)?;
                if outcome.passed && mode != Selection::Contracts {
                    audit::check_domain(&dafny_bin, &report, &names[0], timeout_seconds)?;
                }
                let verified_without_errors = outcome.passed
                    || outcome
                        .output
                        .contains("Compilation failed because warnings were found");
                let dead_branch_warnings = if opts.analyze_proofs && verified_without_errors {
                    check_dead_branches_for_report(&dafny_bin, &report, timeout_seconds)
                } else {
                    Vec::new()
                };
                Ok(CheckUnitResult {
                    outcome,
                    report,
                    dead_branch_warnings,
                })
            })
            .collect()
    });

    let mut all_passed = true;
    let mut passed_modules = 0usize;
    let mut without_obligations = 0usize;
    let mut total_verified_obligations = 0usize;
    let mut total_errors = 0usize;
    let mut collected_reports: Vec<(lower::LowerReport, String)> =
        Vec::with_capacity(results.len());

    for ((path, names), res) in targets.iter().zip(results) {
        let target = || {
            format!(
                "{}::{}",
                path.strip_prefix(&resolved_root).unwrap_or(path).display(),
                names[0]
            )
        };
        let CheckUnitResult {
            outcome,
            report,
            dead_branch_warnings,
        } = match res {
            Ok(unit) => unit,
            Err(e) if mode != Selection::Contracts => {
                all_passed = false;
                eprintln!("BLOCKED {} {}", target(), e.message);
                if report_path.is_some() {
                    audit.push(audit::blocked(target(), &e.message));
                }
                continue;
            }
            Err(e) => return Err(e.message),
        };
        let rel_mod = outcome.unit.rel_module_no_ext.clone();
        if mode == Selection::Contracts {
            print_transparency_notes(&report.ir.source_rel_path, &report);
        }

        let (v_cnt, e_cnt) = parse_dafny_counts(&outcome.summary);
        if mode != Selection::Contracts
            && !outcome.passed
            && !outcome.summary.contains("Dafny program verifier finished")
        {
            all_passed = false;
            eprintln!("BLOCKED {rel_mod}\n{}", outcome.output.trim_end());
            if report_path.is_some() {
                audit.push(audit::blocked(target(), &outcome.output));
            }
            continue;
        }
        total_verified_obligations += v_cnt;
        total_errors += e_cnt;

        let trust_info = trust::extract_module_trust(&report, &rel_mod, Some(&resolved_root));
        let auto_axiom_violation = forbid_auto_axioms && !trust_info.auto_axioms.is_empty();
        let all_axiom_violation = forbid_all_axioms && trust_info.total_axioms() > 0;
        let empty_test = mode == Selection::PythonTests && v_cnt == 0;
        if empty_test && outcome.passed {
            eprintln!("FAIL {rel_mod}: no verified proof obligations for Python tests");
        }
        let passed = outcome.passed && !empty_test && !auto_axiom_violation && !all_axiom_violation;
        let empty = mode == Selection::Automatic && passed && v_cnt == 0;
        if report_path.is_some() {
            let status = if empty {
                "empty"
            } else if passed {
                "passed"
            } else {
                "failed"
            };
            audit.push(audit::checked(target(), status, v_cnt, &report, &outcome));
        }
        if empty {
            without_obligations += 1;
            println!("NO OBLIGATIONS {rel_mod}");
        } else if passed {
            passed_modules += 1;
            let suffix = if outcome.summary.is_empty() {
                String::new()
            } else {
                format!(" ({})", outcome.summary)
            };
            println!(
                "PASS {} [{}]{}",
                outcome.unit.rel_module_no_ext,
                outcome.verified_path.display(),
                suffix
            );
            // Surface any Dafny warnings even when exit status is 0.
            let warnings: Vec<&str> = outcome
                .output
                .lines()
                .filter(|l| l.contains("Warning:"))
                .collect();
            for w in warnings {
                eprintln!("  {w}");
            }
            for w in &dead_branch_warnings {
                eprintln!("  {w}");
            }
        } else {
            all_passed = false;
            if auto_axiom_violation {
                eprintln!(
                    "FAIL {} [{}]: auto-stubbed `{{:axiom}}` callable(s) forbidden by --forbid-auto-axioms: {}",
                    outcome.unit.rel_module_no_ext,
                    outcome.verified_path.display(),
                    trust_info.auto_axioms.join(", ")
                );
            }
            if all_axiom_violation {
                eprintln!(
                    "FAIL {} [{}]: trusted axiom(s) forbidden by --forbid-all-axioms: {}",
                    outcome.unit.rel_module_no_ext,
                    outcome.verified_path.display(),
                    format_trust_categories(&trust_info)
                );
            }
            if !outcome.passed {
                eprintln!(
                    "FAIL {} [{}]",
                    outcome.unit.rel_module_no_ext,
                    outcome.verified_path.display()
                );
                if !outcome.output.trim().is_empty() {
                    eprintln!("{}", outcome.output.trim_end());
                    if mode == Selection::PythonTests
                        && let Ok(source) = std::fs::read_to_string(path)
                    {
                        for call in counterexample::regression_calls(
                            &outcome.output,
                            &source,
                            &report.ir.source_rel_path,
                        ) {
                            eprintln!("  Candidate regression: {call}");
                        }
                    }
                }
                for w in &dead_branch_warnings {
                    eprintln!("  {w}");
                }
            }
        }
        collected_reports.push((report, rel_mod));
    }

    let report_refs: Vec<(&lower::LowerReport, String)> = collected_reports
        .iter()
        .map(|(r, m)| (r, m.clone()))
        .collect();
    if mode != Selection::Contracts {
        if let Some(path) = report_path {
            audit::write(path, mode, audit)?;
        }
        let checked = collected_reports.len();
        println!(
            "Python verification: {passed_modules} passed, {} failed, {} blocked, {without_obligations} without obligations ({} targets, {total_verified_obligations} Dafny obligations verified, {total_errors} errors)",
            checked - passed_modules - without_obligations,
            targets.len() - checked,
            targets.len()
        );
        if !opts.summary {
            return Ok(u8::from(!all_passed));
        }
    }
    if opts.summary {
        println!();
        print_trust_table(&report_refs, Some(&resolved_root));
    } else {
        let verified_callables: usize = collected_reports
            .iter()
            .map(|(r, _)| r.verified_callables.len())
            .sum();
        let skipped_callables: usize = collected_reports
            .iter()
            .map(|(r, _)| report_skipped_count(r))
            .sum();
        let mut auto_n = 0usize;
        let mut ap_n = 0usize;
        let mut gen_n = 0usize;
        for (r, m) in &collected_reports {
            let info = trust::extract_module_trust(r, m, Some(&resolved_root));
            auto_n += info.auto_axioms.len();
            ap_n += info.assume_pure.len();
            gen_n += info.generated_axioms.len();
        }
        let axiom_total = auto_n + ap_n + gen_n;
        println!(
            "Summary: {passed_modules}/{} module(s) passed ({total_verified_obligations} verified, {total_errors} errors) | {verified_callables} verified callable(s), {skipped_callables} skipped, {axiom_total} trusted axiom(s) ({auto_n} auto, {ap_n} assume_pure, {gen_n} generated)",
            collected_reports.len()
        );
    }

    Ok(u8::from(!all_passed))
}

/// Print a fast per-module trust summary (verified callables, skipped callables, sidecars,
/// and all 3 trusted `{:axiom}` categories) without invoking Dafny.
pub fn run_summary(opts: &SummaryOptions) -> Result<u8, String> {
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let verify_cfg = workspace::load_verify_config(&resolved_root)?;
    let py_files = collect_verify_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?;
    let py_files = apply_changed_filter(py_files, &resolved_root, &opts.changed)?;
    if py_files.is_empty() {
        if opts.format == "json" {
            println!("{}", render_trust_json(&[], Some(&resolved_root))?);
        } else if opts.changed.is_some() {
            println!("No changed files with #@ verify annotations found.");
        } else {
            println!("No files with #@ verify annotations found.");
        }
        return Ok(0);
    }

    let src_roots = discover_src_roots(&resolved_root);
    let jobs = opts
        .jobs
        .or(verify_cfg.jobs)
        .unwrap_or_else(default_verify_jobs)
        .max(1);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .build()
        .map_err(|e| format!("failed to build thread pool: {e}"))?;

    let results: Vec<Result<(lower::LowerReport, String), VerifyError>> = pool.install(|| {
        py_files
            .par_iter()
            .map(|py_path| {
                let (rel_module_no_ext, source_rel_path) =
                    compute_module_paths(py_path, &resolved_root, &src_roots);
                let report = lower::lower_file_with_report(
                    py_path,
                    &rel_module_no_ext,
                    &source_rel_path,
                    src_roots.clone(),
                    Some(&resolved_root),
                )?;
                Ok((report, rel_module_no_ext))
            })
            .collect()
    });

    let mut reports = Vec::with_capacity(results.len());
    for res in results {
        reports.push(res.map_err(|e| e.message)?);
    }
    let refs: Vec<(&lower::LowerReport, String)> =
        reports.iter().map(|(r, m)| (r, m.clone())).collect();
    if opts.format == "json" {
        println!("{}", render_trust_json(&refs, Some(&resolved_root))?);
    } else {
        print_trust_table(&refs, Some(&resolved_root));
    }
    Ok(0)
}

/// Inspect every top-level function and class method in target files independently,
/// reporting READY (with exact generated Dafny signature & union constructors) vs BLOCKED.
pub fn run_inspect(opts: &InspectOptions) -> Result<u8, String> {
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let src_roots = discover_src_roots(&resolved_root);
    let py_files = collect_inspect_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?;
    if py_files.is_empty() {
        if opts.paths.is_empty() {
            println!(
                "No files with #@ verify annotations found. Pass Python files or directories to inspect: `leesh verify inspect <path>...`"
            );
            return Ok(0);
        }
        return Err("no Python files found in the specified paths".into());
    }

    for (file_idx, py_path) in py_files.iter().enumerate() {
        if file_idx > 0 {
            println!();
        }
        let (rel_module_no_ext, source_rel_path) =
            compute_module_paths(py_path, &resolved_root, &src_roots);
        let report = lower::inspect_file(
            py_path,
            &rel_module_no_ext,
            &source_rel_path,
            src_roots.clone(),
            Some(&resolved_root),
        )
        .map_err(|e| e.message)?;

        println!("=== {} ===", report.source_rel_path);
        let mut ready_count = 0usize;
        let mut assume_pure_count = 0usize;
        let mut blocked_count = 0usize;
        for c in &report.callables {
            let mut tag = String::new();
            if c.marked_verify {
                tag.push_str("[#@ verify] ");
            }
            if c.is_property {
                tag.push_str("[@property] ");
            }
            match &c.outcome {
                lower::InspectOutcome::Ready {
                    dafny_name,
                    is_method,
                    is_static,
                    params,
                    ret_ty,
                    unions,
                    auto_axioms,
                    renamed,
                } => {
                    ready_count += 1;
                    let static_kw = if *is_static { "static " } else { "" };
                    let kind_kw = if *is_method { "method" } else { "function" };
                    let params_s: Vec<String> =
                        params.iter().map(|(n, t)| format!("{n}: {t}")).collect();
                    let ret_s = if *is_method {
                        format!(" returns (result: {ret_ty})")
                    } else {
                        format!(": {ret_ty}")
                    };
                    println!(
                        "  READY       {tag}{} (line {}) -> {static_kw}{kind_kw} {dafny_name}({}){ret_s}",
                        c.py_name,
                        c.line,
                        params_s.join(", ")
                    );
                    for u in unions {
                        println!(
                            "                union {} = {}",
                            u.union_name,
                            u.constructors.join(" | ")
                        );
                    }
                    if !renamed.is_empty() {
                        println!("                renamed: {}", renamed.join(", "));
                    }
                    if !auto_axioms.is_empty() {
                        println!("                auto-axioms: {}", auto_axioms.join(", "));
                    }
                }
                lower::InspectOutcome::AssumePure {
                    dafny_name,
                    is_static,
                    params,
                    ret_ty,
                } => {
                    assume_pure_count += 1;
                    let static_kw = if *is_static { "static " } else { "" };
                    let params_s: Vec<String> =
                        params.iter().map(|(n, t)| format!("{n}: {t}")).collect();
                    println!(
                        "  ASSUME_PURE {tag}{} (line {}) -> {static_kw}function {{:axiom}} {dafny_name}({}): {ret_ty}",
                        c.py_name,
                        c.line,
                        params_s.join(", ")
                    );
                }
                lower::InspectOutcome::Blocked { reason } => {
                    blocked_count += 1;
                    println!(
                        "  BLOCKED     {tag}{} (line {}): {reason}",
                        c.py_name, c.line
                    );
                }
            }
        }
        if !report.constants.is_empty() {
            let consts: Vec<String> = report
                .constants
                .iter()
                .map(|(n, t)| format!("{n}: {t}"))
                .collect();
            println!("Constants: {}", consts.join(", "));
        }
        if !report.properties.is_empty() {
            println!("Properties: {}", report.properties.join(", "));
        }
        if let Some(unit) = report.time_unit {
            println!("Time unit: {unit}");
        }
        if assume_pure_count > 0 {
            println!(
                "Summary: {ready_count} READY, {assume_pure_count} ASSUME_PURE, {blocked_count} BLOCKED ({} total)",
                report.callables.len()
            );
        } else {
            println!(
                "Summary: {ready_count} READY, {blocked_count} BLOCKED ({} total)",
                report.callables.len()
            );
        }
    }

    Ok(0)
}

/// Lint verification specs and `.verify.dfy` sidecars for orphan/stale files, forbidden proof escapes,
/// and unused ghost helpers without invoking Dafny.
pub fn run_lint(opts: &LintOptions) -> Result<u8, String> {
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let mut py_files =
        collect_verify_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?;
    py_files.retain(|p| p.extension().is_some_and(|ext| ext == "py"));
    let (py_files, changed_sidecars) =
        apply_changed_filter_with_sidecars(py_files, &resolved_root, &opts.changed)?;

    let findings = lint::lint_workspace_or_targets_with_sidecars(
        &resolved_root,
        &py_files,
        &opts.paths,
        opts.changed.is_some(),
        &changed_sidecars,
    );
    if findings.is_empty() {
        println!("No verification lint findings.");
        return Ok(0);
    }

    print_lint_findings(&findings);
    let has_error = findings
        .iter()
        .any(|f| f.severity == lint::LintSeverity::Error);
    let has_warning = findings
        .iter()
        .any(|f| f.severity == lint::LintSeverity::Warning);
    if has_error || (opts.strict && has_warning) {
        Ok(1)
    } else {
        Ok(0)
    }
}

/// Emit typed Dafny sidecar stubs (`.verify.dfy`) for target Python modules without invoking Dafny.
pub fn run_stub(opts: &StubOptions) -> Result<u8, String> {
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let src_roots = discover_src_roots(&resolved_root);
    let py_files = collect_inspect_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?;
    if py_files.is_empty() {
        if opts.paths.is_empty() {
            println!(
                "No files with #@ verify annotations found. Pass Python files or directories: `leesh verify stub <path>...`"
            );
            return Ok(0);
        }
        return Err("no Python files found in the specified paths".into());
    }

    for (idx, py_path) in py_files.iter().enumerate() {
        if idx > 0 {
            println!();
        }
        let (rel_module_no_ext, source_rel_path) =
            compute_module_paths(py_path, &resolved_root, &src_roots);
        let report = lower::lower_file_with_report(
            py_path,
            &rel_module_no_ext,
            &source_rel_path,
            src_roots.clone(),
            Some(&resolved_root),
        )
        .map_err(|e| e.message)?;
        print!("{}", lint::format_module_stub(&report));
    }

    Ok(0)
}

/// Download and install pinned Dafny 4.11.0 into the managed cache.
pub fn run_setup(force: bool) -> Result<u8, String> {
    setup::run_setup(force)
}

fn absolute(path: &Path) -> PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

pub(crate) fn resolve_workspace_root(
    paths: &[PathBuf],
    explicit_root: Option<&Path>,
) -> Result<PathBuf, VerifyError> {
    if let Some(r) = explicit_root {
        let abs = absolute(r);
        return Ok(abs.canonicalize().unwrap_or(abs));
    }
    if let Some(first) = paths.first() {
        let abs = absolute(first);
        if abs.exists() {
            let start = if abs.is_file() {
                abs.parent().unwrap_or(&abs)
            } else {
                &abs
            };
            return Ok(workspace::find_root(start));
        }
    }
    let cwd = std::env::current_dir()
        .map_err(|e| VerifyError::new(format!("cannot read current directory: {e}")))?;
    Ok(workspace::find_root(&cwd))
}

/// Locate Python source roots cheaply from `root/src`, `leesh.toml` `[[packages]]`,
/// `pyproject.toml` `[tool.uv.workspace].members`, `packages/*/src`, and `root`.
/// Does NOT walk or parse the workspace.
pub fn discover_src_roots(root: &Path) -> Vec<PathBuf> {
    let mut roots: Vec<PathBuf> = Vec::new();
    let mut push_unique = |p: PathBuf| {
        if p.is_dir() {
            let canon = p.canonicalize().unwrap_or(p);
            if !roots.contains(&canon) {
                roots.push(canon);
            }
        }
    };

    push_unique(root.join("src"));

    let leesh_toml = root.join("leesh.toml");
    if let Ok(text) = std::fs::read_to_string(&leesh_toml)
        && let Ok(val) = toml::from_str::<toml::Value>(&text)
        && let Some(pkgs) = val.get("packages").and_then(|v| v.as_array())
    {
        for pkg in pkgs {
            if let Some(rel) = pkg.get("path").and_then(|v| v.as_str()) {
                let pkg_root = root.join(rel);
                push_unique(pkg_root.join("src"));
                push_unique(pkg_root);
            }
        }
    }

    let pyproject_toml = root.join("pyproject.toml");
    if let Ok(text) = std::fs::read_to_string(&pyproject_toml)
        && let Ok(val) = toml::from_str::<toml::Value>(&text)
        && let Some(members) = val
            .get("tool")
            .and_then(|t| t.get("uv"))
            .and_then(|u| u.get("workspace"))
            .and_then(|w| w.get("members"))
            .and_then(|m| m.as_array())
    {
        for member in members {
            if let Some(rel) = member.as_str() {
                if let Some(prefix) = rel.strip_suffix("/*") {
                    if let Ok(entries) = std::fs::read_dir(root.join(prefix)) {
                        let mut dirs: Vec<PathBuf> = entries
                            .filter_map(Result::ok)
                            .map(|e| e.path())
                            .filter(|p| p.is_dir())
                            .collect();
                        dirs.sort();
                        for dir in dirs {
                            push_unique(dir.join("src"));
                            push_unique(dir);
                        }
                    }
                } else {
                    let pkg_root = root.join(rel);
                    push_unique(pkg_root.join("src"));
                    push_unique(pkg_root);
                }
            }
        }
    }

    let packages_dir = root.join("packages");
    if let Ok(entries) = std::fs::read_dir(&packages_dir) {
        let mut dirs: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        dirs.sort();
        for dir in dirs {
            push_unique(dir.join("src"));
        }
    }

    push_unique(root.to_path_buf());
    roots
}

/// Locate the workspace `src/` roots (including `[[packages]]` `src/` roots) to scan
/// during auto-discovery of `#@ verify` files. Falls back to `root` only for flat
/// projects with no `src/` directories.
pub fn discover_verify_roots(root: &Path) -> Vec<PathBuf> {
    let mut roots: Vec<PathBuf> = Vec::new();
    let mut push_unique = |p: PathBuf| {
        if p.is_dir() {
            let canon = p.canonicalize().unwrap_or(p);
            if !roots.contains(&canon) {
                roots.push(canon);
            }
        }
    };

    push_unique(root.join("src"));

    let leesh_toml = root.join("leesh.toml");
    if let Ok(text) = std::fs::read_to_string(&leesh_toml)
        && let Ok(val) = toml::from_str::<toml::Value>(&text)
        && let Some(pkgs) = val.get("packages").and_then(|v| v.as_array())
    {
        for pkg in pkgs {
            if let Some(rel) = pkg.get("path").and_then(|v| v.as_str()) {
                let pkg_root = root.join(rel);
                let pkg_src = pkg_root.join("src");
                if pkg_src.is_dir() {
                    push_unique(pkg_src);
                } else {
                    push_unique(pkg_root);
                }
            }
        }
    }

    let pyproject_toml = root.join("pyproject.toml");
    if let Ok(text) = std::fs::read_to_string(&pyproject_toml)
        && let Ok(val) = toml::from_str::<toml::Value>(&text)
        && let Some(members) = val
            .get("tool")
            .and_then(|t| t.get("uv"))
            .and_then(|u| u.get("workspace"))
            .and_then(|w| w.get("members"))
            .and_then(|m| m.as_array())
    {
        for member in members {
            if let Some(rel) = member.as_str() {
                if let Some(prefix) = rel.strip_suffix("/*") {
                    if let Ok(entries) = std::fs::read_dir(root.join(prefix)) {
                        let mut dirs: Vec<PathBuf> = entries
                            .filter_map(Result::ok)
                            .map(|e| e.path())
                            .filter(|p| p.is_dir())
                            .collect();
                        dirs.sort();
                        for dir in dirs {
                            push_unique(dir.join("src"));
                        }
                    }
                } else {
                    push_unique(root.join(rel).join("src"));
                }
            }
        }
    }

    let packages_dir = root.join("packages");
    if let Ok(entries) = std::fs::read_dir(&packages_dir) {
        let mut dirs: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        dirs.sort();
        for dir in dirs {
            push_unique(dir.join("src"));
        }
    }

    drop(push_unique);
    if roots.is_empty() && root.is_dir() {
        roots.push(root.canonicalize().unwrap_or_else(|_| root.to_path_buf()));
    }
    roots.sort();
    roots
}

pub(crate) fn should_skip_dir(entry: &walkdir::DirEntry) -> bool {
    if !entry.file_type().is_dir() {
        return false;
    }
    let name = entry.file_name().to_string_lossy();
    SKIP_DIRS.contains(&name.as_ref()) || entry.path().join("pyvenv.cfg").is_file()
}

fn check_py_verify_discovery(py_path: &Path, root: &Path) -> Result<bool, VerifyError> {
    let Ok(source) = std::fs::read_to_string(py_path) else {
        return Ok(false);
    };
    if !spec::file_has_any_known_directive(&source) {
        return Ok(false);
    }
    let rel = py_path
        .strip_prefix(root)
        .unwrap_or(py_path)
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "/");
    match ruff_python_parser::parse_module(&source) {
        Ok(parsed) => {
            let stmts: Vec<py::Stmt> = parsed.into_syntax().body.into_iter().collect();
            let line_index = spec::LineIndex::new(&source);
            let specs = spec::extract_file_specs(&source, &stmts, &line_index)
                .map_err(|err| VerifyError::new(format!("{rel}: {err}")))?;
            Ok(specs.has_any_verify_marker())
        }
        Err(_) => {
            let dirs = spec::parse_raw_directives(&source)
                .map_err(|err| VerifyError::new(format!("{rel}: {err}")))?;
            Ok(dirs.iter().any(|d| d.kind == spec::DirectiveKind::Verify))
        }
    }
}

fn walk_py_files(
    dir: &Path,
    require_verify_marker: bool,
    root: &Path,
) -> Result<Vec<PathBuf>, VerifyError> {
    let mut candidates: Vec<PathBuf> = walkdir::WalkDir::new(dir)
        .into_iter()
        .filter_entry(|e| e.depth() == 0 || !should_skip_dir(e))
        .filter_map(Result::ok)
        .filter(|e| e.file_type().is_file() && e.path().extension().is_some_and(|ext| ext == "py"))
        .map(|e| {
            let p = e.into_path();
            p.canonicalize().unwrap_or(p)
        })
        .collect();
    candidates.sort();
    candidates.dedup();
    if require_verify_marker {
        let mut verified = Vec::new();
        for p in candidates {
            if check_py_verify_discovery(&p, root)? {
                verified.push(p);
            }
        }
        Ok(verified)
    } else {
        Ok(candidates)
    }
}

pub(crate) fn resolve_input_path(raw: &Path, root: &Path) -> Result<PathBuf, VerifyError> {
    let abs = absolute(raw);
    let candidate = if abs.exists() {
        abs
    } else {
        let under_root = root.join(raw);
        if under_root.exists() {
            under_root
        } else {
            return Err(VerifyError::new(format!(
                "no such file or directory: {}",
                raw.display()
            )));
        }
    };
    Ok(candidate.canonicalize().unwrap_or(candidate))
}

pub(crate) fn collect_verify_targets(
    paths: &[PathBuf],
    root: &Path,
) -> Result<Vec<PathBuf>, VerifyError> {
    if paths.is_empty() {
        let mut discovered = BTreeSet::new();
        for sr in discover_verify_roots(root) {
            for file in walk_py_files(&sr, true, root)? {
                discovered.insert(file);
            }
        }
        return Ok(discovered.into_iter().collect());
    }

    let mut files = BTreeSet::new();
    for raw in paths {
        let canon = resolve_input_path(raw, root)?;
        if canon.is_file() {
            files.insert(canon);
        } else if canon.is_dir() {
            for file in walk_py_files(&canon, true, root)? {
                files.insert(file);
            }
        }
    }
    Ok(files.into_iter().collect())
}

// Keep each root independent. An unsupported sibling must not hide a failing test,
// and generic dataclasses may have different specializations in different proofs.
fn python_targets(
    paths: &[PathBuf],
    root: &Path,
    mode: lower::Selection,
    names: &[String],
    workspace: Option<&workspace::Workspace>,
) -> Result<Vec<(PathBuf, Vec<String>)>, String> {
    let mut files = BTreeSet::new();
    let roots = if paths.is_empty() {
        vec![root.to_path_buf()]
    } else {
        paths.to_vec()
    };
    for raw in roots {
        let path = resolve_input_path(&raw, root).map_err(|e| e.message)?;
        if path.is_file() {
            files.insert(path);
            continue;
        }
        for py in walk_py_files(&path, false, root).map_err(|e| e.message)? {
            let stem = py.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
            if let Some(ws) = &workspace {
                if !ws.classify(&py).is_some_and(|c| c.layer == "core") {
                    continue;
                }
            } else if !(stem.starts_with("test_") || stem.ends_with("_test")) {
                continue;
            }
            files.insert(py);
        }
    }
    if !names.is_empty() && files.len() != 1 {
        return Err("--function requires a single Python file".into());
    }
    let mut targets = Vec::new();
    for file in files {
        let source = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
        let parsed = ruff_python_parser::parse_module(&source)
            .map_err(|e| format!("{}: {e}", file.display()))?;
        let mut found = BTreeSet::new();
        for stmt in &parsed.syntax().body {
            let py::Stmt::FunctionDef(f) = stmt else {
                continue;
            };
            let name = f.name.as_str().to_string();
            if mode == lower::Selection::PythonTests && !name.starts_with("test_") {
                continue;
            }
            if names.is_empty() || names.contains(&name) {
                found.insert(name);
            }
        }
        if let Some(name) = names.iter().find(|name| !found.contains(*name)) {
            return Err(format!(
                "{}: no matching top-level target '{name}'",
                file.display()
            ));
        }
        targets.extend(found.into_iter().map(|name| (file.clone(), vec![name])));
    }
    if targets.is_empty() {
        return Err("no matching Python verification targets found".into());
    }
    Ok(targets)
}

fn collect_inspect_targets(paths: &[PathBuf], root: &Path) -> Result<Vec<PathBuf>, VerifyError> {
    if paths.is_empty() {
        return collect_verify_targets(paths, root);
    }

    let mut files = BTreeSet::new();
    for raw in paths {
        let canon = resolve_input_path(raw, root)?;
        if canon.is_file() {
            files.insert(canon);
        } else if canon.is_dir() {
            for file in walk_py_files(&canon, false, root)? {
                files.insert(file);
            }
        }
    }
    Ok(files.into_iter().collect())
}

pub(crate) fn compute_module_paths(
    py_path: &Path,
    root: &Path,
    src_roots: &[PathBuf],
) -> (String, String) {
    let source_rel = py_path
        .strip_prefix(root)
        .unwrap_or(py_path)
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "/");

    // Pick the longest matching `src_root` prefix so `src/coverwatch/...` becomes `coverwatch/...`.
    let best_src = src_roots
        .iter()
        .filter(|sr| py_path.starts_with(sr))
        .max_by_key(|sr| sr.components().count());

    let rel_mod = best_src
        .and_then(|sr| py_path.strip_prefix(sr).ok())
        .or_else(|| py_path.strip_prefix(root).ok())
        .unwrap_or(py_path)
        .with_extension("")
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "/");

    (rel_mod, source_rel)
}

fn sanitize_cache_prefix(path: &Path) -> String {
    let mut parts = Vec::new();
    for comp in path.components() {
        if let std::path::Component::Normal(os) = comp {
            let s = os.to_string_lossy();
            let clean: String = s
                .chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '.' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect();
            if !clean.is_empty() && clean != "." && clean != ".." {
                parts.push(clean);
            }
        }
    }
    parts.join("/")
}

/// Compute a package-collision-safe relative path for `.dfy.gen` output files.
///
/// - Standard single-package `root/src/<mod>.py` and flat `root/<mod>.py` keep `<mod>`
///   (preserving backwards compatibility with `<root>/verify/<mod>.dfy` companions).
/// - Multi-package layouts like `packages/a/src/common.py` and `packages/b/src/common.py`
///   prefix with their sanitized source-root path (`packages/a/src/common` vs
///   `packages/b/src/common`) so parallel rayon workers never overwrite each other's cache files.
pub(crate) fn compute_cache_rel_path(
    py_path: &Path,
    root: &Path,
    src_roots: &[PathBuf],
    rel_module_no_ext: &str,
) -> String {
    let canon_root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let best_src = src_roots
        .iter()
        .filter(|sr| py_path.starts_with(sr))
        .max_by_key(|sr| sr.components().count());

    if let Some(sr) = best_src {
        if let Ok(sr_rel) = sr
            .strip_prefix(&canon_root)
            .or_else(|_| sr.strip_prefix(root))
        {
            let prefix = sanitize_cache_prefix(sr_rel);
            if prefix == "src" {
                return rel_module_no_ext.to_string();
            }
            if prefix.is_empty() {
                if canon_root.join("src").is_dir() {
                    return format!("__root__/{rel_module_no_ext}");
                }
                return rel_module_no_ext.to_string();
            }
            return format!("{prefix}/{rel_module_no_ext}");
        }
        let hash = setup::sha256_hex(sr.to_string_lossy().as_bytes());
        return format!("ext_{}/{rel_module_no_ext}", &hash[..12]);
    }

    rel_module_no_ext.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::emit_dafny::emit_module;
    use crate::verify::lower::lower_file;
    use crate::verify::spec::{LineIndex, extract_file_specs, parse_raw_directives};

    #[test]
    fn parses_multiline_spec_and_attaches_to_def() {
        let src = r#"
#@ spec function Allowed(xs: seq<string>): set<string>
#@   ensures "" !in Allowed(xs)
#@ {
#@   (set m | m in xs :: m) - {""}
#@ }

#@ verify
#@ requires x >= 0
#@ ensures result >= x
#@   && result == x + 1
def inc(x: int) -> int:
    #@ assert x >= 0
    return x + 1
"#;
        let parsed = ruff_python_parser::parse_module(src).unwrap();
        let stmts = parsed.into_syntax().body;
        let line_index = LineIndex::new(src);
        let specs = extract_file_specs(src, &stmts, &line_index).unwrap();

        assert_eq!(specs.module_specs.len(), 1);
        assert!(specs.module_specs[0].contains("function Allowed"));
        assert!(specs.module_specs[0].contains("ensures \"\" !in Allowed(xs)"));

        assert_eq!(specs.fn_specs.len(), 1);
        let fn_spec = specs.fn_specs.values().next().unwrap();
        assert!(fn_spec.verify);
        assert_eq!(fn_spec.requires, vec!["x >= 0"]);
        assert_eq!(fn_spec.ensures, vec!["result >= x\n  && result == x + 1"]);

        assert_eq!(specs.inline_specs.len(), 1);
        assert_eq!(specs.inline_specs[0].text, "x >= 0");
    }

    #[test]
    fn parses_body_top_specs_and_assume_pure() {
        let src = r#"
#@ assume_pure
def helper(s: str) -> str:
    """Docstring."""
    #@ ensures result == s
    return s
"#;
        let parsed = ruff_python_parser::parse_module(src).unwrap();
        let stmts = parsed.into_syntax().body;
        let line_index = LineIndex::new(src);
        let specs = extract_file_specs(src, &stmts, &line_index).unwrap();
        let fn_spec = specs.fn_specs.values().next().unwrap();
        assert!(fn_spec.assume_pure);
        assert_eq!(fn_spec.ensures, vec!["result == s"]);
    }

    #[test]
    fn rejects_unknown_directive() {
        let err = parse_raw_directives("#@ bogus foo\ndef f() -> int: return 1\n").unwrap_err();
        assert!(err.contains("unknown or misplaced"));
    }

    fn write_temp_pkg(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("leesh_verify_test_{name}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (rel, content) in files {
            let p = dir.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, content).unwrap();
        }
        dir
    }

    #[test]
    fn lowers_wave0_style_enum_dataclass_union_and_kwarg_reorder() {
        let dir = write_temp_pkg(
            "wave0",
            &[
                (
                    "src/pkg/models.py",
                    r#"
from dataclasses import dataclass
from enum import StrEnum
from uuid import UUID

class Status(StrEnum):
    OPEN = "open"
    CLOSED = "closed"

TERMINAL: frozenset[Status] = frozenset({Status.CLOSED})

class Rejection(StrEnum):
    ALREADY_CLOSED = "already_closed"

@dataclass(frozen=True)
class Task:
    id: UUID
    status: Status
    org_id: UUID | None = None

@dataclass(frozen=True)
class Transition:
    task_id: UUID
    new_status: Status
    org_id: UUID | None = None
"#,
                ),
                (
                    "src/pkg/logic.py",
                    r#"
from pkg.models import TERMINAL, Rejection, Status, Task, Transition

#@ verify
#@ ensures result.Rejection? <==> task.status in TERMINAL
#@ ensures result.Transition? ==> result.transition.new_status == Status.CLOSED
def close_task(task: Task) -> Transition | Rejection:
    if task.status in TERMINAL:
        return Rejection.ALREADY_CLOSED
    return Transition(org_id=task.org_id, task_id=task.id, new_status=Status.CLOSED)
"#,
                ),
            ],
        );

        let target = dir.join("src/pkg/logic.py");
        let ir = lower_file(
            &target,
            "pkg/logic",
            "src/pkg/logic.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        assert!(dfy.contains("datatype Transition_or_Rejection ="));
        assert!(dfy.contains("| Transition(transition: Transition)"));
        assert!(dfy.contains("| Rejection(rejection: Rejection)"));
        assert!(dfy.contains("Transition.Transition(task.id, Status.CLOSED, task.org_id)"));
        assert!(dfy.contains("ensures result.Rejection? <==> task.status in TERMINAL"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_wave1_style_merged_union_set_comp_and_flow_narrowing() {
        let dir = write_temp_pkg(
            "wave1",
            &[
                (
                    "src/pkg/auth_models.py",
                    r#"
from dataclasses import dataclass
from enum import StrEnum

class Reason(StrEnum):
    DENIED = "denied"

@dataclass(frozen=True)
class Allowed:
    pass

@dataclass(frozen=True)
class Denied:
    reason: Reason

def norm(s: str | None) -> str:
    return (s or "").strip().casefold()
"#,
                ),
                (
                    "src/pkg/auth.py",
                    r#"
from collections.abc import Collection
from datetime import UTC, datetime
from enum import StrEnum
from uuid import UUID

from pkg.auth_models import Allowed, Denied, Reason, norm

class EntityKind(StrEnum):
    SUB = "sub"

def _utc(dt: datetime) -> datetime:
    return dt.astimezone(UTC) if dt.tzinfo is not None else dt.replace(tzinfo=UTC)

def check_send(*, grants: Collection[str], sender: str, source: str | None) -> Allowed | Denied:
    allowed = {norm(m) for m in grants} - {""}
    if norm(source) not in allowed:
        return Denied(Reason.DENIED)
    if norm(sender) not in allowed:
        return Denied(Reason.DENIED)
    return Allowed()

def check_thread(
    *,
    entity_type: str | None,
    thread_id: UUID | None,
    threads: Collection[UUID],
    created_at: datetime,
    cutoff: datetime,
) -> bool:
    direct = entity_type == EntityKind.SUB.value
    by_thread = thread_id is not None and thread_id in threads
    if not (direct or by_thread):
        return False
    return _utc(created_at) < _utc(cutoff)
"#,
                ),
            ],
        );

        let target = dir.join("src/pkg/auth.py");
        let ir = lower_file(
            &target,
            "pkg/auth",
            "src/pkg/auth.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        // All-dataclass union merges cleanly into a single datatype.
        assert!(dfy.contains("datatype Allowed_or_Denied ="));
        assert!(dfy.contains("| Allowed\n"));
        assert!(dfy.contains("| Denied(reason: Reason)"));
        // Enum .value helper emitted when read.
        assert!(dfy.contains("function EntityKind_value(e: EntityKind): string"));
        // Flow narrowing `.value` on `thread_id`.
        assert!(dfy.contains("thread_id.Some? && thread_id.value in threads"));
        // Leading underscore helper sanitized cleanly.
        assert!(dfy.contains("function py_utc(dt: DateTime): DateTime"));
        // Set comprehension lowered cleanly.
        assert!(dfy.contains("(set m | m in grants :: norm(Some(m))) - {\"\"}"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn verifies_specs_and_companion_dfy_end_to_end_when_dafny_available() {
        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_err()
        {
            return;
        }

        let dir = write_temp_pkg(
            "e2e_dafny",
            &[(
                "src/pkg/policy.py",
                r#"
from collections.abc import Collection
from dataclasses import dataclass
from enum import StrEnum

class Reason(StrEnum):
    EMPTY = "empty"
    DENIED = "denied"

@dataclass(frozen=True)
class OkDecision:
    pass

@dataclass(frozen=True)
class DenyDecision:
    reason: Reason

def norm(s: str | None) -> str:
    return (s or "").strip().casefold()

#@ spec function AllowedSet(xs: seq<string>): set<string>
#@ {
#@   (set m | m in xs :: norm(Some(m))) - {""}
#@ }

#@ verify
#@ ensures result.OkDecision? <==> norm(Some(sender)) in AllowedSet(grants)
#@ ensures result == DenyDecision(Reason.DENIED) <==> norm(Some(sender)) !in AllowedSet(grants)
def authorize(grants: Collection[str], sender: str) -> OkDecision | DenyDecision:
    allowed = {norm(m) for m in grants} - {""}
    if norm(sender) not in allowed:
        return DenyDecision(Reason.DENIED)
    return OkDecision()
"#,
            )],
        );

        let out_dir = dir.join("verify");
        let opts = VerifyOptions {
            paths: vec![dir.join("src/pkg/policy.py")],
            root: Some(dir.clone()),
            out: Some(out_dir.clone()),
            dafny: None,

            ..Default::default()
        };
        assert_eq!(run_check(&opts).unwrap(), 0);

        // Now add a persistent companion `.dfy` file with an extra lemma and verify it runs.
        let companion = out_dir.join("pkg/policy.dfy");
        std::fs::write(
            &companion,
            r#"include "policy.dfy.gen"

module PolicyProofs {
  import opened Pkg_Policy

  lemma EmptyGrantsAlwaysDeny(sender: string)
    ensures authorize([], sender) == DenyDecision(Reason.DENIED)
  {
  }
}
"#,
        )
        .unwrap();
        assert_eq!(run_check(&opts).unwrap(), 0);

        // Now write a deliberately false ensures and verify exit code is 1.
        let bad_file = dir.join("src/pkg/bad.py");
        std::fs::write(
            &bad_file,
            r#"
#@ verify
#@ ensures result > x
def bad_id(x: int) -> int:
    return x
"#,
        )
        .unwrap();
        let bad_opts = VerifyOptions {
            paths: vec![bad_file],
            root: Some(dir.clone()),
            out: Some(out_dir),
            dafny: None,

            ..Default::default()
        };
        assert_eq!(run_check(&bad_opts).unwrap(), 1);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_and_verifies_wave2_constructs() {
        let dir = write_temp_pkg(
            "wave2",
            &[
                (
                    "src/pkg/models.py",
                    r#"
import hashlib
import json
from dataclasses import asdict, dataclass, field
from enum import StrEnum
from typing import Literal
from uuid import UUID

class Field(StrEnum):
    NAME = "name"
    NAICS = "naics"

PROTECTED: frozenset[Field] = frozenset({Field.NAICS})

@dataclass(frozen=True, kw_only=True)
class FieldChange:
    field: Field
    current_value: str | None = None
    proposed_value: str

@dataclass(frozen=True, kw_only=True)
class CreateProp:
    operation: Literal["create"] = "create"
    label: str

    @property
    def approval_key(self) -> str:
        return _hash_prop(self)

@dataclass(frozen=True, kw_only=True)
class UpdateProp:
    operation: Literal["update"] = "update"
    changes: tuple[FieldChange, ...]

    @property
    def approval_key(self) -> str:
        return _hash_prop(self)

type Proposal = CreateProp | UpdateProp

def _hash_prop(p: Proposal) -> str:
    raw = json.dumps(asdict(p), sort_keys=True)
    return hashlib.sha256(raw.encode()).hexdigest()

@dataclass(frozen=True)
class Snap:
    name: str | None
    naics: str | None

    def value(self, f: Field) -> str | None:
        match f:
            case Field.NAME:
                return self.name
            case Field.NAICS:
                return self.naics

@dataclass(frozen=True)
class Patch:
    values: tuple[tuple[Field, str], ...]

@dataclass(frozen=True)
class Pending:
    key: str
    status: str = field(default="pending", init=False)

@dataclass(frozen=True)
class Resolved:
    key: str
    selected: str
    status: str = field(default="resolved", init=False)

type DecisionState = Pending | Resolved

@dataclass(frozen=True)
class Contact:
    id: UUID
    email: str | None
"#,
                ),
                (
                    "src/pkg/policy.py",
                    r#"
from uuid import UUID
from pkg.models import (
    PROTECTED,
    Contact,
    CreateProp,
    DecisionState,
    Field,
    FieldChange,
    Patch,
    Proposal,
    Resolved,
    Snap,
    UpdateProp,
)

def skipped_fstring_fn(p: Proposal) -> str:
    return f"unsupported {p}"

#@ verify
#@ ensures forall k :: 0 <= k < |result.0| ==> StrOrNone(snap.value(result.0[k].0)).None? && result.0[k].0 !in PROTECTED
#@ ensures forall k :: 0 <= k < |result.1| ==> result.1[k].current_value == StrOrNone(snap.value(result.1[k].field))
def plan_update(snap: Snap, req: Patch) -> tuple[tuple[tuple[Field, str], ...], tuple[FieldChange, ...]]:
    immediate: list[tuple[Field, str]] = []
    protected: list[FieldChange] = []
    #@ invariant forall k :: 0 <= k < |immediate| ==> StrOrNone(snap.value(immediate[k].0)).None? && immediate[k].0 !in PROTECTED
    #@ invariant forall k :: 0 <= k < |protected| ==> protected[k].current_value == StrOrNone(snap.value(protected[k].field))
    for f, proposed in req.values:
        existing = snap.value(f) or None
        if existing == proposed:
            continue
        if existing is None and f not in PROTECTED:
            immediate.append((f, proposed))
        else:
            protected.append(FieldChange(field=f, current_value=existing, proposed_value=proposed))
    return tuple(immediate), tuple(protected)

#@ verify
#@ ensures result <==> (decision.Some? && decision.value.Resolved? && decision.value.selected == proposal.approval_key())
def is_approved(proposal: Proposal, decision: DecisionState | None) -> bool:
    if decision is None:
        return False
    match decision:
        case Resolved() if decision.selected != proposal.approval_key:
            return False
        case Resolved():
            return True
        case _:
            return False

#@ verify
#@ ensures result <==> proposal.CreateProp?
def is_create(proposal: Proposal) -> bool:
    if isinstance(proposal, CreateProp):
        _ = proposal.label
        return True
    return False

#@ verify
#@ ensures contact_id.Some? ==> (result.Some? <==> exists i :: 0 <= i < |contacts| && contacts[i].id == contact_id.value)
def find_contact(contacts: tuple[Contact, ...], contact_id: UUID | None, email: str | None) -> Contact | None:
    if contact_id is not None:
        match = next((c for c in contacts if c.id == contact_id), None)
        return match
    if email in (None, ""):
        return None
    norm = email.casefold()
    hits = tuple(c for c in contacts if c.email and c.email.casefold() == norm)
    if len(hits) == 1:
        return hits[0]
    return None

#@ verify
#@ ensures |result| == 0 <==> (forall i :: 0 <= i < |prop.changes| ==> StrOrNone(snap.value(prop.changes[i].field)) == prop.changes[i].current_value)
def conflicts(snap: Snap, prop: UpdateProp) -> tuple[Field, ...]:
    return tuple(
        c.field
        for c in prop.changes
        if (snap.value(c.field) or None) != c.current_value
    )
"#,
                ),
            ],
        );

        let target = dir.join("src/pkg/policy.py");
        let ir = lower_file(
            &target,
            "pkg/policy",
            "src/pkg/policy.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        // Reserved keyword escaping & union properties & verify filtering
        assert!(!dfy.contains("skipped_fstring_fn"));
        assert!(dfy.contains("label_: string"));
        assert!(dfy.contains("var match_ :="));
        assert!(dfy.contains("function {:axiom} approval_key(): string"));
        assert!(dfy.contains("function StrOrNone("));
        assert!(dfy.contains("predicate IsEmptyOrNone("));
        assert!(dfy.contains("function Casefold("));
        assert!(dfy.contains("method plan_update("));
        assert!(dfy.contains("function is_approved("));
        assert!(dfy.contains("function find_contact("));
        assert!(dfy.contains("function conflicts("));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_and_verifies_wave3_constructs() {
        let dir = write_temp_pkg(
            "wave3",
            &[(
                "src/pkg/autoscaler.py",
                r#"
import math
from collections.abc import Sequence
from dataclasses import dataclass

WAIT_SECS = 15.0
UTIL_RATIO = 0.75
MAX_STEP = 2
MIN_RES = 12
MAX_RES = 25

@dataclass(frozen=True)
class QPressure:
    queue: str
    pending: int
    active: int
    wait: float

#@ spec lemma LemmaDivMulLe(available: int, reserve: int, add: int)
#@   requires available >= 0 && reserve > 0 && add <= available / reserve
#@   ensures add * reserve <= available
#@ {
#@   var q := available / reserve;
#@   assert q * reserve <= available;
#@   assert (q - add) * reserve >= 0;
#@ }

#@ verify
#@ ensures MIN_RES <= result <= MAX_RES
def reserve_per_worker(max_conn: int) -> int:
    return min(MAX_RES, max(MIN_RES, max_conn // 8))

#@ verify
#@ requires desired >= current && max_conn > 0
#@ ensures current <= result <= desired
#@ ensures result > current ==> (result - current) * reserve_per_worker(max_conn) + active_conn <= PyIntFromReal((max_conn as real) * 0.8)
def cap_db(desired: int, current: int, active_conn: int, max_conn: int) -> int:
    max_safe = int(max_conn * 0.80)
    available = max(0, max_safe - active_conn)
    reserve = reserve_per_worker(max_conn)
    max_addable = available // reserve
    capped = min(desired, current + max_addable)
    #@ assert (capped - current) * reserve <= available by {
    #@   LemmaDivMulLe(available, reserve, capped - current);
    #@ }
    return capped

#@ verify
#@ requires current >= 1 && cap >= 1
#@ ensures 0 <= result.0 <= MAX_STEP
#@ ensures result.0 == 0 <==> result.1 == "steady"
def scale_demand(queues: Sequence[QPressure], current: int, cap: int = 16) -> tuple[int, str]:
    demand = 0
    reason = "steady"
    work_pending = 0
    work_active = 0
    max_wait = 0.0
    #@ invariant 0 <= demand <= MAX_STEP
    #@ invariant demand == 0 <==> reason == "steady"
    #@ invariant max_wait >= 0.0
    for q in queues:
        work_pending += q.pending
        work_active += q.active
        max_wait = max(max_wait, q.wait)
    if max_wait >= WAIT_SECS:
        demand = MAX_STEP if work_pending >= cap or max_wait >= 60.0 else 1
        reason = "wait"
    if work_active >= math.ceil(current * cap * UTIL_RATIO) and demand < 1:
        demand = 1
        reason = "util"
    return demand, reason

#@ verify
#@ ensures sum_pending(queues) > 0 ==> result
def has_work(queues: Sequence[QPressure], default_q: str = "default") -> bool:
    if sum(q.pending for q in queues) > 0:
        return True
    return any(q.active > 0 for q in queues if q.queue not in {default_q, "mailboxes"})

#@ verify
#@ requires current >= 1
#@ ensures result >= 0
def decide(queues: Sequence[QPressure], current: int, cap: int = 16) -> int:
    d, _ = scale_demand(queues, current, cap=max(1, cap))
    if d > 0:
        return current + d
    return current if has_work(queues) else max(1, current - 1)
"#,
            )],
        );

        let target = dir.join("src/pkg/autoscaler.py");
        let ir = lower_file(
            &target,
            "pkg/autoscaler",
            "src/pkg/autoscaler.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        assert!(dfy.contains("function PyFloorDiv("));
        assert!(dfy.contains("function PyIntFromReal("));
        assert!(dfy.contains("function MathCeil("));
        assert!(dfy.contains("function MinInt("));
        assert!(dfy.contains("function MaxInt("));
        assert!(dfy.contains("function MaxReal("));
        assert!(dfy.contains("function sum_pending("));
        assert!(dfy.contains("cap: int := 16"));
        assert!(dfy.contains("method scale_demand("));
        assert!(dfy.contains("method decide("));
        assert!(dfy.contains("function has_work("));
        assert!(dfy.contains("exists i :: 0 <= i < |queues|"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn emits_spec_referenced_constants_even_when_unreferenced_in_body() {
        let dir = write_temp_pkg(
            "spec_const_soundness",
            &[
                (
                    "src/pkg/defs.py",
                    r#"
from enum import StrEnum

class Status(StrEnum):
    OPEN = "open"
    DONE = "done"

TERMINAL = frozenset({Status.DONE})
_MIN_THRESHOLD = 10
"#,
                ),
                (
                    "src/pkg/mutated.py",
                    r#"
from pkg.defs import Status, TERMINAL, _MIN_THRESHOLD

#@ verify
#@ ensures s in TERMINAL ==> !result
#@ ensures n < py_MIN_THRESHOLD ==> !result
def is_active(s: Status, n: int) -> bool:
    # Body mutated so neither TERMINAL nor _MIN_THRESHOLD appears in Python code.
    return True
"#,
                ),
            ],
        );

        let target = dir.join("src/pkg/mutated.py");
        let ir = lower_file(
            &target,
            "pkg/mutated",
            "src/pkg/mutated.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let emitted = emit_dafny::emit_module_with_map(&ir);
        let dfy = &emitted.code;

        assert!(dfy.contains("const TERMINAL: set<Status>"));
        assert!(dfy.contains("const py_MIN_THRESHOLD: int := 10"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let unit = runner::write_generated_dfy(
                &out_dir,
                "pkg/mutated",
                &target,
                dfy,
                emitted.source_map,
            )
            .unwrap();
            let run = runner::verify_unit(&dafny_bin, unit, None).unwrap();
            assert!(!run.passed, "mutated body must fail verification");
            // Must be a real postcondition failure, NOT an unresolved-identifier resolution error.
            assert!(
                !run.output.contains("unresolved identifier"),
                "expected postcondition failure, got resolution error: {}",
                run.output
            );
            assert!(
                run.output.contains("postcondition could not be proved"),
                "expected postcondition failure, got: {}",
                run.output
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_and_verifies_wave4_constructs() {
        let dir = write_temp_pkg(
            "wave4",
            &[(
                "src/pkg/wave4.py",
                r#"
from dataclasses import dataclass
from datetime import UTC, date, datetime, time, timedelta
from decimal import Decimal
from enum import StrEnum
from types import MappingProxyType
from typing import Literal

class Owner(StrEnum):
    INSURED = "insured"
    CARRIER = "carrier"
    WHOLESALER = "wholesaler"

class State(StrEnum):
    OPEN = "open"
    WAIVED = "waived"
    CLOSED = "closed"

class Mode(StrEnum):
    NEW = "new"
    REPLY = "reply"

class BindErr(Exception):
    pass

_TRANSITIONS = MappingProxyType({
    State.OPEN: frozenset({State.OPEN, State.WAIVED, State.CLOSED}),
    State.WAIVED: frozenset({State.WAIVED}),
    State.CLOSED: frozenset({State.CLOSED}),
})

@dataclass(frozen=True)
class Offer:
    kind: Literal["bindable", "indication"]
    premium: Decimal | None
    valid_until: date | None
    state: State | None

@dataclass(frozen=True)
class Blocked:
    reason: str

@dataclass(frozen=True)
class Allowed:
    pass

@dataclass(frozen=True)
class ReplyInfo:
    subject: str

#@ verify
#@ ensures owner == Owner.INSURED ==> result == "insured"
#@ ensures owner != Owner.INSURED ==> result == "market"
def owner_bucket(owner: Owner) -> str:
    match owner:
        case Owner.INSURED:
            return "insured"
        case Owner.CARRIER | Owner.WHOLESALER:
            return "market"

#@ verify
#@ ensures offer.state == Some(State.CLOSED) ==> result.Err?
#@ ensures offer.valid_until.Some? && offer.valid_until.value < today ==> result.Err?
def require_bindable(offer: Offer, today: date) -> None:
    st = offer.state
    if st is State.CLOSED:
        raise BindErr(f"closed state: {st.value}")
    if offer.valid_until is not None and offer.valid_until < today:
        raise BindErr(f"expired {offer.valid_until.isoformat()}")
    if offer.kind != "bindable" or offer.premium is None:
        raise BindErr("unpriced")

#@ verify
#@ ensures target !in py_TRANSITIONS(current) ==> result.Err?
#@ ensures target == State.WAIVED && (reason.None? || |reason.value| == 0 || Strip(reason.value) == "") ==> result.Err?
def validate_transition(current: State, target: State, reason: str | None = None) -> None:
    allowed = _TRANSITIONS[current]
    if target not in allowed:
        raise ValueError(f"bad {current.value} -> {target.value}")
    if target == State.WAIVED and not (reason and reason.strip()):
        raise ValueError("reason required")

#@ verify
#@ ensures due.None? ==> result == now + 2 * 86400
def next_action(due: date | None, now: datetime) -> datetime:
    if due is None:
        return now + timedelta(days=2)
    if (due - now.date()).days <= 5:
        return now
    reminder = datetime.combine(due - timedelta(days=5), time(14, 0), tzinfo=UTC)
    return min(now + timedelta(days=2), reminder)

#@ verify
#@ ensures result.Some? <==> (raw.Some? && (raw.value == "new" || raw.value == "reply"))
def parse_mode(raw: str | None) -> Mode | None:
    if raw is None:
        return None
    try:
        return Mode(raw)
    except ValueError:
        return None

#@ verify
#@ ensures subject == source_subject ==> result == Mode.REPLY
def detect_mode(subject: str, source_subject: str) -> Mode:
    def normalize(value: str) -> str:
        value = " ".join(value.split())
        while value[:3].casefold() == "re:":
            value = value[3:].strip()
        return value
    return Mode.REPLY if normalize(subject) == normalize(source_subject) else Mode.NEW

#@ verify
def check_multi_union_a(flag: bool) -> Blocked | Allowed:
    return Blocked(reason="no") if flag else Allowed()

#@ verify
def check_multi_union_b(flag: bool) -> ReplyInfo | Blocked:
    return Blocked(reason="no") if flag else ReplyInfo(subject="ok")
"#,
            )],
        );

        let target = dir.join("src/pkg/wave4.py");
        let ir = lower_file(
            &target,
            "pkg/wave4",
            "src/pkg/wave4.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        assert!(dfy.contains("datatype Result<T, E>"));
        assert!(dfy.contains("datatype Unit = Unit"));
        assert!(dfy.contains("function py_TRANSITIONS(key: State): set<State>"));
        assert!(dfy.contains("function ParseMode(s: string): Option<Mode>"));
        assert!(dfy.contains("function {:axiom} Strip("));
        assert!(dfy.contains("function SliceSuffix("));
        assert!(dfy.contains("datatype Blocked = Blocked("));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_and_verifies_wave5_constructs() {
        let dir = write_temp_pkg(
            "wave5",
            &[(
                "src/pkg/wave5.py",
                r#"
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from datetime import date, datetime, timedelta
from enum import StrEnum
from typing import Protocol
from uuid import UUID

class Stage(StrEnum):
    OPEN = "open"
    QUOTED = "quoted"
    BOUND = "bound"

class PolicyLike(Protocol):
    @property
    def id(self) -> UUID: ...
    @property
    def expiration_date(self) -> date | None: ...

@dataclass(frozen=True)
class Batch[T: PolicyLike]:
    items: tuple[T, ...]
    first_date: date
    last_date: date

@dataclass(frozen=True)
class DraftA:
    id: UUID
    mailbox: str | None
    saved_id: str | None

@dataclass(frozen=True)
class DraftB:
    id: UUID
    mailbox: str
    saved_id: str | None

@dataclass(frozen=True)
class ActCreate:
    next_at: datetime

@dataclass(frozen=True)
class ActRefresh:
    next_at: datetime | None

type Action = ActCreate | ActRefresh

@dataclass(frozen=True)
class Market:
    id: UUID
    sent: bool
    quoted: bool
    bound: bool
    ts: datetime | None
    tags: tuple[str, ...]

@dataclass(frozen=True)
class Progress:
    sent: frozenset[UUID]
    answered: frozenset[UUID]
    quoted: bool
    bound: bool
    answered_at: Mapping[UUID, datetime]

    #@ verify
    #@ ensures result.answered == result.answered_at.Keys
    @classmethod
    def of(cls, markets: Sequence[Market]) -> "Progress":
        live = [m for m in markets if m.sent]
        all_tags = [t for m in live for t in m.tags]
        answered_at: dict[UUID, datetime] = {}
        #@ invariant 0 <= i <= |live|
        for m in live:
            if m.ts is not None:
                answered_at[m.id] = m.ts
        _ = len(all_tags)
        return cls(
            sent=frozenset(m.id for m in live),
            answered=frozenset(answered_at.keys()),
            quoted=any(m.quoted for m in live),
            bound=any(m.bound for m in live),
            answered_at=answered_at,
        )

    #@ verify
    #@ ensures this.bound ==> result == Some(Stage.BOUND)
    #@ ensures !this.bound && this.quoted ==> result == Some(Stage.QUOTED)
    @property
    def stage(self) -> Stage | None:
        if self.bound:
            return Stage.BOUND
        if self.quoted:
            return Stage.QUOTED
        if self.sent:
            return Stage.OPEN
        return None

def _id_dt(dt: datetime) -> datetime:
    return dt

#@ verify
#@ ensures days <= 0 ==> result == start
def add_bdays(start: date, days: int) -> date:
    if days <= 0:
        return start
    current = start
    remaining = days
    while remaining > 0:
        #@ invariant remaining >= 0
        #@ decreases remaining * 3 + (if Weekday(current) == 4 then 2 else if Weekday(current) == 5 then 1 else 0)
        current += timedelta(days=1)
        if current.weekday() < 5:
            remaining -= 1
    return current

#@ verify
#@ ensures forall k :: 0 <= k < |result| ==> |result[k].items| >= 1 && result[k].first_date <= result[k].last_date
def make_batches[T: PolicyLike](policies: Sequence[T], cutoff: date) -> tuple[Batch[T], ...]:
    remaining = sorted(
        (p for p in policies if p.expiration_date is not None and p.expiration_date > cutoff),
        key=lambda p: (p.expiration_date or date.max, p.id),
    )
    batches: list[Batch[T]] = []
    #@ invariant forall a, b :: 0 <= a < b < |remaining| ==> (match remaining[a].expiration_date case None => DATE_MAX case Some(v) => v) <= (match remaining[b].expiration_date case None => DATE_MAX case Some(v) => v)
    #@ invariant forall k :: 0 <= k < |batches| ==> |batches[k].items| >= 1 && batches[k].first_date <= batches[k].last_date
    while remaining:
        first_exp = remaining[0].expiration_date
        if first_exp is None:
            break
        end_exp = first_exp + timedelta(days=30)
        batch = [p for p in remaining if p.expiration_date is not None and p.expiration_date <= end_exp]
        remaining = remaining[len(batch):]
        last_exp = batch[-1].expiration_date
        if last_exp is None:
            continue
        batches.append(Batch(items=tuple(batch), first_date=first_exp, last_date=last_exp))
    return tuple(batches)

#@ verify
#@ ensures forall k :: k in result <==> (k in after && (k !in before || after[k] > before[k]))
def newly_answered(before: Mapping[UUID, datetime], after: Mapping[UUID, datetime]) -> dict[UUID, datetime]:
    out: dict[UUID, datetime] = {}
    for k, after_ts in after.items():
        before_ts = before.get(k)
        if before_ts is None or _id_dt(after_ts) > _id_dt(before_ts):
            out[k] = after_ts
    return out

#@ verify
#@ requires |ts| > 0
#@ ensures result in ts
def latest_ts(ts: Sequence[datetime]) -> datetime:
    return max(ts, key=_id_dt)

#@ verify
#@ ensures result.Some? ==> draft.mailbox().Some?
def check_draft_and_bytes(draft: DraftA | DraftB, raw: bytes, now: datetime) -> Action | None:
    _ = raw
    if draft.mailbox is None:
        return None
    if bool(draft.saved_id):
        return ActCreate(next_at=now)
    return ActRefresh(next_at=None)
"#,
            )],
        );

        let target = dir.join("src/pkg/wave5.py");
        let ir = lower_file(
            &target,
            "pkg/wave5",
            "src/pkg/wave5.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        assert!(dfy.contains("type Bytes(==, !new)"));
        assert!(dfy.contains("function Weekday("));
        assert!(dfy.contains("static method of("));
        assert!(dfy.contains("function stage(): (result: Option<Stage>)"));
        assert!(dfy.contains("function max_by_py_id_dt("));
        assert!(dfy.contains("function flatten_Progress_of_"));
        assert!(dfy.contains("function {:axiom} sorted_make_batches_"));
        assert!(dfy.contains("ActCreate(act_create: ActCreate)"));
        assert!(dfy.contains("ActRefresh(act_refresh: ActRefresh)"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn rewrites_dafny_diagnostics_with_source_map() {
        let map = vec![
            None,
            Some(ir::SourceLoc {
                path: "src/pkg/policy.py".into(),
                line: 14,
            }),
            Some(ir::SourceLoc {
                path: "src/pkg/policy.py".into(),
                line: 18,
            }),
        ];
        let raw = "\
<stdin>(3,4): Error: a postcondition could not be proved
  <stdin>(2,10): Related location: this postcondition
<stdin>(1,1): Warning: prelude warning
verify/pkg/policy.dfy.gen(3,2): Error: another error
verify/pkg/policy.dfy(7,5): Error: companion error
";
        let gen_path = Path::new("verify/pkg/policy.dfy.gen");
        let rewritten = runner::rewrite_dafny_diagnostics(raw, gen_path, &map);
        assert!(rewritten.contains(
            "src/pkg/policy.py:18 [verify/pkg/policy.dfy.gen:3,4]: Error: a postcondition could not be proved"
        ));
        assert!(rewritten.contains(
            "  src/pkg/policy.py:14 [verify/pkg/policy.dfy.gen:2,10]: Related location: this postcondition"
        ));
        assert!(rewritten.contains("[verify/pkg/policy.dfy.gen:1,1]: Warning: prelude warning"));
        assert!(rewritten.contains(
            "src/pkg/policy.py:18 [verify/pkg/policy.dfy.gen:3,2]: Error: another error"
        ));
        // Companion `.dfy` diagnostics stay untouched.
        assert!(rewritten.contains("verify/pkg/policy.dfy(7,5): Error: companion error"));
    }

    #[test]
    fn rewrites_self_to_this_and_normalizes_spec_ghost_and_comments() {
        assert_eq!(
            spec::rewrite_self_to_this(
                r#"self.x > 0 && myself == self_id && obj.self == "self.x" // self comment"#
            ),
            r#"this.x > 0 && myself == self_id && obj.self == "self.x" // self comment"#
        );
        assert_eq!(
            spec::rewrite_self_to_this("self == other && (self).foo()"),
            "this == other && (this).foo()"
        );
        assert_eq!(
            spec::normalize_spec_decl_ghost("predicate WellFormed(x: int)\n{\n  x > 0\n}"),
            "ghost predicate WellFormed(x: int)\n{\n  x > 0\n}"
        );
        assert_eq!(
            spec::normalize_spec_decl_ghost("function Foo(x: int): int\n{\n  x\n}"),
            "ghost function Foo(x: int): int\n{\n  x\n}"
        );
        assert_eq!(
            spec::normalize_spec_decl_ghost("ghost predicate Already(x: int) { x > 0 }"),
            "ghost predicate Already(x: int) { x > 0 }"
        );
    }

    #[test]
    fn inspects_callables_independently_with_rich_imported_errors() {
        let dir = write_temp_pkg(
            "inspect_rich_err",
            &[
                (
                    "src/pkg/helper.py",
                    r#"
def bad_helper(x: int) -> int:
    return (yield x)
"#,
                ),
                (
                    "src/pkg/target.py",
                    r#"
from dataclasses import dataclass
from enum import StrEnum
from pkg.helper import bad_helper

class Mode(StrEnum):
    LIVE = "live"
    OFF = "off"

    def is_live(self) -> bool:
        return self is Mode.LIVE

@dataclass(frozen=True)
class OkRes:
    val: int

@dataclass(frozen=True)
class ErrRes:
    msg: str

def good_fn(m: Mode) -> OkRes | ErrRes:
    if m.is_live():
        return OkRes(1)
    return ErrRes("off")

def blocked_fn(x: int) -> int:
    return bad_helper(x)
"#,
                ),
            ],
        );
        let target = dir.join("src/pkg/target.py");
        let report = lower::inspect_file(
            &target,
            "pkg/target",
            "src/pkg/target.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();

        assert_eq!(report.callables.len(), 3);
        let mode_live = &report.callables[0];
        assert_eq!(mode_live.py_name, "Mode.is_live");
        assert!(matches!(
            mode_live.outcome,
            lower::InspectOutcome::Ready { .. }
        ));

        let good = &report.callables[1];
        assert_eq!(good.py_name, "good_fn");
        match &good.outcome {
            lower::InspectOutcome::Ready {
                dafny_name, unions, ..
            } => {
                assert_eq!(dafny_name, "good_fn");
                assert_eq!(unions.len(), 1);
                assert_eq!(unions[0].union_name, "OkRes_or_ErrRes");
                assert_eq!(unions[0].constructors.len(), 2);
            }
            other => panic!("expected READY, got {other:?}"),
        }

        let blocked = &report.callables[2];
        assert_eq!(blocked.py_name, "blocked_fn");
        match &blocked.outcome {
            lower::InspectOutcome::Blocked { reason } => {
                assert!(
                    reason.contains("src/pkg/helper.py:3:"),
                    "expected actual imported module path and line, got: {reason}"
                );
                assert!(
                    reason.contains("bad_helper"),
                    "expected enclosing function name, got: {reason}"
                );
                assert!(
                    reason.contains("yield"),
                    "expected offending construct snippet, got: {reason}"
                );
            }
            other => panic!("expected BLOCKED, got {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_and_verifies_batch_a_features_and_ergonomics() {
        let dir = write_temp_pkg(
            "batch_a",
            &[(
                "src/pkg/batch_a.py",
                r#"
import collections.abc
import datetime
import decimal
import uuid
from dataclasses import dataclass, replace
from datetime import timedelta
from decimal import Decimal, ROUND_CEILING
from enum import StrEnum
from typing import Self, assert_never

MAX_IDLE = timedelta(minutes=5)
MIN_WAIT = timedelta(seconds=5)

class Mode(StrEnum):
    LIVE = "live"
    BACKFILL = "backfill"
    NO_TOUCH = "no_touch"

    def should_label(self) -> bool:
        match self:
            case Mode.LIVE | Mode.BACKFILL:
                return True
            case Mode.NO_TOUCH:
                return False
            case _:
                assert_never(self)

@dataclass(frozen=True)
class Bag:
    owner_id: uuid.UUID
    items: tuple[str, ...]
    editable: tuple[str, ...] | None = None
    tokens: decimal.Decimal = Decimal(0)

    #@ verify
    #@ ensures result == self.tokens
    @property
    def current_tokens(self) -> decimal.Decimal:
        return self.tokens

    @property
    def spec_only_prop(self) -> decimal.Decimal:
        return self.tokens + Decimal(1)

    #@ verify
    #@ ensures result.editable == Some([])
    #@ ensures result.items == []
    @classmethod
    def empty(cls, owner_id: uuid.UUID) -> Self:
        return cls(owner_id=owner_id, items=(), editable=())

    #@ verify
    #@ ensures result == Bag.empty(owner_id)
    @classmethod
    def for_owner(cls, owner_id: uuid.UUID) -> Self:
        return cls.empty(owner_id)

    #@ verify
    #@ ensures result.tokens == new_tokens
    #@ ensures result.owner_id == self.owner_id
    def with_tokens(self, new_tokens: decimal.Decimal) -> Self:
        return replace(self, tokens=new_tokens)

#@ spec // Consecutive comment line 1.
#@ spec // Consecutive comment line 2.
#@ spec predicate AllNonEmpty(xs: seq<string>)
#@ {
#@   forall s :: s in xs ==> s != ""
#@ }

#@ verify
#@ ensures m.None? ==> !result
#@ ensures m == Some(Mode.LIVE) ==> result
#@ ensures m == Some(Mode.NO_TOUCH) ==> !result
def check_mode(m: Mode | None) -> bool:
    match m:
        case None:
            return False
        case Mode.LIVE | Mode.BACKFILL:
            return m.should_label()
        case Mode.NO_TOUCH:
            return False
        case _:
            assert_never(m)

#@ verify
#@ ensures result == (Lower(a) == Lower(b))
def same_lower(a: str, b: str) -> bool:
    return a.lower() == b.lower()

#@ verify
#@ ensures tag.Some? && tag.value != "" ==> result == {tag.value}
#@ ensures tag.None? || tag == Some("") ==> result == {}
def tag_set(tag: str | None) -> frozenset[str]:
    return frozenset({tag} if tag else ())

#@ verify
#@ requires delta >= 0
#@ ensures result == now + delta
def advance_us(now: datetime.datetime, delta: datetime.timedelta) -> datetime.datetime:
    # Touch milliseconds to trigger automatic microsecond scaling.
    step = timedelta(milliseconds=0) + delta
    return now + step

#@ verify
#@ requires x > 0.0
#@ ensures result >= x
def ceil_decimal(x: Decimal) -> Decimal:
    return (x + Decimal("0.0")).to_integral_value(rounding=ROUND_CEILING)

#@ verify
#@ requires exp >= 0
#@ ensures exp == 0 ==> result == 1
#@ ensures exp == 3 ==> result == 8
def pow2(exp: int) -> int:
    return 2 ** exp

#@ verify
#@ requires |xs| == |ys|
#@ ensures |result| == |xs|
def zip_sums(xs: collections.abc.Sequence[int], ys: collections.abc.Sequence[int]) -> list[int]:
    out: list[int] = []
    #@ invariant |out| == i
    for a, b in zip(xs, ys, strict=True):
        out.append(a + b)
    return out

#@ verify
#@ ensures |result| <= |xs|
def sorted_nonempty(xs: collections.abc.Sequence[str]) -> list[str]:
    return sorted(s for s in xs if s != "")

#@ verify
#@ ensures result == b.current_tokens()
#@ ensures result + 1.0 == b.spec_only_prop()
def read_bag_tokens(b: Bag) -> Decimal:
    return b.tokens
"#,
            )],
        );

        let target = dir.join("src/pkg/batch_a.py");
        let report = lower::lower_file_with_report(
            &target,
            "pkg/batch_a",
            "src/pkg/batch_a.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();
        let emitted = emit_dafny::emit_module_with_map(&report.ir);
        let dfy = &emitted.code;

        // Auto-microsecond scaling because `timedelta(milliseconds=0)` is used.
        assert!(report.ir.prelude.time_unit_us);
        assert!(dfy.contains("type TimeDelta = int"));
        assert!(dfy.contains("function Lower(s: string): string"));
        assert!(dfy.contains("function PowInt(base: int, exp: int): (result: int)"));
        // Consecutive comments grouped without blank line between them, and `ghost` auto-inserted.
        assert!(dfy.contains(
            "  // Consecutive comment line 1.\n  // Consecutive comment line 2.\n  ghost predicate AllNonEmpty"
        ));
        // Native Option<Enum> match
        assert!(dfy.contains("case None => false"));
        assert!(dfy.contains("case Some(LIVE) =>"));
        // `self.` rewritten to `this.` in specs
        assert!(dfy.contains("ensures result == this.tokens"));
        assert!(dfy.contains("ensures result.owner_id == this.owner_id"));
        // `dataclasses.replace` -> native datatype functional update
        assert!(dfy.contains("this.(tokens := new_tokens)"));
        // Spec-referenced `@property` `spec_only_prop` retained even though unmarked and unreferenced in Python bodies.
        assert!(dfy.contains("function current_tokens(): (result: real)"));
        assert!(dfy.contains("function spec_only_prop(): real"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keeps_seconds_unit_when_no_subsecond_timedelta_used() {
        let dir = write_temp_pkg(
            "td_seconds",
            &[(
                "src/pkg/td_sec.py",
                r#"
from datetime import datetime, timedelta

WAIT = timedelta(minutes=5)

#@ verify
#@ ensures result == now + 300
def later(now: datetime) -> datetime:
    return now + WAIT

#@ verify
#@ ensures result == 300.0
def wait_secs() -> float:
    return WAIT.total_seconds()
"#,
            )],
        );
        let target = dir.join("src/pkg/td_sec.py");
        let ir = lower_file(
            &target,
            "pkg/td_sec",
            "src/pkg/td_sec.py",
            vec![dir.join("src")],
        )
        .unwrap();
        assert!(!ir.prelude.time_unit_us);
        let dfy = emit_module(&ir);
        assert!(dfy.contains("const WAIT: TimeDelta := 300"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn p0_never_auto_stubs_verify_or_spec_carrying_callables() {
        let dir = write_temp_pkg(
            "p0_soundness",
            &[
                (
                    "src/pkg/bad_prop.py",
                    r#"
from dataclasses import dataclass
import json

@dataclass(frozen=True)
class Pool:
    items: tuple[int, ...]

    #@ verify
    #@ ensures false
    @property
    def bad_verified_prop(self) -> str:
        return json.dumps(self.items)

    #@ assume_pure
    @property
    def trusted_prop(self) -> str:
        return json.dumps(self.items)
"#,
                ),
                (
                    "src/pkg/bad_fn.py",
                    r#"
import re

#@ ensures false
def bad_ensures_fn(s: str) -> bool:
    return re.search("foo", s) is not None

#@ verify
def caller(s: str) -> bool:
    return bad_ensures_fn(s)
"#,
                ),
            ],
        );

        let bad_prop = dir.join("src/pkg/bad_prop.py");
        // Lowering MUST fail — never silently downgrade `#@ verify` property with `#@ ensures false` to `{:axiom}`!
        let err = lower_file(
            &bad_prop,
            "pkg/bad_prop",
            "src/pkg/bad_prop.py",
            vec![dir.join("src")],
        )
        .unwrap_err();
        assert!(
            err.message.contains("json")
                || err.message.contains("unresolved")
                || err.message.contains("unsupported"),
            "unexpected error: {}",
            err.message
        );

        // `verify inspect` MUST mark `bad_verified_prop` BLOCKED and `trusted_prop` ASSUME_PURE.
        let report = lower::inspect_file(
            &bad_prop,
            "pkg/bad_prop",
            "src/pkg/bad_prop.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();
        let bad = report
            .callables
            .iter()
            .find(|c| c.py_name == "Pool.bad_verified_prop")
            .unwrap();
        assert!(matches!(bad.outcome, lower::InspectOutcome::Blocked { .. }));
        assert!(bad.is_property);
        let trusted = report
            .callables
            .iter()
            .find(|c| c.py_name == "Pool.trusted_prop")
            .unwrap();
        assert!(matches!(
            trusted.outcome,
            lower::InspectOutcome::AssumePure { .. }
        ));

        // Top-level helper with `#@ ensures false` (and no `#@ assume_pure`) MUST NOT auto-stub either.
        let bad_fn = dir.join("src/pkg/bad_fn.py");
        assert!(
            lower_file(
                &bad_fn,
                "pkg/bad_fn",
                "src/pkg/bad_fn.py",
                vec![dir.join("src")]
            )
            .is_err()
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn p0_nested_match_braces_and_quantifier_shadowing_verify_cleanly() {
        let dir = write_temp_pkg(
            "p0_codegen",
            &[(
                "src/pkg/codegen.py",
                r#"
from enum import StrEnum

class Outer(StrEnum):
    A = "a"
    B = "b"
    C = "c"

class Inner(StrEnum):
    X = "x"
    Y = "y"

#@ verify
#@ ensures o == Outer.A ==> result == 1
#@ ensures (o == Outer.B || o == Outer.C) && inner == Inner.X ==> result == 2
#@ ensures (o == Outer.B || o == Outer.C) && inner == Inner.Y ==> result == 3
def nested_match_fn(o: Outer, inner: Inner) -> int:
    match o:
        case Outer.A:
            return 1
        case Outer.B | Outer.C:
            match inner:
                case Inner.X:
                    return 2
                case Inner.Y:
                    return 3

#@ verify
#@ ensures |result| <= |xs|
#@ ensures forall k :: 0 <= k < |result| ==> result[k] in ys
def filter_with_nested_any(xs: list[int], ys: list[int]) -> list[int]:
    return [x for x in xs if any(x == y for y in ys)]
"#,
            )],
        );

        let target = dir.join("src/pkg/codegen.py");
        let ir = lower_file(
            &target,
            "pkg/codegen",
            "src/pkg/codegen.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);
        assert!(dfy.contains("match o {"));
        assert!(dfy.contains("match inner {"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn discovers_workspace_package_src_roots_and_sanitizes_module_names() {
        let dir = write_temp_pkg(
            "ws_discovery",
            &[
                (
                    "leesh.toml",
                    r#"
[workspace]
kind = "server"

[[packages]]
path = "packages/agent-runtime"
kind = "library"
"#,
                ),
                (
                    "packages/agent-runtime/src/agent_runtime/spend.py",
                    r#"
from enum import StrEnum

class Tier(StrEnum):
    STD = "standard"
"#,
                ),
                (
                    "packages/agent-runtime/src/agent_runtime/pricing.py",
                    r#"
from agent_runtime.spend import Tier

#@ verify
#@ ensures result == "standard"
def tier_str(t: Tier) -> str:
    return t.value
"#,
                ),
            ],
        );

        let src_roots = discover_src_roots(&dir);
        let pkg_src = dir
            .join("packages/agent-runtime/src")
            .canonicalize()
            .unwrap();
        assert!(
            src_roots.contains(&pkg_src),
            "expected {pkg_src:?} in {src_roots:?}"
        );

        let target = dir
            .join("packages/agent-runtime/src/agent_runtime/pricing.py")
            .canonicalize()
            .unwrap();
        let canon_root = dir.canonicalize().unwrap();
        let (rel_mod, _) = compute_module_paths(&target, &canon_root, &src_roots);
        assert_eq!(rel_mod, "agent_runtime/pricing");
        assert_eq!(ir::dafny_module_name(&rel_mod), "AgentRuntime_Pricing");
        assert_eq!(
            ir::dafny_module_name("my-pkg/sub.mod name"),
            "MyPkg_Sub_ModName"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_and_verifies_batch_b_features_and_prelude_upgrades() {
        let dir = write_temp_pkg(
            "batch_b",
            &[(
                "src/pkg/batch_b.py",
                r#"
from collections.abc import Collection, Mapping
from dataclasses import dataclass
from datetime import date, datetime, time
from enum import StrEnum

class Mode(StrEnum):
    MANUAL = "manual"
    AUTO_RUN = "auto_run"

    @classmethod
    def parse_or_manual(cls, raw: str) -> "Mode":
        try:
            return cls(raw)
        except ValueError:
            return cls.MANUAL

@dataclass(frozen=True)
class Entry:
    key: str
    val: int = 0
    tag: str | None = None

ALLOWED_DOMAINS: frozenset[str] = frozenset({"example.com", "test.org"})

#@ spec lemma ConcreteLowerAndCasefold()
#@   ensures Lower("Default") == "default"
#@   ensures Casefold("AUTO_RUN") == "auto_run"
#@   ensures Lower(Lower("AbC")) == Lower("AbC")
#@ {}

#@ spec lemma DataclassDefaultFieldsWork()
#@   ensures Entry("k") == Entry("k", 0, None)
#@   ensures Entry("k", val := 5) == Entry("k", 5, None)
#@ {}

#@ verify
#@ ensures result == Lower(s)
#@ ensures s == "Default" ==> result == "default"
def norm_lower(s: str) -> str:
    return s.lower()

#@ verify
#@ ensures result == Casefold(s)
def norm_casefold(s: str) -> str:
    return s.casefold()

#@ verify
#@ ensures |result| == MinInt(|a|, |b|)
#@ ensures forall i :: 0 <= i < |result| ==> result[i] == a[i] + b[i]
def zip_add(a: list[int], b: list[int]) -> list[int]:
    return [x + y for x, y in zip(a, b, strict=True)]

#@ verify
#@ ensures "z" in result && result["z"] == 3
#@ ensures forall k :: k in d && k != "z" ==> k in result && result[k] == d[k]
def unpack_and_merge(d: Mapping[str, int], extra: Mapping[str, int]) -> dict[str, int]:
    merged = d | extra
    return {**d, "z": 3} if len(merged) >= 0 else dict(d)

#@ verify
#@ ensures forall k :: k in result <==> (k in d && d[k].Some?)
#@ ensures forall k :: k in result ==> result[k] == d[k].value
def filter_non_none(d: Mapping[str, int | None]) -> dict[str, int]:
    return {k: v for k, v in d.items() if v is not None}

#@ verify
#@ ensures forall i :: 0 <= i < |entries| && entries[i].val > 0 ==> entries[i].key in result
def index_positive(entries: list[Entry]) -> dict[str, int]:
    return {e.key: e.val for e in entries if e.val > 0}

#@ verify
#@ ensures result >= 0
def count_items_and_enum(d: Mapping[str, int], xs: list[int]) -> int:
    total = 0
    for k, v in d.items():
        #@ invariant total >= 0
        if v > 0 and len(k) >= 0:
            total = total + v
    for idx, x in enumerate(xs, start=1):
        #@ invariant total >= 0
        if x > 0:
            total = total + idx
    return total

#@ verify
#@ ensures |a| > 0 ==> result == a
#@ ensures |a| == 0 ==> result == b
def seq_fallback(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return a or b

def _require_positive(x: int) -> None:
    if x <= 0:
        raise ValueError("must be positive")

#@ verify
#@ ensures x <= 0 <==> result.Err?
#@ ensures x > 0 ==> result == Ok(x + 1)
def pure_with_guard(x: int) -> int:
    _require_positive(x)
    #@ assert x > 0 by {
    #@   assert x >= 1;
    #@ }
    return x + 1

#@ verify
#@ ensures x <= 0 <==> result.Err?
#@ ensures x > 0 ==> result.Ok?
def method_with_guard(x: int, xs: list[int]) -> int:
    _require_positive(x)
    total = x
    for v in xs:
        if v > 0:
            total = total + v
    return total

#@ verify
#@ ensures result == (m == Mode.MANUAL)
def enum_str_ops(m: Mode, opt_m: Mode | None) -> bool:
    same = Mode(m)
    _label = (opt_m or "unknown").replace("_", " ")
    _parsed = Mode.parse_or_manual("manual")
    return same == "manual" and len(_label) >= 0 and _parsed == Mode.MANUAL

def _has_any(target: str, items: Collection[str]) -> bool:
    return any(item in target for item in items)

#@ verify
#@ ensures result == ContainsStr(s, "needle")
def substr_and_frozenset(s: str) -> bool:
    _ = _has_any(s, ALLOWED_DOMAINS)
    return "needle" in s

#@ verify
#@ ensures result == {0, 1}
def tuple_iter_and_time(d: date) -> set[int]:
    t = time(9, 30, 0)
    _dt = datetime.combine(d, t)
    #@ assert 0 in [0, 1] && 1 in [0, 1]
    return {x for x in (0, 1) if _dt >= d * 86400}
"#,
            )],
        );

        let target = dir.join("src/pkg/batch_b.py");
        let ir = lower_file(
            &target,
            "pkg/batch_b",
            "src/pkg/batch_b.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        // Direct zip comprehension avoids intermediate `iter_seq`.
        assert!(!dfy.contains("iter_seq"));
        // Dataclass trailing default fields emitted.
        assert!(dfy.contains("val: int := 0"));
        assert!(dfy.contains("tag: Option<string> := None"));
        // Concrete Lower/Casefold emitted.
        assert!(dfy.contains("function AsciiLowerChar(c: char): char"));
        // Stronger PyIntFromReal / PowInt not needed here, checked separately.

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn p0_soundness_pytruthy_for_json_and_pyobject() {
        let dir = write_temp_pkg(
            "batch_c_pytruthy",
            &[(
                "src/pkg/truthy.py",
                r#"
from dataclasses import dataclass
from typing import Any

type JsonValue = list[JsonValue] | dict[str, JsonValue] | str | bool | int | float | None

@dataclass(frozen=True)
class Entry:
    identifier: JsonValue

    #@ verify
    #@ // Comment inside verify block
    #@ ensures self.identifier.None? ==> !result
    #@ ensures result ==> self.identifier.Some?
    @property
    def is_identified(self) -> bool:
        return bool(self.identifier)

#@ verify
#@ ensures result == PyTruthy(x)
def check_any(x: Any) -> bool:
    return bool(x)
"#,
            )],
        );

        let target = dir.join("src/pkg/truthy.py");
        let ir = lower_file(
            &target,
            "pkg/truthy",
            "src/pkg/truthy.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);
        assert!(dfy.contains("function {:axiom} PyTruthy<T>(x: T): bool"));
        assert!(
            dfy.contains("if this.identifier.None? then")
                && dfy.contains("PyTruthy(this.identifier.value)"),
            "unexpected Dafny:\n{dfy}"
        );
        assert!(dfy.contains("ensures this.identifier.None? ==> !result"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let opts = VerifyOptions {
                paths: vec![target],
                root: Some(dir.clone()),
                out: Some(out_dir.clone()),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&opts).unwrap(), 0);

            // Soundness negative test: `Some(x) ==> result` MUST NOT verify for Option<JsonValue>!
            let unsound_path = dir.join("src/pkg/unsound_truthy.py");
            std::fs::write(
                &unsound_path,
                r#"
type JsonValue = list[JsonValue] | dict[str, JsonValue] | str | bool | int | float | None

#@ verify
#@ ensures x.Some? ==> result
def bad_truthy(x: JsonValue) -> bool:
    return bool(x)
"#,
            )
            .unwrap();
            let bad_opts = VerifyOptions {
                paths: vec![unsound_path],
                root: Some(dir.clone()),
                out: Some(out_dir),
                dafny: None,

                ..Default::default()
            };
            assert_eq!(run_check(&bad_opts).unwrap(), 1);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn p0_inspect_reports_file_wide_wrapped_unions_and_renames() {
        let dir = write_temp_pkg(
            "batch_c_inspect_wrap",
            &[(
                "src/pkg/plans.py",
                r#"
from dataclasses import dataclass

@dataclass(frozen=True)
class SendDraftDirect:
    draft_id: str

@dataclass(frozen=True)
class ReturnOutcome:
    result: str

@dataclass(frozen=True)
class UpdateAndSend:
    draft_id: str

type PlanA = SendDraftDirect | ReturnOutcome
type PlanB = SendDraftDirect | UpdateAndSend

def make_a(x: bool, result: str) -> PlanA:
    if x:
        return SendDraftDirect(draft_id="d")
    return ReturnOutcome(result=result)

def make_b(x: bool) -> PlanB:
    if x:
        return SendDraftDirect(draft_id="d")
    return UpdateAndSend(draft_id="d")
"#,
            )],
        );

        let target = dir.join("src/pkg/plans.py");
        let report = lower::inspect_file(
            &target,
            "pkg/plans",
            "src/pkg/plans.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();
        assert_eq!(report.callables.len(), 2);
        for c in &report.callables {
            match &c.outcome {
                lower::InspectOutcome::Ready {
                    unions, renamed, ..
                } => {
                    assert_eq!(unions.len(), 1);
                    assert!(
                        unions[0].constructors.contains(
                            &"SendDraftDirect(send_draft_direct: SendDraftDirect)".to_string()
                        ),
                        "expected wrapped shared variant in {:?}, got {:?}",
                        c.py_name,
                        unions[0].constructors
                    );
                    if c.py_name == "make_a" {
                        assert!(
                            renamed.contains(&"result -> result_".to_string()),
                            "expected `result -> result_` rename note, got {renamed:?}"
                        );
                    }
                }
                other => panic!("expected Ready for {}, got {other:?}", c.py_name),
            }
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lowers_and_verifies_batch_c_polish_and_soundness_features() {
        let dir = write_temp_pkg(
            "batch_c_all",
            &[(
                "src/pkg/batch_c.py",
                r#"
from collections.abc import Mapping
from dataclasses import dataclass
from enum import StrEnum
from typing import ClassVar, Literal
from uuid import UUID, uuid5

class Status(StrEnum):
    OPEN = "open"
    CLOSED = "closed"

@dataclass(frozen=True)
class SourceConfig:
    kind: ClassVar[Literal["settings"]] = "settings"
    name: str
    status: Status

@dataclass(frozen=True)
class Row:
    values: tuple[int, ...]

    def has_positive(self) -> bool:
        for v in self.values:
            if v > 0:
                return True
        return False

@dataclass(frozen=True)
class ErrA:
    error: str

@dataclass(frozen=True)
class ErrB:
    error: str

@dataclass(frozen=True)
class OkRes:
    code: int

@dataclass(frozen=True)
class Fallthrough:
    pass

@dataclass(frozen=True)
class FinalFallback:
    msg: str

type PartialPlan = ErrA | ErrB | OkRes | Fallthrough
type FinalPlan = ErrA | ErrB | OkRes | FinalFallback

#@ // Top-level verify comment
#@ verify
#@ // Comment between verify and ensures
#@ ensures |result| == 2
def unpack_4tuple_loop(a: str | None, b: str | None) -> list[str]:
    out: list[str] = []
    for field_name, role, identity, flag in (
        ("ae", "account_exec", a, 1),
        ("broker", "broker_role", b, 2),
    ):
        #@ invariant |out| == i
        if identity is not None or flag > 0:
            out.append(field_name + ":" + role)
    return out

#@ verify
#@ ensures result <==> (forall k :: k in m ==> k in other && m[k] == other[k])
def all_map_items_no_trigger_warning(m: Mapping[str, int], other: Mapping[str, int]) -> bool:
    return all(k in other and v == other[k] for k, v in m.items())

#@ verify
#@ ensures result <==> (exists k :: k in m && m[k] > 0)
def any_map_items_no_trigger_warning(m: Mapping[str, int]) -> bool:
    return any(v > 0 for k, v in m.items())

#@ verify
#@ ensures result == (cfg.status == Status.OPEN)
def idempotent_enum_field_cast(cfg: SourceConfig) -> bool:
    s = Status(cfg.status)
    return s == Status.OPEN and cfg.kind == "settings"

#@ verify
def transitive_instance_method_caller(row: Row) -> bool:
    res = row.has_positive()
    return res

#@ verify
#@ ensures |result| <= |xs|
def setdefault_and_fromkeys(xs: list[tuple[str, int]]) -> list[str]:
    grouped: dict[str, list[int]] = {}
    uniq_sets: dict[str, set[int]] = {}
    keys: list[str] = []
    for k, v in xs:
        #@ invariant |keys| <= i
        grouped.setdefault(k, []).append(v)
        uniq_sets.setdefault(k, set()).add(v)
        first = grouped.setdefault(k, [])
        if len(first) > 0:
            keys.append(k)
    return list(dict.fromkeys(keys))

#@ verify
#@ ensures |result| == |a| + |b|
def star_unpack_and_subset(a: tuple[str, ...], b: tuple[str, ...]) -> tuple[str, ...]:
    merged = (*a, *b)
    _ = set(a).issubset(merged)
    return merged

#@ verify
#@ ensures result >= 0
def abs_and_str_ops(n: int, r: float, s: str, opt: str | None, ns: UUID) -> int:
    _u = s.upper()
    _rs = s.rstrip("/")
    _ls = s.lstrip("/")
    _head = s.split(";", maxsplit=1)[0]
    _or = s or opt
    _id = uuid5(ns, _head)
    _ar = abs(r)
    return abs(n)

#@ verify
#@ ensures (p.ErrA? || p.ErrB?) <==> result.Some?
def or_pattern_with_bound_var(p: PartialPlan) -> str | None:
    match p:
        case ErrA(error=e) | ErrB(error=e):
            return e
        case OkRes() | Fallthrough():
            return None

#@ verify
#@ ensures !p.Fallthrough? ==> !result.FinalFallback?
#@ ensures p.Fallthrough? ==> result.FinalFallback?
def widen_sub_union(p: PartialPlan) -> FinalPlan:
    if not isinstance(p, Fallthrough):
        return p
    return FinalFallback(msg="fallback")
"#,
            )],
        );

        let target = dir.join("src/pkg/batch_c.py");
        let ir = lower_file(
            &target,
            "pkg/batch_c",
            "src/pkg/batch_c.py",
            vec![dir.join("src")],
        )
        .unwrap();
        let dfy = emit_module(&ir);

        // 4-tuple unpack emits tmp + `.0`/`.1`/`.2`/`.3` (never invalid `var (a, b, c, d) :=`).
        assert!(!dfy.contains("var ("));
        // `all(... for k, v in m.items())` emits direct `forall k :: k in m ==> ...`.
        assert!(dfy.contains("forall k :: k in m ==>"));
        assert!(dfy.contains("exists k :: k in m &&"));
        // `idempotent_enum_field_cast` returns `bool`, NOT `Result<bool, ValueError>`.
        assert!(
            dfy.contains("function idempotent_enum_field_cast(cfg: SourceConfig): (result: bool)")
        );
        // `transitive_instance_method_caller` becomes a `method`.
        assert!(
            dfy.contains(
                "method transitive_instance_method_caller(row: Row) returns (result: bool)"
            )
        );
        // `ClassVar` omitted from `SourceConfig` constructor.
        assert!(!dfy.contains("kind: string"));
        // Concrete `Upper`, `SplitFirst`, `DedupeSeq`, `Uuid5`, `Rstrip`, `Lstrip`.
        assert!(dfy.contains("function Upper(s: string): string"));
        assert!(dfy.contains("function SplitFirst(s: string, sep: string)"));
        assert!(dfy.contains("function DedupeSeq<T(==, !new)>(xs: seq<T>)"));
        assert!(dfy.contains("function {:axiom} Uuid5(ns: UUID, name: string): UUID"));

        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_ok()
        {
            let out_dir = dir.join("verify");
            let emitted = emit_dafny::emit_module_with_map(&ir);
            let unit = runner::write_generated_dfy(
                &out_dir,
                "pkg/batch_c",
                &target,
                &emitted.code,
                emitted.source_map,
            )
            .unwrap();
            let outcome = runner::verify_unit(&dafny_bin, unit, None).unwrap();
            assert!(
                outcome.passed,
                "Dafny verification failed:\n{}\n--- Dafny ---\n{dfy}",
                outcome.output
            );
            assert!(
                !outcome.output.contains("Warning:"),
                "Expected 0 Dafny warnings, got:\n{}",
                outcome.output
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn auto_discovery_finds_workspace_and_package_src_roots_and_skips_ignored_dirs() {
        let dir = write_temp_pkg(
            "auto_discovery",
            &[
                (
                    "leesh.toml",
                    r#"
[workspace]
kind = "server"
layout = "flat"

[[packages]]
path = "packages/sub"
"#,
                ),
                (
                    "src/app/verified_a.py",
                    "#@ verify\ndef inc(x: int) -> int:\n    return x + 1\n",
                ),
                (
                    "src/app/plain.py",
                    "def helper(x: int) -> int:\n    return x\n",
                ),
                (
                    "packages/sub/src/subpkg/verified_b.py",
                    "#@ verify\ndef dec(x: int) -> int:\n    return x - 1\n",
                ),
                (
                    "tests/test_ignored.py",
                    "#@ verify\ndef should_skip_tests(x: int) -> int:\n    return x\n",
                ),
                (
                    "src/app/tests/test_nested.py",
                    "#@ verify\ndef should_skip_nested_tests(x: int) -> int:\n    return x\n",
                ),
                (
                    "src/app/migrations/m001.py",
                    "#@ verify\ndef should_skip_migrations(x: int) -> int:\n    return x\n",
                ),
                (
                    "src/app/.venv/lib.py",
                    "#@ verify\ndef should_skip_venv(x: int) -> int:\n    return x\n",
                ),
                (
                    "src/app/__pycache__/cached.py",
                    "#@ verify\ndef should_skip_pycache(x: int) -> int:\n    return x\n",
                ),
            ],
        );

        let discovered = collect_verify_targets(&[], &dir).unwrap();
        let names: Vec<String> = discovered
            .iter()
            .map(|p| {
                p.strip_prefix(&dir)
                    .unwrap()
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "/")
            })
            .collect();
        assert_eq!(
            names,
            vec![
                "packages/sub/src/subpkg/verified_b.py",
                "src/app/verified_a.py",
            ]
        );

        // Directory walk for `check` only includes `#@ verify` files.
        let dir_check = collect_verify_targets(&[dir.join("src/app")], &dir).unwrap();
        assert_eq!(dir_check.len(), 1);
        assert!(dir_check[0].ends_with("verified_a.py"));

        // Directory walk for `inspect` includes ALL `.py` files (still skipping ignored dirs).
        let dir_inspect = collect_inspect_targets(&[dir.join("src/app")], &dir).unwrap();
        assert_eq!(dir_inspect.len(), 2);

        // Empty workspace with no `#@ verify` files exits 0 cleanly for check, gen, and inspect.
        let empty = write_temp_pkg("auto_discovery_empty", &[("src/app/plain.py", "x = 1\n")]);
        assert_eq!(
            run_check(&VerifyOptions {
                root: Some(empty.clone()),
                ..Default::default()
            })
            .unwrap(),
            0
        );
        assert_eq!(
            run_gen(&VerifyOptions {
                root: Some(empty.clone()),
                ..Default::default()
            })
            .unwrap(),
            0
        );
        assert_eq!(
            run_inspect(&InspectOptions {
                paths: vec![],
                root: Some(empty.clone()),
            })
            .unwrap(),
            0
        );

        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&empty);
    }

    #[test]
    fn cache_by_default_parallel_check_companion_lookup_and_forbid_auto_axioms() {
        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_err()
        {
            return;
        }

        let dir = write_temp_pkg(
            "cache_parallel_axioms",
            &[
                (
                    "src/pkg/alpha.py",
                    r#"
#@ verify
#@ ensures result == x + 1
def inc(x: int) -> int:
    return x + 1
"#,
                ),
                (
                    "src/pkg/beta.py",
                    r#"
#@ verify
#@ ensures result == x * 2
def dbl(x: int) -> int:
    return x + x
"#,
                ),
                (
                    "verify/pkg/alpha.dfy",
                    r#"include "alpha.dfy.gen"

module AlphaExtra {
  import opened Pkg_Alpha

  lemma IncGt(x: int)
    ensures inc(x) > x
  {}
}
"#,
                ),
            ],
        );

        // Run parallel auto-discovery with `--out` omitted -> writes into `<root>/.leesh-cache/verify`
        // and picks up `<root>/verify/pkg/alpha.dfy` without polluting `<root>/verify/` with `.dfy.gen`!
        let opts = VerifyOptions {
            paths: vec![],
            root: Some(dir.clone()),
            out: None,
            dafny: Some(dafny_bin.clone()),
            jobs: Some(2),
            timeout_seconds: Some(30),
            forbid_auto_axioms: false,
            ..Default::default()
        };
        assert_eq!(run_check(&opts).unwrap(), 0);
        assert!(dir.join(".leesh-cache/verify/pkg/alpha.dfy.gen").is_file());
        assert!(dir.join(".leesh-cache/verify/pkg/beta.dfy.gen").is_file());
        assert!(!dir.join("verify/pkg/alpha.dfy.gen").exists());
        assert!(!dir.join("verify/pkg/beta.dfy.gen").exists());

        // Add a module with an auto-stubbed `{:axiom}` helper (unlowerable regex body).
        let ax_file = dir.join("src/pkg/with_axiom.py");
        std::fs::write(
            &ax_file,
            r#"
import re

def clean_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s)

#@ verify
#@ ensures result == clean_ws(s)
def normalize(s: str) -> str:
    return clean_ws(s)
"#,
        )
        .unwrap();

        // Allowed by default:
        assert_eq!(
            run_check(&VerifyOptions {
                paths: vec![ax_file.clone()],
                root: Some(dir.clone()),
                dafny: Some(dafny_bin.clone()),
                ..Default::default()
            })
            .unwrap(),
            0
        );

        // Rejected with exit 1 when `--forbid-auto-axioms` is passed:
        assert_eq!(
            run_check(&VerifyOptions {
                paths: vec![ax_file.clone()],
                root: Some(dir.clone()),
                dafny: Some(dafny_bin.clone()),
                forbid_auto_axioms: true,
                ..Default::default()
            })
            .unwrap(),
            1
        );

        // Also rejected when configured via `[verify].forbid_auto_axioms = true` in `leesh.toml`:
        std::fs::write(
            dir.join("leesh.toml"),
            "[verify]\nforbid_auto_axioms = true\njobs = 2\ntimeout_seconds = 30\n",
        )
        .unwrap();
        assert_eq!(
            run_check(&VerifyOptions {
                paths: vec![ax_file],
                root: Some(dir.clone()),
                dafny: Some(dafny_bin),
                ..Default::default()
            })
            .unwrap(),
            1
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn failing_verification_emits_pythonic_counterexample() {
        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        let dir = write_temp_pkg(
            "leesh_ce_e2e",
            &[(
                "src/pkg/bad.py",
                r#"
# @ verify
# @ requires limit > 0
# @ ensures result => price <= limit
def within_limit(price: int, limit: int) -> bool:
    return price >= 0
"#,
            )],
        );
        let src_roots = discover_src_roots(&dir);
        let out_dir = dir.join(".leesh-cache/verify");
        let (unit, _report) = lower_and_emit_unit(
            &dir.join("src/pkg/bad.py"),
            &dir,
            &src_roots,
            &out_dir,
            None,
        )
        .unwrap();
        let outcome = runner::verify_unit_with_options(&dafny_bin, unit, Some(20), true).unwrap();
        assert!(!outcome.passed, "buggy function must fail verification");
        assert!(
            outcome.output.contains("Counterexample (best-effort):"),
            "expected formatted counterexample in output:\n{}",
            outcome.output
        );
        assert!(
            outcome.output.contains("price") && outcome.output.contains("limit"),
            "expected counterexample bindings for price/limit:\n{}",
            outcome.output
        );
        assert!(
            !outcome
                .output
                .contains("WARNING: the following counterexample"),
            "raw Dafny warning noise should be stripped:\n{}",
            outcome.output
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn changed_filter_maps_sidecar_verify_dfy_and_summary_runs() {
        let dir = write_temp_pkg(
            "leesh_changed_sidecar",
            &[
                (
                    "src/pkg/alpha.py",
                    r#"
# @ verify
# @ ensures result == x + 1
def inc(x: int) -> int:
    return x + 1
"#,
                ),
                (
                    "src/pkg/beta.py",
                    r#"
# @ verify
# @ ensures IsNonNeg(result)
def clamp(x: int) -> int:
    return x if x >= 0 else 0
"#,
                ),
                (
                    "src/pkg/beta.verify.dfy",
                    "predicate IsNonNeg(n: int) { n >= 0 }\n",
                ),
            ],
        );
        let run_git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&dir)
                .status()
                .unwrap();
            assert!(status.success(), "git {:?} failed", args);
        };
        run_git(&["init", "-q"]);
        run_git(&["config", "user.email", "test@example.com"]);
        run_git(&["config", "user.name", "Test"]);
        run_git(&["add", "."]);
        run_git(&["commit", "-q", "-m", "initial"]);

        // Clean tree -> zero changed targets
        let all = collect_verify_targets(&[], &dir).unwrap();
        assert_eq!(all.len(), 2);
        let none_changed = apply_changed_filter(all.clone(), &dir, &Some(None)).unwrap();
        assert!(none_changed.is_empty());

        // Modify ONLY beta.verify.dfy -> beta.py must be selected!
        std::fs::write(
            dir.join("src/pkg/beta.verify.dfy"),
            "predicate IsNonNeg(n: int) { n >= 0 }\n// edited\n",
        )
        .unwrap();
        let changed = apply_changed_filter(all, &dir, &Some(None)).unwrap();
        assert_eq!(changed.len(), 1);
        assert!(changed[0].ends_with("src/pkg/beta.py"));

        // `run_summary` should succeed both for full workspace and `--changed`.
        assert_eq!(
            run_summary(&SummaryOptions {
                root: Some(dir.clone()),
                changed: Some(None),
                ..Default::default()
            })
            .unwrap(),
            0
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_check_fails_fast_on_ver002_and_run_lint_enforces_strict() {
        let dir = write_temp_pkg(
            "leesh_ver002_fastfail",
            &[
                (
                    "src/pkg/sneaky.py",
                    r#"
# @ verify
# @ ensures result == x + 1
def inc(x: int) -> int:
    return x + 1
"#,
                ),
                (
                    "src/pkg/sneaky.verify.dfy",
                    r#"lemma Sneaky(x: int)
  ensures false
{
  assume false;
}
"#,
                ),
            ],
        );

        // Pass a nonexistent Dafny binary path to prove `run_check` fails fast on VER002
        // BEFORE ever attempting to invoke Dafny!
        let exit = run_check(&VerifyOptions {
            root: Some(dir.clone()),
            dafny: Some(PathBuf::from("/nonexistent/dafny-should-not-run")),
            ..Default::default()
        })
        .unwrap();
        assert_eq!(exit, 1, "run_check must fail fast with exit 1 on VER002");

        // `run_lint` also returns 1 on VER002.
        assert_eq!(
            run_lint(&LintOptions {
                root: Some(dir.clone()),
                ..Default::default()
            })
            .unwrap(),
            1
        );

        // Replace VER002 with a VER003 warning (unused ghost predicate):
        // non-strict lint passes (0), strict lint fails (1).
        std::fs::write(
            dir.join("src/pkg/sneaky.verify.dfy"),
            "predicate UnusedHelper(n: int) { n >= 0 }\n",
        )
        .unwrap();
        assert_eq!(
            run_lint(&LintOptions {
                root: Some(dir.clone()),
                strict: false,
                ..Default::default()
            })
            .unwrap(),
            0
        );
        assert_eq!(
            run_lint(&LintOptions {
                root: Some(dir.clone()),
                strict: true,
                ..Default::default()
            })
            .unwrap(),
            1
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn stub_generator_emits_datatypes_constants_and_callables() {
        let dir = write_temp_pkg(
            "leesh_stub_gen",
            &[(
                "src/pkg/pricing.py",
                r#"
from dataclasses import dataclass
from enum import StrEnum

MAX_DISCOUNT = 50

class Tier(StrEnum):
    FREE = "free"
    PRO = "pro"

@dataclass(frozen=True)
class Quote:
    amount: int
    tier: Tier

    # @ verify
    # @ ensures result >= 0
    def net(self) -> int:
        return self.amount if self.amount >= 0 else 0

# @ verify
# @ requires amount >= 0
# @ ensures result >= 0
def apply_cap(amount: int) -> int:
    if amount > MAX_DISCOUNT:
        return MAX_DISCOUNT
    return amount

# @ verify
# @ requires raw >= 0
def parse_positive(raw: int) -> int:
    if raw == 0:
        raise ValueError("zero")
    return raw
"#,
            )],
        );

        let py_path = dir.join("src/pkg/pricing.py");
        let src_roots = discover_src_roots(&dir);
        let (rel_mod, src_rel) = compute_module_paths(&py_path, &dir, &src_roots);
        let report =
            lower::lower_file_with_report(&py_path, &rel_mod, &src_rel, src_roots, Some(&dir))
                .unwrap();

        let stub = lint::format_module_stub(&report);
        assert!(
            stub.contains("// Sidecar stub for src/pkg/pricing.py -> pricing.verify.dfy"),
            "missing stub header:\n{stub}"
        );
        assert!(
            stub.contains("// Module: Pkg_Pricing | Time unit: seconds"),
            "missing module/time unit:\n{stub}"
        );
        assert!(
            stub.contains("//   datatype Tier = FREE | PRO"),
            "missing enum datatype:\n{stub}"
        );
        assert!(
            stub.contains("//   datatype Quote = Quote(amount: int, tier: Tier)"),
            "missing dataclass datatype:\n{stub}"
        );
        assert!(
            stub.contains("//   const MAX_DISCOUNT: int := 50"),
            "missing constant:\n{stub}"
        );
        assert!(
            stub.contains("//   function apply_cap(amount: int): (result: int)"),
            "missing function signature:\n{stub}"
        );
        assert!(
            stub.contains(
                "//   method parse_positive(raw: int) returns (result: Result<int, ValueError>)"
            ) || stub.contains(
                "//   function parse_positive(raw: int): (result: Result<int, ValueError>)"
            ),
            "missing Result callable signature:\n{stub}"
        );
        assert!(
            stub.contains("//   function Quote.net(): (result: int)"),
            "missing dataclass member signature:\n{stub}"
        );

        // CLI entry point `run_stub` succeeds without Dafny.
        assert_eq!(
            run_stub(&StubOptions {
                paths: vec![py_path],
                root: Some(dir.clone()),
            })
            .unwrap(),
            0
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn analyze_proofs_surfaces_vacuous_contradictory_warning_with_dafny() {
        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        let dir = write_temp_pkg(
            "leesh_analyze_proofs",
            &[(
                "src/pkg/vacuous.py",
                r#"
# @ verify
# @ requires x > 0 and x < 0
# @ ensures result == 42
def impossible(x: int) -> int:
    # @ assert x == 42
    return x
"#,
            )],
        );

        let src_roots = discover_src_roots(&dir);
        let out_dir = dir.join(".leesh-cache/verify");
        let (unit, _report) = lower_and_emit_unit(
            &dir.join("src/pkg/vacuous.py"),
            &dir,
            &src_roots,
            &out_dir,
            None,
        )
        .unwrap();

        let outcome = runner::verify_unit_with_run_options(
            &dafny_bin,
            unit,
            runner::RunDafnyOptions {
                timeout_seconds: Some(20),
                extract_counterexamples: false,
                analyze_proofs: true,
                proof_stats: false,
            },
        )
        .unwrap();

        assert!(
            outcome.output.contains("Warning:")
                && outcome.output.contains("contradictory assumptions"),
            "expected Dafny --analyze-proofs contradictory assumptions warning, got:\n{}",
            outcome.output
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn discovery_surfaces_unattached_requires_instead_of_dropping_file() {
        let dir = write_temp_pkg(
            "unattached_requires",
            &[(
                "src/pkg/broken_spec.py",
                r#"
# @ verify
# @ requires x > 0

def detached(x: int) -> int:
    return x + 1
"#,
            )],
        );

        let err = collect_verify_targets(&[], &dir).unwrap_err();
        assert!(
            err.message.contains("src/pkg/broken_spec.py")
                && err.message.contains("not attached to any `def`"),
            "expected surfaced attachment error, got: {}",
            err.message
        );

        // Even without `# @ verify`, an unattached `# @ requires` is surfaced cleanly.
        let dir2 = write_temp_pkg(
            "unattached_requires_only",
            &[(
                "src/pkg/stray.py",
                r#"
# @ requires x > 0

def f(x: int) -> int:
    return x
"#,
            )],
        );
        let err2 = collect_verify_targets(&[], &dir2).unwrap_err();
        assert!(
            err2.message.contains("not attached to any `def`"),
            "expected surfaced attachment error, got: {}",
            err2.message
        );

        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir2);
    }

    #[test]
    fn monorepo_packages_get_collision_safe_dfy_gen_cache_paths() {
        let dir = write_temp_pkg(
            "collision_safe_cache",
            &[
                (
                    "packages/a/src/common.py",
                    r#"
# @ verify
# @ ensures result == 1
def pkg_val() -> int:
    return 1
"#,
                ),
                (
                    "packages/b/src/common.py",
                    r#"
# @ verify
# @ ensures result == 2
def pkg_val() -> int:
    return 2
"#,
                ),
            ],
        );

        let out_dir = dir.join(".leesh-cache/verify");
        let gen_opts = VerifyOptions {
            paths: Vec::new(),
            root: Some(dir.clone()),
            out: Some(out_dir.clone()),
            jobs: Some(2),
            ..Default::default()
        };
        assert_eq!(run_gen(&gen_opts).unwrap(), 0);

        let gen_a = out_dir.join("packages/a/src/common.dfy.gen");
        let gen_b = out_dir.join("packages/b/src/common.dfy.gen");
        assert!(gen_a.is_file(), "missing {}", gen_a.display());
        assert!(gen_b.is_file(), "missing {}", gen_b.display());
        let src_a = std::fs::read_to_string(&gen_a).unwrap();
        let src_b = std::fs::read_to_string(&gen_b).unwrap();
        assert!(src_a.contains("ensures result == 1"));
        assert!(src_b.contains("ensures result == 2"));

        if runner::resolve_dafny_bin(None, None).is_ok() {
            assert_eq!(run_check(&gen_opts).unwrap(), 0);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn transitive_changed_selects_verified_caller_when_unmarked_helper_edited() {
        let dir = write_temp_pkg(
            "transitive_changed",
            &[
                (
                    "src/pkg/helper.py",
                    "def bump(x: int) -> int:\n    return x + 1\n",
                ),
                (
                    "src/pkg/mid.py",
                    "from pkg.helper import bump\n\ndef bump2(x: int) -> int:\n    return bump(x)\n",
                ),
                (
                    "src/pkg/caller.py",
                    r#"
from pkg.mid import bump2

# @ verify
# @ ensures result == x + 1
def entry(x: int) -> int:
    return bump2(x)
"#,
                ),
                (
                    "src/pkg/unrelated.py",
                    r#"
# @ verify
# @ ensures result == x
def id_fn(x: int) -> int:
    return x
"#,
                ),
            ],
        );

        let canon_dir = dir.canonicalize().unwrap_or(dir.clone());
        let helper = canon_dir.join("src/pkg/helper.py");
        let caller = canon_dir.join("src/pkg/caller.py");
        let unrelated = canon_dir.join("src/pkg/unrelated.py");

        // Initialize a temporary git repo, commit initial state, then edit unmarked `helper.py`.
        let git = |args: &[&str]| {
            let status = std::process::Command::new("git")
                .args(args)
                .current_dir(&canon_dir)
                .env("GIT_AUTHOR_NAME", "test")
                .env("GIT_AUTHOR_EMAIL", "test@example.com")
                .env("GIT_COMMITTER_NAME", "test")
                .env("GIT_COMMITTER_EMAIL", "test@example.com")
                .status()
                .unwrap();
            assert!(status.success(), "git {args:?} failed");
        };
        git(&["init", "-q"]);
        git(&["add", "."]);
        git(&["commit", "-q", "-m", "init"]);

        // Edit unmarked `helper.py` in working tree.
        std::fs::write(
            &helper,
            "def bump(x: int) -> int:\n    return x + 1  # edited\n",
        )
        .unwrap();

        let all_targets = collect_verify_targets(&[], &canon_dir).unwrap();
        assert_eq!(all_targets.len(), 2);
        let filtered = apply_changed_filter(all_targets, &canon_dir, &Some(None)).unwrap();
        assert_eq!(
            filtered,
            vec![caller],
            "expected only caller.py via transitive import of edited helper.py (not {unrelated:?})"
        );

        // Also verify `run_lint --changed` catches a newly added orphan `.verify.dfy` sidecar!
        std::fs::write(
            canon_dir.join("src/pkg/orphan.verify.dfy"),
            "predicate Orphan(x: int) { x > 0 }\n",
        )
        .unwrap();
        let lint_exit = run_lint(&LintOptions {
            paths: Vec::new(),
            root: Some(canon_dir.clone()),
            changed: Some(None),
            strict: false,
        })
        .unwrap();
        assert_eq!(
            lint_exit, 1,
            "expected lint --changed to fail on orphan sidecar"
        );

        let _ = std::fs::remove_dir_all(&canon_dir);
    }

    #[test]
    fn analyze_proofs_detects_dead_branch_caused_by_assume_pure_axiom() {
        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_err()
        {
            return;
        }

        let dir = write_temp_pkg(
            "dead_branch_axiom",
            &[(
                "src/pkg/nan_guard.py",
                r#"
# @ assume_pure
# @ ensures not result
def is_nan_like(x: float) -> bool:
    return x != x

# @ verify
# @ ensures result >= 0.0
def sanitize(x: float) -> float:
    if is_nan_like(x):
        return 0.0
    if x < 0.0:
        return -x
    return x
"#,
            )],
        );

        let py_path = dir.join("src/pkg/nan_guard.py");
        let report = lower::lower_file_with_report(
            &py_path,
            "pkg/nan_guard",
            "src/pkg/nan_guard.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();

        let warnings = check_dead_branches_for_report(&dafny_bin, &report, Some(15));
        assert!(
            warnings.iter().any(|w| w.contains("then-branch")
                && w.contains("sanitize")
                && w.contains("unreachable")),
            "expected dead then-branch warning for `is_nan_like` guard, got: {warnings:?}"
        );
        // The `x < 0.0` branch and its `else` branch are genuinely reachable -> should only have 1 dead branch!
        assert_eq!(
            warnings.len(),
            1,
            "expected exactly 1 dead branch warning (not reachable branches), got: {warnings:?}"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn trust_summary_and_forbid_all_axioms_cover_all_three_categories() {
        let dir = write_temp_pkg(
            "trust_categories",
            &[
                (
                    "src/pkg/ext.py",
                    "import hashlib\ndef ext_hash(s: str) -> str:\n    return hashlib.sha256(s.encode()).hexdigest()\n",
                ),
                (
                    "src/pkg/mod_a.py",
                    r#"
from pkg.ext import ext_hash

# @ assume_pure
# @ ensures result >= 0
def pure_len(s: str) -> int:
    return len(s)

# @ verify
# @ ensures result >= 0
def run(xs: list[int], tag: str) -> int:
    h = ext_hash(tag)
    ys = sorted(xs)
    return pure_len(h) + len(ys)
"#,
                ),
            ],
        );

        let py_path = dir.join("src/pkg/mod_a.py");
        let report = lower::lower_file_with_report(
            &py_path,
            "pkg/mod_a",
            "src/pkg/mod_a.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();

        let json_str = render_trust_json(&[(&report, "pkg/mod_a".into())], Some(&dir)).unwrap();
        let val: serde_json::Value = serde_json::from_str(&json_str).unwrap();
        assert_eq!(val["totals"]["auto_axioms"], 1);
        assert_eq!(val["totals"]["assume_pure"], 1);
        assert_eq!(val["totals"]["generated_axioms"], 1);
        assert_eq!(val["totals"]["total_axioms"], 3);
        assert_eq!(val["modules"][0]["assume_pure"][0]["name"], "pure_len");
        assert_eq!(
            val["modules"][0]["assume_pure"][0]["ensures"][0],
            "result >= 0"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}
