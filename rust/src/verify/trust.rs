//! Trust categorization and deterministic trust ledger (`verify-trust.lock`).
//!
//! Tracks all 3 trust categories per verified module:
//! - `auto_axioms`: auto-stubbed external/unverified leaf functions
//! - `assume_pure`: explicit `#@ assume_pure` callables along with their exact `ensures` clauses
//! - `generated_axioms`: generated helper `{:axiom}`s (such as `sorted_*` helpers)

use crate::verify::{
    collect_verify_targets, compute_module_paths, default_verify_jobs, discover_src_roots, lower,
    resolve_workspace_root, setup,
};
use crate::workspace;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const TRUST_LOCK_VERSION: u32 = 1;
pub const DEFAULT_TRUST_LOCKFILE: &str = "verify-trust.lock";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AssumePureEntry {
    pub name: String,
    pub ensures: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleTrustInfo {
    pub module: String,
    pub source_path: String,
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub sidecar_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub sidecar_sha256: Option<String>,
    pub auto_axioms: Vec<String>,
    pub assume_pure: Vec<AssumePureEntry>,
    pub generated_axioms: Vec<String>,
}

impl ModuleTrustInfo {
    pub fn total_axioms(&self) -> usize {
        self.auto_axioms.len() + self.assume_pure.len() + self.generated_axioms.len()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrustLockfile {
    pub version: u32,
    pub modules: Vec<ModuleTrustInfo>,
}

impl TrustLockfile {
    pub fn from_entries(mut modules: Vec<ModuleTrustInfo>) -> Self {
        modules.sort_by(|a, b| (&a.source_path, &a.module).cmp(&(&b.source_path, &b.module)));
        Self {
            version: TRUST_LOCK_VERSION,
            modules,
        }
    }

    pub fn to_json_pretty(&self) -> Result<String, String> {
        let mut json = serde_json::to_string_pretty(self)
            .map_err(|e| format!("failed to serialize trust lockfile: {e}"))?;
        json.push('\n');
        Ok(json)
    }

    pub fn from_json_str(content: &str) -> Result<Self, String> {
        let parsed: Self = serde_json::from_str(content)
            .map_err(|e| format!("failed to parse trust lockfile: {e}"))?;
        if parsed.version != TRUST_LOCK_VERSION {
            return Err(format!(
                "unsupported trust lockfile schema version {} (expected {})",
                parsed.version, TRUST_LOCK_VERSION
            ));
        }
        Ok(parsed)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TrustDiff {
    pub violations: Vec<String>,
    pub notices: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrustMode {
    Write,
    Check,
}

#[derive(Debug, Clone)]
pub struct TrustOptions {
    pub paths: Vec<PathBuf>,
    pub root: Option<PathBuf>,
    pub lockfile: PathBuf,
    pub mode: TrustMode,
    pub jobs: Option<usize>,
}

/// Extract all 3 trust categories (`auto_axioms`, explicit `#@ assume_pure`, `generated_axioms`)
/// plus optional sidecar metadata from a lowered module report.
pub fn extract_module_trust(
    report: &lower::LowerReport,
    rel_module_no_ext: &str,
    root: Option<&Path>,
) -> ModuleTrustInfo {
    let mut auto_set: BTreeSet<String> = report.auto_axioms.iter().cloned().collect();
    let mut assume_pure_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut generated_set: BTreeSet<String> = BTreeSet::new();

    for f in &report.ir.functions {
        if !f.assume_pure {
            continue;
        }
        if auto_set.contains(&f.name) {
            continue;
        }
        if f.name.starts_with("sorted_") && f.ensures_locs.is_empty() {
            generated_set.insert(f.name.clone());
        } else {
            assume_pure_map.insert(f.name.clone(), f.ensures.clone());
        }
    }

    for dc in &report.ir.dataclasses {
        for m in &dc.methods {
            if !m.assume_pure {
                continue;
            }
            let qual = format!("{}.{}", dc.name, m.name);
            if auto_set.contains(&qual) {
                continue;
            }
            assume_pure_map.insert(qual, m.ensures.clone());
        }
    }

    for e in &report.ir.enums {
        for m in &e.methods {
            if !m.assume_pure {
                continue;
            }
            let qual = format!("{}.{}", e.name, m.name);
            if auto_set.contains(&qual) {
                continue;
            }
            assume_pure_map.insert(qual, m.ensures.clone());
        }
    }

    for u in &report.ir.unions {
        for m in &u.methods {
            if !m.assume_pure {
                continue;
            }
            let qual = format!("{}.{}", u.name, m.name);
            if auto_set.contains(&qual) {
                continue;
            }
            if m.loc.is_none() {
                generated_set.insert(qual);
            } else {
                assume_pure_map.insert(qual, m.ensures.clone());
            }
        }
    }

    // Ensure auto_axioms is cleanly sorted & deduplicated.
    let auto_axioms: Vec<String> = std::mem::take(&mut auto_set).into_iter().collect();
    let assume_pure: Vec<AssumePureEntry> = assume_pure_map
        .into_iter()
        .map(|(name, ensures)| AssumePureEntry { name, ensures })
        .collect();
    let generated_axioms: Vec<String> = generated_set.into_iter().collect();

    let (sidecar_path, sidecar_sha256) = if let Some(sc) = &report.sidecar_path {
        let rel = if let Some(r) = root {
            let canon_r = r.canonicalize().unwrap_or_else(|_| r.to_path_buf());
            let canon_sc = sc.canonicalize().unwrap_or_else(|_| sc.clone());
            canon_sc
                .strip_prefix(&canon_r)
                .or_else(|_| sc.strip_prefix(r))
                .unwrap_or(sc)
                .to_string_lossy()
                .replace(std::path::MAIN_SEPARATOR, "/")
        } else {
            sc.to_string_lossy().replace(std::path::MAIN_SEPARATOR, "/")
        };
        let sha = setup::sha256_file(sc).ok();
        (Some(rel), sha)
    } else {
        (None, None)
    };

    ModuleTrustInfo {
        module: rel_module_no_ext.to_string(),
        source_path: report.ir.source_rel_path.clone(),
        sidecar_path,
        sidecar_sha256,
        auto_axioms,
        assume_pure,
        generated_axioms,
    }
}

/// Diff a live trust lockfile against a committed `verify-trust.lock`.
///
/// Any newly introduced untrusted assumption (new auto-axiom, new `#@ assume_pure`,
/// modified `#@ assume_pure` ensures clauses, or new generated axiom) produces a violation.
/// Removals or sidecar hash updates without new axioms produce friendly notices only.
pub fn diff_trust_lockfiles(locked: &TrustLockfile, live: &TrustLockfile) -> TrustDiff {
    let mut diff = TrustDiff::default();
    let locked_by_path: BTreeMap<&str, &ModuleTrustInfo> = locked
        .modules
        .iter()
        .map(|m| (m.source_path.as_str(), m))
        .collect();
    let live_paths: BTreeSet<&str> = live
        .modules
        .iter()
        .map(|m| m.source_path.as_str())
        .collect();

    for live_mod in &live.modules {
        let locked_mod = locked_by_path.get(live_mod.source_path.as_str()).copied();

        let locked_auto: BTreeSet<&str> = locked_mod
            .map(|m| m.auto_axioms.iter().map(String::as_str).collect())
            .unwrap_or_default();
        let live_auto: BTreeSet<&str> = live_mod.auto_axioms.iter().map(String::as_str).collect();
        for a in &live_auto {
            if !locked_auto.contains(a) {
                diff.violations.push(format!(
                    "{}: new auto-axiom `{a}` (not recorded in trust lockfile)",
                    live_mod.source_path
                ));
            }
        }
        for a in &locked_auto {
            if !live_auto.contains(a) {
                diff.notices.push(format!(
                    "{}: removed auto-axiom `{a}`",
                    live_mod.source_path
                ));
            }
        }

        let locked_ap: BTreeMap<&str, &[String]> = locked_mod
            .map(|m| {
                m.assume_pure
                    .iter()
                    .map(|e| (e.name.as_str(), e.ensures.as_slice()))
                    .collect()
            })
            .unwrap_or_default();
        let live_ap: BTreeMap<&str, &[String]> = live_mod
            .assume_pure
            .iter()
            .map(|e| (e.name.as_str(), e.ensures.as_slice()))
            .collect();
        for (name, ensures) in &live_ap {
            match locked_ap.get(name) {
                None => {
                    diff.violations.push(format!(
                        "{}: new `#@ assume_pure` callable `{name}` ({} ensures)",
                        live_mod.source_path,
                        ensures.len()
                    ));
                }
                Some(prev) if prev != ensures => {
                    diff.violations.push(format!(
                        "{}: `#@ assume_pure` callable `{name}` ensures changed (locked: {prev:?}, live: {ensures:?})",
                        live_mod.source_path
                    ));
                }
                Some(_) => {}
            }
        }
        for name in locked_ap.keys() {
            if !live_ap.contains_key(name) {
                diff.notices.push(format!(
                    "{}: removed `#@ assume_pure` callable `{name}`",
                    live_mod.source_path
                ));
            }
        }

        let locked_gen: BTreeSet<&str> = locked_mod
            .map(|m| m.generated_axioms.iter().map(String::as_str).collect())
            .unwrap_or_default();
        let live_gen: BTreeSet<&str> = live_mod
            .generated_axioms
            .iter()
            .map(String::as_str)
            .collect();
        for g in &live_gen {
            if !locked_gen.contains(g) {
                diff.violations.push(format!(
                    "{}: new generated axiom `{g}` (not recorded in trust lockfile)",
                    live_mod.source_path
                ));
            }
        }
        for g in &locked_gen {
            if !live_gen.contains(g) {
                diff.notices.push(format!(
                    "{}: removed generated axiom `{g}`",
                    live_mod.source_path
                ));
            }
        }

        if let Some(lm) = locked_mod
            && (lm.sidecar_path != live_mod.sidecar_path
                || lm.sidecar_sha256 != live_mod.sidecar_sha256)
        {
            diff.notices.push(format!(
                "{}: sidecar metadata updated",
                live_mod.source_path
            ));
        }
    }

    for locked_mod in &locked.modules {
        if !live_paths.contains(locked_mod.source_path.as_str()) {
            diff.notices.push(format!(
                "{}: module removed from verified set",
                locked_mod.source_path
            ));
        }
    }

    diff
}

fn trust_totals(lockfile: &TrustLockfile) -> (usize, usize, usize) {
    let auto: usize = lockfile.modules.iter().map(|m| m.auto_axioms.len()).sum();
    let ap: usize = lockfile.modules.iter().map(|m| m.assume_pure.len()).sum();
    let generated: usize = lockfile
        .modules
        .iter()
        .map(|m| m.generated_axioms.len())
        .sum();
    (auto, ap, generated)
}

/// Execute `leesh verify trust --write [PATH]` or `leesh verify trust --check [PATH]`.
pub fn run_trust(opts: &TrustOptions) -> Result<u8, String> {
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let verify_cfg = workspace::load_verify_config(&resolved_root)?;
    let py_files = collect_verify_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?;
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

    let results: Vec<Result<ModuleTrustInfo, lower::VerifyError>> = pool.install(|| {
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
                Ok(extract_module_trust(
                    &report,
                    &rel_module_no_ext,
                    Some(&resolved_root),
                ))
            })
            .collect()
    });

    let mut entries = Vec::with_capacity(results.len());
    for res in results {
        entries.push(res.map_err(|e| e.message)?);
    }

    let live = TrustLockfile::from_entries(entries);
    let lock_path = if opts.lockfile.is_absolute() {
        opts.lockfile.clone()
    } else {
        resolved_root.join(&opts.lockfile)
    };
    let display_lock = lock_path
        .strip_prefix(&resolved_root)
        .unwrap_or(&lock_path)
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "/");
    let (auto_n, ap_n, gen_n) = trust_totals(&live);

    match opts.mode {
        TrustMode::Write => {
            if let Some(parent) = lock_path.parent()
                && !parent.as_os_str().is_empty()
            {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("failed to create directory {}: {e}", parent.display()))?;
            }
            let json = live.to_json_pretty()?;
            std::fs::write(&lock_path, json)
                .map_err(|e| format!("failed to write {}: {e}", lock_path.display()))?;
            println!(
                "wrote {display_lock}: {} module(s) | {auto_n} auto-axiom(s), {ap_n} assume_pure, {gen_n} generated axiom(s)",
                live.modules.len()
            );
            Ok(0)
        }
        TrustMode::Check => {
            if !lock_path.is_file() {
                eprintln!(
                    "error: trust lockfile `{display_lock}` not found; run `leesh verify trust --write` to create it"
                );
                return Ok(1);
            }
            let raw = std::fs::read_to_string(&lock_path)
                .map_err(|e| format!("failed to read {}: {e}", lock_path.display()))?;
            let locked = TrustLockfile::from_json_str(&raw)?;
            let diff = diff_trust_lockfiles(&locked, &live);

            if !diff.violations.is_empty() {
                eprintln!(
                    "FAIL trust ledger check ({display_lock}): {} unapproved trust change(s):",
                    diff.violations.len()
                );
                for v in &diff.violations {
                    eprintln!("  - {v}");
                }
                eprintln!(
                    "Review the new/modified assumptions above, then run `leesh verify trust --write` to update `{display_lock}`."
                );
                return Ok(1);
            }

            if !diff.notices.is_empty() {
                for n in &diff.notices {
                    eprintln!("note: {n}");
                }
                eprintln!("note: run `leesh verify trust --write` to refresh `{display_lock}`.");
            }
            println!(
                "OK: trust ledger matches ({display_lock}: {} module(s) | {auto_n} auto-axiom(s), {ap_n} assume_pure, {gen_n} generated axiom(s))",
                live.modules.len()
            );
            Ok(0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn write_temp_workspace(prefix: &str, files: &[(&str, &str)]) -> PathBuf {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("leesh_trust_{prefix}_{}_{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (rel, content) in files {
            let full = dir.join(rel);
            if let Some(parent) = full.parent() {
                std::fs::create_dir_all(parent).unwrap();
            }
            std::fs::write(full, content).unwrap();
        }
        dir.canonicalize().unwrap_or(dir)
    }

    #[test]
    fn trust_lockfile_write_check_and_detects_new_or_changed_assumptions() {
        let dir = write_temp_workspace(
            "ledger",
            &[
                (
                    "src/pkg/ext.py",
                    r#"
import hashlib

def opaque_hash(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()
"#,
                ),
                (
                    "src/pkg/core.py",
                    r#"
from pkg.ext import opaque_hash

# @ assume_pure
# @ ensures result >= 0
def trusted_score(x: int) -> int:
    return abs(x)

# @ verify
# @ ensures result >= 0
def compute(x: int, xs: list[int], tag: str) -> int:
    _h = opaque_hash(tag)
    ys = sorted(xs)
    return trusted_score(x) + len(ys)
"#,
                ),
                (
                    "src/pkg/core.verify.dfy",
                    "lemma Sanity(x: int) ensures x == x {}\n",
                ),
            ],
        );

        let lock_rel = PathBuf::from(DEFAULT_TRUST_LOCKFILE);
        let write_opts = TrustOptions {
            paths: Vec::new(),
            root: Some(dir.clone()),
            lockfile: lock_rel.clone(),
            mode: TrustMode::Write,
            jobs: Some(1),
        };
        assert_eq!(run_trust(&write_opts).unwrap(), 0);

        let lock_file = dir.join(DEFAULT_TRUST_LOCKFILE);
        assert!(lock_file.is_file());
        let raw = std::fs::read_to_string(&lock_file).unwrap();
        let locked = TrustLockfile::from_json_str(&raw).unwrap();
        assert_eq!(locked.version, 1);
        assert_eq!(locked.modules.len(), 1);
        let m = &locked.modules[0];
        assert_eq!(m.source_path, "src/pkg/core.py");
        assert_eq!(m.sidecar_path.as_deref(), Some("src/pkg/core.verify.dfy"));
        assert!(m.sidecar_sha256.as_ref().is_some_and(|s| s.len() == 64));
        assert_eq!(m.auto_axioms, vec!["opaque_hash"]);
        assert_eq!(
            m.assume_pure,
            vec![AssumePureEntry {
                name: "trusted_score".into(),
                ensures: vec!["result >= 0".into()],
            }]
        );
        assert_eq!(m.generated_axioms.len(), 1);
        assert!(m.generated_axioms[0].starts_with("sorted_"));

        // 1. Unchanged check passes.
        let check_opts = TrustOptions {
            mode: TrustMode::Check,
            ..write_opts.clone()
        };
        assert_eq!(run_trust(&check_opts).unwrap(), 0);

        // 2. Changing an `#@ assume_pure` ensures clause FAILS `--check`.
        std::fs::write(
            dir.join("src/pkg/core.py"),
            r#"
from pkg.ext import opaque_hash

# @ assume_pure
# @ ensures result > 100
def trusted_score(x: int) -> int:
    return abs(x)

# @ verify
# @ ensures result >= 0
def compute(x: int, xs: list[int], tag: str) -> int:
    _h = opaque_hash(tag)
    ys = sorted(xs)
    return trusted_score(x) + len(ys)
"#,
        )
        .unwrap();
        assert_eq!(run_trust(&check_opts).unwrap(), 1);

        // 3. Removing an axiom (dropping opaque_hash & sorted) PASSES `--check` cleanly!
        std::fs::write(
            dir.join("src/pkg/core.py"),
            r#"
# @ assume_pure
# @ ensures result >= 0
def trusted_score(x: int) -> int:
    return abs(x)

# @ verify
# @ ensures result >= 0
def compute(x: int, xs: list[int], tag: str) -> int:
    return trusted_score(x) + len(xs)
"#,
        )
        .unwrap();
        assert_eq!(run_trust(&check_opts).unwrap(), 0);

        // 4. Adding a brand-new `#@ assume_pure` callable FAILS `--check`.
        std::fs::write(
            dir.join("src/pkg/core.py"),
            r#"
# @ assume_pure
# @ ensures result >= 0
def trusted_score(x: int) -> int:
    return abs(x)

# @ assume_pure
# @ ensures result >= 1
def brand_new_axiom(x: int) -> int:
    return x

# @ verify
# @ ensures result >= 0
def compute(x: int, xs: list[int], tag: str) -> int:
    return trusted_score(x) + brand_new_axiom(x)
"#,
        )
        .unwrap();
        assert_eq!(run_trust(&check_opts).unwrap(), 1);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
