//! Emit `.dfy.gen`, locate companion `.dfy`, invoke `dafny verify`, and rewrite diagnostics via source map.

use crate::verify::ir::SourceLoc;
use crate::verify::lower::VerifyError;
use crate::verify::setup;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[derive(Debug, Clone)]
pub struct GeneratedUnit {
    pub rel_module_no_ext: String,
    pub source_path: PathBuf,
    pub gen_path: PathBuf,
    pub companion_path: Option<PathBuf>,
    pub companion_display_path: Option<PathBuf>,
    pub source_map: Vec<Option<SourceLoc>>,
}

#[derive(Debug, Clone)]
pub struct CheckOutcome {
    pub unit: GeneratedUnit,
    pub verified_path: PathBuf,
    pub passed: bool,
    pub summary: String,
    pub output: String,
}

/// Write `<out>/<rel_module_no_ext>.dfy.gen` and detect an optional persistent `.dfy` companion.
pub fn write_generated_dfy(
    out_dir: &Path,
    rel_module_no_ext: &str,
    source_path: &Path,
    dfy_content: &str,
    source_map: Vec<Option<SourceLoc>>,
) -> Result<GeneratedUnit, VerifyError> {
    write_generated_dfy_with_companion_root(
        out_dir,
        None,
        rel_module_no_ext,
        source_path,
        dfy_content,
        source_map,
    )
}

/// Write `<out>/<rel_module_no_ext>.dfy.gen` and detect an optional persistent `.dfy` companion
/// in `out_dir` or (when running in cache mode) `fallback_companion_root`.
pub fn write_generated_dfy_with_companion_root(
    out_dir: &Path,
    fallback_companion_root: Option<&Path>,
    rel_module_no_ext: &str,
    source_path: &Path,
    dfy_content: &str,
    source_map: Vec<Option<SourceLoc>>,
) -> Result<GeneratedUnit, VerifyError> {
    write_generated_dfy_with_cache_key(
        out_dir,
        fallback_companion_root,
        rel_module_no_ext,
        rel_module_no_ext,
        source_path,
        dfy_content,
        source_map,
    )
}

/// Write `<out>/<cache_rel_no_ext>.dfy.gen` (package-collision-safe key) and detect an optional
/// persistent `.dfy` companion in `out_dir` or `fallback_companion_root`.
pub fn write_generated_dfy_with_cache_key(
    out_dir: &Path,
    fallback_companion_root: Option<&Path>,
    rel_module_no_ext: &str,
    cache_rel_no_ext: &str,
    source_path: &Path,
    dfy_content: &str,
    source_map: Vec<Option<SourceLoc>>,
) -> Result<GeneratedUnit, VerifyError> {
    let gen_path = out_dir.join(format!("{cache_rel_no_ext}.dfy.gen"));
    if let Some(parent) = gen_path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| {
            VerifyError::new(format!(
                "failed to create output directory {}: {e}",
                parent.display()
            ))
        })?;
    }
    std::fs::write(&gen_path, dfy_content)
        .map_err(|e| VerifyError::new(format!("failed to write {}: {e}", gen_path.display())))?;

    let local_companion = out_dir.join(format!("{cache_rel_no_ext}.dfy"));
    let (companion_path, companion_display_path) =
        if let Some(fallback_root) = fallback_companion_root {
            let fallback_companion = fallback_root.join(format!("{cache_rel_no_ext}.dfy"));
            if fallback_companion.is_file() {
                // Stage a copy next to `<out_dir>/<cache_rel>.dfy.gen` so `include "<name>.dfy.gen"`
                // resolves against the freshly generated cache file without polluting `<root>/verify/`.
                std::fs::copy(&fallback_companion, &local_companion).map_err(|e| {
                    VerifyError::new(format!(
                        "failed to stage companion {} into {}: {e}",
                        fallback_companion.display(),
                        local_companion.display()
                    ))
                })?;
                (Some(local_companion), Some(fallback_companion))
            } else if local_companion.is_file() {
                // Clean up any stale staged companion if the real one was removed.
                let _ = std::fs::remove_file(&local_companion);
                (None, None)
            } else {
                (None, None)
            }
        } else if local_companion.is_file() {
            (Some(local_companion.clone()), Some(local_companion))
        } else {
            (None, None)
        };

    Ok(GeneratedUnit {
        rel_module_no_ext: rel_module_no_ext.to_string(),
        source_path: source_path.to_path_buf(),
        gen_path,
        companion_path,
        companion_display_path,
        source_map,
    })
}

fn find_dafny_in_path(path_var: Option<&std::ffi::OsStr>) -> Option<PathBuf> {
    let path_var = path_var?;
    #[cfg(windows)]
    let candidates: &[&str] = &["dafny.exe", "dafny.cmd", "dafny.bat", "dafny"];
    #[cfg(not(windows))]
    let candidates: &[&str] = &["dafny"];

    for dir in std::env::split_paths(path_var) {
        if dir.as_os_str().is_empty() {
            continue;
        }
        for name in candidates {
            let full = dir.join(name);
            if is_executable_file(&full) {
                return Some(full);
            }
        }
    }
    None
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = std::fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_dafny_bin_with(
    explicit: Option<&Path>,
    leesh_dafny_env: Option<&str>,
    dafny_bin_env: Option<&str>,
    config_dafny: Option<&Path>,
    path_dafny: Option<PathBuf>,
    managed_dafny: Option<PathBuf>,
) -> Result<PathBuf, VerifyError> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    if let Some(env_bin) = leesh_dafny_env.map(str::trim).filter(|s| !s.is_empty()) {
        return Ok(PathBuf::from(env_bin));
    }
    if let Some(env_bin) = dafny_bin_env.map(str::trim).filter(|s| !s.is_empty()) {
        return Ok(PathBuf::from(env_bin));
    }
    if let Some(p) = config_dafny {
        return Ok(p.to_path_buf());
    }
    if let Some(p) = path_dafny {
        return Ok(p);
    }
    if let Some(p) = managed_dafny.filter(|p| p.is_file()) {
        return Ok(p);
    }
    Err(VerifyError::new(
        "dafny not found; run 'leesh verify setup' to install pinned Dafny 4.11.0, install via Nix/Homebrew, or pass --dafny <path>",
    ))
}

/// Resolve the `dafny` executable in priority order:
/// 1. `--dafny` flag
/// 2. `LEESH_DAFNY` / `DAFNY_BIN` env var
/// 3. `[verify].dafny` in `leesh.toml`
/// 4. `dafny` on `$PATH`
/// 5. Managed cache `~/.cache/leesh/dafny/4.11.0/dafny/dafny` (or `dafny.exe` on Windows)
/// 6. Clear error instructing the user to run `leesh verify setup`.
pub fn resolve_dafny_bin(
    explicit: Option<&Path>,
    config_dafny: Option<&Path>,
) -> Result<PathBuf, VerifyError> {
    let leesh_env = std::env::var("LEESH_DAFNY").ok();
    let dafny_env = std::env::var("DAFNY_BIN").ok();
    let path_dafny = find_dafny_in_path(std::env::var_os("PATH").as_deref());
    let managed = setup::managed_dafny_path();
    resolve_dafny_bin_with(
        explicit,
        leesh_env.as_deref(),
        dafny_env.as_deref(),
        config_dafny,
        path_dafny,
        managed,
    )
}

/// Resolve the `dafny` executable, optionally running `leesh verify setup` when missing.
pub fn resolve_dafny_bin_or_setup(
    explicit: Option<&Path>,
    config_dafny: Option<&Path>,
    auto_setup: bool,
) -> Result<PathBuf, VerifyError> {
    match resolve_dafny_bin(explicit, config_dafny) {
        Ok(path) => Ok(path),
        Err(_err) if auto_setup && explicit.is_none() && config_dafny.is_none() => {
            eprintln!(
                "note: dafny not found; installing pinned Dafny {} into managed cache...",
                setup::DAFNY_VERSION
            );
            setup::install_dafny(false).map_err(VerifyError::new)
        }
        Err(err) => Err(err),
    }
}

/// Rewrite Dafny diagnostic locations (`<stdin>(L,C)` or `<gen_path>(L,C)`) to
/// `<py_path>:<py_line> [<dfy_gen_path>:<L>,<C>]` when source-mapped, or
/// `[<dfy_gen_path>:<L>,<C>]` otherwise.
pub fn rewrite_dafny_diagnostics(
    output: &str,
    gen_path: &Path,
    source_map: &[Option<SourceLoc>],
) -> String {
    let gen_display = gen_path.display().to_string();
    let gen_file_name = gen_path
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_default();

    let mut out = String::with_capacity(output.len() + 128);
    for (idx, line) in output.lines().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        if let Some(rewritten) =
            rewrite_diagnostic_line(line, &gen_display, &gen_file_name, source_map)
        {
            out.push_str(&rewritten);
        } else {
            out.push_str(line);
        }
    }
    if output.ends_with('\n') {
        out.push('\n');
    }
    out
}

fn rewrite_diagnostic_line(
    line: &str,
    gen_display: &str,
    gen_file_name: &str,
    source_map: &[Option<SourceLoc>],
) -> Option<String> {
    let trimmed_start = line.trim_start();
    let leading = &line[..line.len() - trimmed_start.len()];
    let open_paren = trimmed_start.find('(')?;
    let target = &trimmed_start[..open_paren];
    let is_target_gen = target == "<stdin>"
        || target == gen_display
        || (!gen_file_name.is_empty()
            && target.ends_with(&gen_file_name)
            && (target.len() == gen_file_name.len()
                || target.as_bytes()[target.len() - gen_file_name.len() - 1] == b'/'
                || target.as_bytes()[target.len() - gen_file_name.len() - 1] == b'\\'));
    if !is_target_gen {
        return None;
    }
    let after_open = &trimmed_start[open_paren + 1..];
    let close_paren = after_open.find(')')?;
    let coords = &after_open[..close_paren];
    let (line_s, col_s) = coords.split_once(',')?;
    let dfy_line: usize = line_s.trim().parse().ok()?;
    let dfy_col: usize = col_s.trim().parse().ok()?;
    let rest = &after_open[close_paren + 1..];

    let mapped = dfy_line
        .checked_sub(1)
        .and_then(|i| source_map.get(i))
        .and_then(|opt| opt.as_ref());

    if let Some(loc) = mapped {
        Some(format!(
            "{leading}{}:{} [{gen_display}:{dfy_line},{dfy_col}]{rest}",
            loc.path, loc.line
        ))
    } else {
        Some(format!(
            "{leading}[{gen_display}:{dfy_line},{dfy_col}]{rest}"
        ))
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RunDafnyOptions {
    pub timeout_seconds: Option<u64>,
    pub extract_counterexamples: bool,
    pub analyze_proofs: bool,
    pub proof_stats: bool,
}

/// Run `dafny verify --stdin` directly on in-memory Dafny source code.
pub fn run_dafny_stdin(
    dafny_bin: &Path,
    dfy_source: &str,
    timeout_seconds: Option<u64>,
    extra_args: &[&str],
) -> Result<std::process::Output, VerifyError> {
    let mut cmd = Command::new(dafny_bin);
    cmd.arg("verify");
    if let Some(secs) = timeout_seconds {
        cmd.arg("--verification-time-limit").arg(secs.to_string());
    }
    for arg in extra_args {
        cmd.arg(arg);
    }
    let mut child = cmd
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| {
            VerifyError::new(format!(
                "failed to run `{}`: {e} (run 'leesh verify setup', pass --dafny <path>, or set LEESH_DAFNY / DAFNY_BIN)",
                dafny_bin.display()
            ))
        })?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(dfy_source.as_bytes()).map_err(|e| {
            VerifyError::new(format!("failed to stream source to dafny stdin: {e}"))
        })?;
    }
    child
        .wait_with_output()
        .map_err(|e| VerifyError::new(format!("failed waiting for dafny: {e}")))
}

fn invoke_dafny(
    dafny_bin: &Path,
    unit: &GeneratedUnit,
    opts: RunDafnyOptions,
    extract_counterexample: bool,
) -> Result<(PathBuf, std::process::Output), VerifyError> {
    let mut cmd = Command::new(dafny_bin);
    cmd.arg("verify");
    if let Some(secs) = opts.timeout_seconds {
        cmd.arg("--verification-time-limit").arg(secs.to_string());
    }
    if opts.analyze_proofs {
        cmd.arg("--analyze-proofs");
    }
    if extract_counterexample {
        cmd.arg("--extract-counterexample")
            .arg("--show-snippets:false");
    } else if opts.proof_stats {
        // Only record the original run. A diagnostic retry has a different budget.
        let path = std::path::absolute(unit.gen_path.with_extension("csv")).map_err(|e| {
            VerifyError::new(format!("failed to resolve proof statistics path: {e}"))
        })?;
        let name = path.to_str().filter(|s| !s.contains(';')).ok_or_else(|| {
            VerifyError::new("Dafny CSV log paths must be UTF-8 and cannot contain ';'")
        })?;
        cmd.arg("--log-format")
            .arg(format!("csv;LogFileName={name}"));
    }
    if let Some(companion) = unit.companion_path.clone() {
        cmd.arg("--verify-included-files");
        cmd.arg(&companion);
        let out = cmd.output().map_err(|e| {
            VerifyError::new(format!(
                "failed to run `{}`: {e} (run 'leesh verify setup', pass --dafny <path>, or set LEESH_DAFNY / DAFNY_BIN)",
                dafny_bin.display()
            ))
        })?;
        let display_path = unit
            .companion_display_path
            .clone()
            .unwrap_or_else(|| companion.clone());
        Ok((display_path, out))
    } else {
        // Dafny 4.11 rejects CLI filenames without a `.dfy` extension, so pipe
        // self-contained `.dfy.gen` files via `--stdin` (while companion `.dfy`
        // files can `include "<name>.dfy.gen"` natively).
        let source = std::fs::read(&unit.gen_path).map_err(|e| {
            VerifyError::new(format!("failed to read {}: {e}", unit.gen_path.display()))
        })?;
        let mut child = cmd
            .arg("--stdin")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                VerifyError::new(format!(
                    "failed to run `{}`: {e} (run 'leesh verify setup', pass --dafny <path>, or set LEESH_DAFNY / DAFNY_BIN)",
                    dafny_bin.display()
                ))
            })?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(&source).map_err(|e| {
                VerifyError::new(format!(
                    "failed to stream {} to dafny stdin: {e}",
                    unit.gen_path.display()
                ))
            })?;
        }
        let out = child
            .wait_with_output()
            .map_err(|e| VerifyError::new(format!("failed waiting for dafny: {e}")))?;
        Ok((unit.gen_path.clone(), out))
    }
}

fn combine_output(output: &std::process::Output) -> String {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    match (stdout.trim().is_empty(), stderr.trim().is_empty()) {
        (false, false) => format!("{stdout}\n{stderr}"),
        (false, true) => stdout.to_string(),
        (true, false) => stderr.to_string(),
        (true, true) => String::new(),
    }
}

/// Run `dafny verify` on the companion `.dfy` (if present) or `.dfy.gen` directly.
pub fn verify_unit(
    dafny_bin: &Path,
    unit: GeneratedUnit,
    timeout_seconds: Option<u64>,
) -> Result<CheckOutcome, VerifyError> {
    verify_unit_with_run_options(
        dafny_bin,
        unit,
        RunDafnyOptions {
            timeout_seconds,
            extract_counterexamples: false,
            ..Default::default()
        },
    )
}

/// Run `dafny verify` on a generated unit, optionally re-running failed verifications
/// with `--extract-counterexample` to render Pythonic counterexamples.
pub fn verify_unit_with_options(
    dafny_bin: &Path,
    unit: GeneratedUnit,
    timeout_seconds: Option<u64>,
    extract_counterexamples: bool,
) -> Result<CheckOutcome, VerifyError> {
    verify_unit_with_run_options(
        dafny_bin,
        unit,
        RunDafnyOptions {
            timeout_seconds,
            extract_counterexamples,
            ..Default::default()
        },
    )
}

fn has_proof_errors(summary: &str) -> bool {
    summary.starts_with("Dafny program verifier finished with ")
        && super::parse_dafny_counts(summary).1 > 0
}

fn attach_counterexamples(original: &str, retry: &str, source_map: &[Option<SourceLoc>]) -> String {
    use std::collections::HashMap;

    let mut models = HashMap::new();
    let mut lines = retry.lines().peekable();
    while let Some(error) = lines.next() {
        if !error.contains("): Error: ")
            || !lines
                .peek()
                .is_some_and(|line| line.trim() == "Related counterexample:")
        {
            continue;
        }
        let mut block = String::new();
        while let Some(line) =
            lines.next_if(|line| line.starts_with([' ', '\t']) && !line.trim().is_empty())
        {
            block.push_str(line);
            block.push('\n');
        }
        // Identical diagnostics can refer to distinct postconditions.
        models
            .entry(error)
            .and_modify(|model| *model = None)
            .or_insert(Some(block));
    }
    let mut result = String::with_capacity(original.len());
    for line in original.split_inclusive('\n') {
        result.push_str(line);
        let diagnostic = line.trim_end();
        if let Some(Some(model)) = models.remove(diagnostic)
            && original.lines().filter(|l| *l == diagnostic).count() == 1
        {
            if !line.ends_with('\n') {
                result.push('\n');
            }
            result.push_str(&super::counterexample::format_counterexamples_in_output(
                &model, source_map,
            ));
        }
    }
    result
}

/// Run `dafny verify` on a generated unit with full `RunDafnyOptions`
/// (timeout, counterexample extraction, and `--analyze-proofs`).
pub fn verify_unit_with_run_options(
    dafny_bin: &Path,
    unit: GeneratedUnit,
    opts: RunDafnyOptions,
) -> Result<CheckOutcome, VerifyError> {
    let (verified_path, output) = invoke_dafny(dafny_bin, &unit, opts, false)?;
    let raw_combined = combine_output(&output);
    let passed = output.status.success();

    let summary = raw_combined
        .lines()
        .rev()
        .find(|l| l.contains("Dafny program verifier finished"))
        .or_else(|| raw_combined.lines().rev().find(|l| !l.trim().is_empty()))
        .unwrap_or("")
        .trim()
        .to_string();

    // A counterexample run has a shorter budget and may fail on different
    // obligations. Only take models for errors seen in the original run.
    let mut effective_raw = raw_combined;
    if !passed && opts.extract_counterexamples && has_proof_errors(&summary) {
        let retry_opts = RunDafnyOptions {
            timeout_seconds: Some(opts.timeout_seconds.unwrap_or(15).min(15)),
            ..opts
        };
        if let Ok((_, retry)) = invoke_dafny(dafny_bin, &unit, retry_opts, true) {
            effective_raw =
                attach_counterexamples(&effective_raw, &combine_output(&retry), &unit.source_map);
        }
    }

    let mut combined = rewrite_dafny_diagnostics(&effective_raw, &unit.gen_path, &unit.source_map);
    if let (Some(staged), Some(display)) = (&unit.companion_path, &unit.companion_display_path)
        && staged != display
    {
        combined = combined.replace(
            &staged.display().to_string(),
            &display.display().to_string(),
        );
    }

    Ok(CheckOutcome {
        unit,
        verified_path,
        passed,
        summary,
        output: combined,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolve_dafny_follows_exact_precedence_and_errors_clearly() {
        let tmp = std::env::temp_dir().join(format!("leesh-resolve-dafny-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let managed = tmp.join("dafny");
        std::fs::write(&managed, b"stub").unwrap();

        // 1. CLI explicit wins over everything
        assert_eq!(
            resolve_dafny_bin_with(
                Some(Path::new("/cli/dafny")),
                Some("/env/leesh"),
                Some("/env/dafny"),
                Some(Path::new("/cfg/dafny")),
                Some(PathBuf::from("/path/dafny")),
                Some(managed.clone()),
            )
            .unwrap(),
            PathBuf::from("/cli/dafny")
        );

        // 2a. LEESH_DAFNY wins over DAFNY_BIN and config
        assert_eq!(
            resolve_dafny_bin_with(
                None,
                Some("/env/leesh"),
                Some("/env/dafny"),
                Some(Path::new("/cfg/dafny")),
                Some(PathBuf::from("/path/dafny")),
                Some(managed.clone()),
            )
            .unwrap(),
            PathBuf::from("/env/leesh")
        );

        // 2b. DAFNY_BIN wins over config
        assert_eq!(
            resolve_dafny_bin_with(
                None,
                Some("   "),
                Some("/env/dafny"),
                Some(Path::new("/cfg/dafny")),
                Some(PathBuf::from("/path/dafny")),
                Some(managed.clone()),
            )
            .unwrap(),
            PathBuf::from("/env/dafny")
        );

        // 3. [verify].dafny wins over PATH and managed cache
        assert_eq!(
            resolve_dafny_bin_with(
                None,
                None,
                None,
                Some(Path::new("/cfg/dafny")),
                Some(PathBuf::from("/path/dafny")),
                Some(managed.clone()),
            )
            .unwrap(),
            PathBuf::from("/cfg/dafny")
        );

        // 4. PATH wins over managed cache
        assert_eq!(
            resolve_dafny_bin_with(
                None,
                None,
                None,
                None,
                Some(PathBuf::from("/path/dafny")),
                Some(managed.clone()),
            )
            .unwrap(),
            PathBuf::from("/path/dafny")
        );

        // 5. Managed cache used if file exists
        assert_eq!(
            resolve_dafny_bin_with(None, None, None, None, None, Some(managed.clone())).unwrap(),
            managed
        );

        // 6. Missing everywhere returns actionable setup message
        let err = resolve_dafny_bin_with(
            None,
            None,
            None,
            None,
            None,
            Some(tmp.join("does-not-exist")),
        )
        .unwrap_err();
        assert!(err.message.contains("leesh verify setup"));

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn companion_dfy_verifies_included_dfy_gen_bodies_end_to_end() {
        let Ok(dafny_bin) = resolve_dafny_bin(None, None) else {
            return;
        };
        if Command::new(&dafny_bin).arg("--version").output().is_err() {
            return;
        }

        let tmp =
            std::env::temp_dir().join(format!("leesh-companion-included-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let broken_gen = r#"module BrokenIncluded {
  function Bad(): (r: int)
    ensures r == 1
  {
    0
  }
}
"#;
        let companion_src = r#"include "broken.dfy.gen"

module CompanionProofs {
  import opened BrokenIncluded

  lemma Trivial()
    ensures true
  {}
}
"#;
        std::fs::write(tmp.join("broken.dfy"), companion_src).unwrap();
        let unit = write_generated_dfy(
            &tmp,
            "broken",
            &tmp.join("broken.py"),
            broken_gen,
            vec![None; 8],
        )
        .unwrap();
        assert!(unit.companion_path.is_some());

        let outcome = verify_unit(&dafny_bin, unit, Some(15)).unwrap();
        assert!(
            !outcome.passed,
            "expected companion verification to FAIL on broken included `.dfy.gen` body, but got PASS:\n{}",
            outcome.output
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
