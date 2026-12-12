//! Verification meta-linter (`VER001`–`VER003`) and typed sidecar stub formatter.

use crate::verify::emit_dafny;
use crate::verify::lower;
use crate::verify::spec::{DirectiveKind, LineIndex, extract_file_specs, parse_raw_directives};
use crate::verify::{discover_verify_roots, resolve_input_path, should_skip_dir};
use ruff_python_ast as py;
use std::collections::{BTreeSet, VecDeque};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LintSeverity {
    Error,
    Warning,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyLintFinding {
    pub code: &'static str, // "VER001", "VER002", "VER003"
    pub severity: LintSeverity,
    pub path: String, // workspace-relative display path
    pub line: usize,  // 1-based line (1 if file-level)
    pub message: String,
}

/// Format a typed Dafny sidecar stub (`.verify.dfy`) from an already-lowered `LowerReport`.
pub fn format_module_stub(report: &lower::LowerReport) -> String {
    emit_dafny::emit_interface_stub(&report.ir)
}

/// Run verification lint checks (`VER001`, `VER002`, `VER003`) across the workspace or target set.
///
/// - When `explicit_paths` is empty and `!changed_only`, runs `VER001` across all
///   `discover_verify_roots(root)`.
/// - When `explicit_paths` contains directories (or `.verify.dfy` files), scans those for `VER001`.
/// - Always runs `VER002` and `VER003` on all `py_files` and their sibling `.verify.dfy` sidecars
///   (as well as any explicit `.verify.dfy` files).
pub fn lint_workspace_or_targets(
    root: &Path,
    py_files: &[PathBuf],
    explicit_paths: &[PathBuf],
    changed_only: bool,
) -> Vec<VerifyLintFinding> {
    lint_workspace_or_targets_with_sidecars(root, py_files, explicit_paths, changed_only, &[])
}

/// Like [`lint_workspace_or_targets`], plus an optional set of changed `.verify.dfy` sidecars
/// (used by `--changed` so `VER001`/`VER002`/`VER003` still run on modified/orphan/stale sidecars).
pub fn lint_workspace_or_targets_with_sidecars(
    root: &Path,
    py_files: &[PathBuf],
    explicit_paths: &[PathBuf],
    changed_only: bool,
    changed_sidecars: &[PathBuf],
) -> Vec<VerifyLintFinding> {
    let mut findings: Vec<VerifyLintFinding> = Vec::new();
    let canon_root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());

    // 1. Collect `.verify.dfy` sidecars for VER001.
    let mut ver001_sidecars: BTreeSet<PathBuf> = BTreeSet::new();
    let mut explicit_sidecars: BTreeSet<PathBuf> = BTreeSet::new();
    let resolved_explicit: Vec<PathBuf> = explicit_paths
        .iter()
        .filter_map(|raw| resolve_input_path(raw, &canon_root).ok())
        .collect();

    if explicit_paths.is_empty() && !changed_only {
        for sr in discover_verify_roots(&canon_root) {
            for sc in walk_sidecar_files(&sr) {
                ver001_sidecars.insert(sc);
            }
        }
    } else if !changed_only {
        for canon in &resolved_explicit {
            if canon.is_dir() {
                for sc in walk_sidecar_files(canon) {
                    ver001_sidecars.insert(sc);
                }
            } else if canon.is_file() && is_sidecar_file(canon) {
                ver001_sidecars.insert(canon.clone());
                explicit_sidecars.insert(canon.clone());
            }
        }
    } else {
        // In `--changed` mode, inspect changed `.verify.dfy` sidecars (filtered by `explicit_paths`
        // if any were provided) as well as any explicit `.verify.dfy` file arguments.
        for sc in changed_sidecars {
            let canon = sc.canonicalize().unwrap_or_else(|_| sc.clone());
            if !canon.is_file() || !is_sidecar_file(&canon) {
                continue;
            }
            let in_scope = resolved_explicit.is_empty()
                || resolved_explicit
                    .iter()
                    .any(|p| canon == *p || (p.is_dir() && canon.starts_with(p)));
            if in_scope {
                ver001_sidecars.insert(canon.clone());
                explicit_sidecars.insert(canon);
            }
        }
        for canon in &resolved_explicit {
            if canon.is_file() && is_sidecar_file(canon) {
                ver001_sidecars.insert(canon.clone());
                explicit_sidecars.insert(canon.clone());
            }
        }
    }

    for sidecar in &ver001_sidecars {
        check_ver001(&canon_root, sidecar, &mut findings);
    }

    // 2. Run VER002 on target `.py` files and collect their sibling `.verify.dfy` sidecars.
    let mut checked_py: BTreeSet<PathBuf> = BTreeSet::new();
    let mut sidecars_for_content: BTreeSet<PathBuf> = explicit_sidecars;

    for py in py_files {
        let canon_py = py.canonicalize().unwrap_or_else(|_| py.clone());
        if checked_py.insert(canon_py.clone()) {
            check_py_ver002(&canon_root, &canon_py, &mut findings);
            if let Some(sidecar) = sibling_sidecar_path(&canon_py)
                && sidecar.is_file()
            {
                sidecars_for_content.insert(sidecar.canonicalize().unwrap_or(sidecar));
            }
        }
    }

    // 3. Run VER002 and VER003 on all relevant `.verify.dfy` sidecars.
    for sidecar in &sidecars_for_content {
        check_sidecar_ver002(&canon_root, sidecar, &mut findings);
        if let Some(paired_py) = paired_py_path(sidecar)
            && paired_py.is_file()
        {
            check_sidecar_ver003(&canon_root, sidecar, &paired_py, &mut findings);
        }
    }

    findings.sort_by(|a, b| {
        (&a.path, a.line, a.code, &a.message).cmp(&(&b.path, b.line, b.code, &b.message))
    });
    findings.dedup();
    findings
}

fn is_sidecar_file(path: &Path) -> bool {
    path.file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| n.ends_with(".verify.dfy"))
}

fn sibling_sidecar_path(py_path: &Path) -> Option<PathBuf> {
    let stem = py_path.file_stem()?.to_str()?;
    Some(py_path.with_file_name(format!("{stem}.verify.dfy")))
}

fn paired_py_path(sidecar_path: &Path) -> Option<PathBuf> {
    let name = sidecar_path.file_name()?.to_str()?;
    let stem = name.strip_suffix(".verify.dfy")?;
    Some(sidecar_path.with_file_name(format!("{stem}.py")))
}

fn rel_display(path: &Path, canon_root: &Path) -> String {
    let canon = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    canon
        .strip_prefix(canon_root)
        .or_else(|_| path.strip_prefix(canon_root))
        .unwrap_or(path)
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "/")
}

fn walk_sidecar_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = walkdir::WalkDir::new(dir)
        .into_iter()
        .filter_entry(|e| e.depth() == 0 || !should_skip_dir(e))
        .filter_map(Result::ok)
        .filter(|e| e.file_type().is_file() && is_sidecar_file(e.path()))
        .map(|e| {
            let p = e.into_path();
            p.canonicalize().unwrap_or(p)
        })
        .collect();
    files.sort();
    files.dedup();
    files
}

fn check_ver001(canon_root: &Path, sidecar_path: &Path, findings: &mut Vec<VerifyLintFinding>) {
    let Some(py_path) = paired_py_path(sidecar_path) else {
        return;
    };
    let rel_sidecar = rel_display(sidecar_path, canon_root);
    let rel_py = rel_sidecar
        .strip_suffix(".verify.dfy")
        .map(|s| format!("{s}.py"))
        .unwrap_or_else(|| rel_display(&py_path, canon_root));

    if !py_path.is_file() {
        findings.push(VerifyLintFinding {
            code: "VER001",
            severity: LintSeverity::Error,
            path: rel_sidecar,
            line: 1,
            message: format!("orphan sidecar: no paired Python file {rel_py}"),
        });
    } else if !lower::file_has_verify_markers(&py_path) {
        findings.push(VerifyLintFinding {
            code: "VER001",
            severity: LintSeverity::Error,
            path: rel_sidecar,
            line: 1,
            message: format!(
                "stale sidecar: paired Python file {rel_py} has no # @ verify markers"
            ),
        });
    }
}

/// Strip `//` line comments, nested `/* ... */` block comments, `"..."` strings,
/// `@"..."` verbatim strings, and char literals (`'a'`, `'\''`, `'"'`) from Dafny text,
/// preserving exact 1-based line alignment (one output string per input line).
pub(super) fn strip_dafny_comments_and_strings(lines: &[&str]) -> Vec<String> {
    let mut out = Vec::with_capacity(lines.len());
    let mut block_depth: usize = 0;
    let mut in_verbatim_string = false;

    for &line in lines {
        let bytes = line.as_bytes();
        let mut buf = String::with_capacity(line.len());
        let mut i = 0;
        while i < bytes.len() {
            if block_depth > 0 {
                if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    block_depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    block_depth -= 1;
                    buf.push(' ');
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if in_verbatim_string {
                if bytes[i] == b'"' {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                        i += 2;
                    } else {
                        in_verbatim_string = false;
                        buf.push(' ');
                        i += 1;
                    }
                } else {
                    i += 1;
                }
                continue;
            }

            // Line comment `//`
            if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                break;
            }
            // Block comment `/*`
            if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                block_depth += 1;
                buf.push(' ');
                i += 2;
                continue;
            }
            // Verbatim string `@"..."`
            if bytes[i] == b'@' && i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                in_verbatim_string = true;
                buf.push(' ');
                i += 2;
                continue;
            }
            // Standard string `"..."`
            if bytes[i] == b'"' {
                buf.push(' ');
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                    } else if bytes[i] == b'"' {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            // Char literal `'c'` or `'\c'` (avoiding Dafny prime identifiers like `x'`)
            if bytes[i] == b'\'' {
                let prev_is_ident = i > 0 && is_ident_byte(bytes[i - 1]);
                if !prev_is_ident {
                    if i + 2 < bytes.len() && bytes[i + 1] != b'\\' && bytes[i + 2] == b'\'' {
                        buf.push(' ');
                        i += 3;
                        continue;
                    }
                    if i + 3 < bytes.len() && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
                        buf.push(' ');
                        i += 4;
                        continue;
                    }
                }
            }

            // Copy valid UTF-8 char
            let rest = &line[i..];
            if let Some(ch) = rest.chars().next() {
                buf.push(ch);
                i += ch.len_utf8();
            } else {
                break;
            }
        }
        out.push(buf);
    }

    out
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

fn has_allow_proof_escape_on_line(line: &str) -> bool {
    const MARKER: &str = "leesh:allow-proof-escape:";
    let Some(idx) = line.find(MARKER) else {
        return false;
    };
    let after = &line[idx + MARKER.len()..];
    let reason = after.trim().trim_end_matches("*/").trim();
    !reason.is_empty()
}

fn is_escape_allowed(raw_lines: &[&str], line_no: usize) -> bool {
    if line_no == 0 {
        return false;
    }
    if let Some(curr) = raw_lines.get(line_no - 1)
        && has_allow_proof_escape_on_line(curr)
    {
        return true;
    }
    if line_no >= 2
        && let Some(prev) = raw_lines.get(line_no - 2)
        && has_allow_proof_escape_on_line(prev)
    {
        return true;
    }
    false
}

/// Scan comment/string-stripped lines across physical line boundaries for forbidden proof escapes:
/// - raw `assume` statements
/// - `{:verify false}` / `{:verify, false}` / `{:\nverify false}` (with arbitrary whitespace/newlines)
/// - `{:axiom}` / `{:\naxiom}` (with arbitrary whitespace/newlines)
fn check_stripped_stream_ver002(
    rel_path: &str,
    raw_lines: &[&str],
    line_nos: &[usize],
    stripped_lines: &[String],
    check_assume: bool,
    check_axiom: bool,
    findings: &mut Vec<VerifyLintFinding>,
) {
    if line_nos.is_empty() || stripped_lines.is_empty() {
        return;
    }

    let total_len: usize = stripped_lines.iter().map(|s| s.len() + 1).sum();
    let mut joined = String::with_capacity(total_len);
    let mut byte_to_line: Vec<usize> = Vec::with_capacity(total_len);
    for (&line_no, line) in line_nos.iter().zip(stripped_lines.iter()) {
        joined.push_str(line);
        byte_to_line.resize(joined.len(), line_no);
        joined.push('\n');
        byte_to_line.push(line_no);
    }

    let bytes = joined.as_bytes();
    let len = bytes.len();

    // 1. Word-boundary raw `assume` statements (not `assume_pure`, `assumed_at`, `obj.assume`).
    if check_assume {
        let needle = b"assume";
        let mut i = 0;
        while i + needle.len() <= len {
            if &bytes[i..i + needle.len()] == needle {
                let prev_ok = i == 0 || (!is_ident_byte(bytes[i - 1]) && bytes[i - 1] != b'.');
                let after_idx = i + needle.len();
                let next_ok = if after_idx >= len {
                    true
                } else {
                    let next = bytes[after_idx];
                    next.is_ascii_whitespace() || next == b'{' || next == b'('
                };
                if prev_ok && next_ok {
                    let line_no = byte_to_line[i];
                    if !is_escape_allowed(raw_lines, line_no) {
                        findings.push(VerifyLintFinding {
                            code: "VER002",
                            severity: LintSeverity::Error,
                            path: rel_path.to_string(),
                            line: line_no,
                            message: "forbidden proof escape: raw `assume` statement bypasses verification (use `// leesh:allow-proof-escape: <reason>` to justify)".to_string(),
                        });
                    }
                    i = after_idx;
                    continue;
                }
            }
            i += 1;
        }
    }

    // 2. Multiline `{:verify false}` / `{:verify, false}` and `{:axiom}` attributes.
    let mut i = 0;
    while i < len {
        if bytes[i] == b'{' {
            let mut j = i + 1;
            while j < len && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < len && bytes[j] == b':' {
                j += 1;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if joined[j..].starts_with("verify") {
                    let after_kw = j + "verify".len();
                    if after_kw < len && !is_ident_byte(bytes[after_kw]) {
                        let mut k = after_kw;
                        let mut sep = false;
                        while k < len && (bytes[k].is_ascii_whitespace() || bytes[k] == b',') {
                            sep = true;
                            k += 1;
                        }
                        if sep && joined[k..].starts_with("false") {
                            let after_false = k + "false".len();
                            if after_false < len && !is_ident_byte(bytes[after_false]) {
                                let mut m = after_false;
                                while m < len && bytes[m].is_ascii_whitespace() {
                                    m += 1;
                                }
                                if m < len && bytes[m] == b'}' {
                                    let start_line = byte_to_line[i];
                                    let end_line = byte_to_line[m];
                                    if !is_escape_allowed(raw_lines, start_line)
                                        && !is_escape_allowed(raw_lines, end_line)
                                    {
                                        findings.push(VerifyLintFinding {
                                            code: "VER002",
                                            severity: LintSeverity::Error,
                                            path: rel_path.to_string(),
                                            line: start_line,
                                            message: "forbidden proof escape: `{:verify false}` disables verification (use `// leesh:allow-proof-escape: <reason>` to justify)".to_string(),
                                        });
                                    }
                                    i = m + 1;
                                    continue;
                                }
                            }
                        }
                    }
                } else if check_axiom && joined[j..].starts_with("axiom") {
                    let after_kw = j + "axiom".len();
                    if after_kw < len
                        && (bytes[after_kw] == b'}'
                            || bytes[after_kw] == b','
                            || bytes[after_kw].is_ascii_whitespace())
                    {
                        let end_idx = joined[after_kw..]
                            .find('}')
                            .map(|off| after_kw + off)
                            .unwrap_or(after_kw);
                        let start_line = byte_to_line[i];
                        let end_line = byte_to_line[end_idx.min(len - 1)];
                        if !is_escape_allowed(raw_lines, start_line)
                            && !is_escape_allowed(raw_lines, end_line)
                        {
                            findings.push(VerifyLintFinding {
                                code: "VER002",
                                severity: LintSeverity::Error,
                                path: rel_path.to_string(),
                                line: start_line,
                                message: "forbidden proof escape: `{:axiom}` introduces an unverified assumption (use `// leesh:allow-proof-escape: <reason>` to justify)".to_string(),
                            });
                        }
                        i = end_idx + 1;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
}

/// Strip outer redundant parentheses and trailing semicolons from a contract expression
/// without stripping non-enclosing parens like `(false) || (false)`.
fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        s = s.trim().trim_end_matches(';').trim();
        if !(s.starts_with('(') && s.ends_with(')')) {
            break;
        }
        let bytes = s.as_bytes();
        let mut depth = 0i32;
        let mut wraps_entire = true;
        for (idx, &b) in bytes.iter().enumerate() {
            if b == b'(' {
                depth += 1;
            } else if b == b')' {
                depth -= 1;
                if depth == 0 && idx + 1 < bytes.len() {
                    wraps_entire = false;
                    break;
                }
            }
        }
        if wraps_entire && depth == 0 {
            s = &s[1..s.len() - 1];
        } else {
            break;
        }
    }
    s
}

fn check_sidecar_ver002(
    canon_root: &Path,
    sidecar_path: &Path,
    findings: &mut Vec<VerifyLintFinding>,
) {
    let Ok(source) = std::fs::read_to_string(sidecar_path) else {
        return;
    };
    let rel = rel_display(sidecar_path, canon_root);
    let raw_lines: Vec<&str> = source.lines().collect();
    let stripped_lines = strip_dafny_comments_and_strings(&raw_lines);
    let line_nos: Vec<usize> = (1..=stripped_lines.len()).collect();

    check_stripped_stream_ver002(
        &rel,
        &raw_lines,
        &line_nos,
        &stripped_lines,
        true,
        true,
        findings,
    );
}

/// Extract the directive payload on a single `#@` / `# @` line.
fn strip_directive_prefix(raw_line: &str) -> Option<&str> {
    let trimmed = raw_line.trim_start();
    trimmed
        .strip_prefix("#@")
        .or_else(|| trimmed.strip_prefix("# @"))
}

/// Strip the leading directive keyword on the first line of a directive.
fn strip_leading_keyword(after_at: &str) -> &str {
    let rest = after_at.trim_start();
    let kw_len = rest
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    rest[kw_len..].trim_start()
}

/// Collect the 1-based start line numbers of all `#@ ensures` clauses attached to
/// `#@ assume_pure` callables in `source`.
fn collect_assume_pure_ensures_lines(
    source: &str,
    directives: &[crate::verify::spec::RawDirective],
) -> BTreeSet<usize> {
    let mut lines = BTreeSet::new();
    if let Ok(parsed) = ruff_python_parser::parse_module(source) {
        let stmts: Vec<py::Stmt> = parsed.into_syntax().body.into_iter().collect();
        let line_index = LineIndex::new(source);
        if let Ok(specs) = extract_file_specs(source, &stmts, &line_index) {
            for fn_spec in specs.fn_specs.values() {
                if fn_spec.assume_pure {
                    for &l in &fn_spec.ensures_lines {
                        lines.insert(l);
                    }
                }
            }
            return lines;
        }
    }

    // Fallback if AST parsing or attachment failed: group contiguous directive blocks.
    let mut block_start = 0usize;
    while block_start < directives.len() {
        let mut block_end = block_start;
        while block_end + 1 < directives.len()
            && directives[block_end + 1].start_line <= directives[block_end].end_line + 1
            && directives[block_end + 1].indent == directives[block_end].indent
        {
            block_end += 1;
        }
        let block = &directives[block_start..=block_end];
        if block.iter().any(|d| d.kind == DirectiveKind::AssumePure) {
            for d in block {
                if d.kind == DirectiveKind::Ensures {
                    lines.insert(d.start_line);
                }
            }
        }
        block_start = block_end + 1;
    }
    lines
}

fn check_py_ver002(canon_root: &Path, py_path: &Path, findings: &mut Vec<VerifyLintFinding>) {
    let Ok(source) = std::fs::read_to_string(py_path) else {
        return;
    };
    let rel = rel_display(py_path, canon_root);
    let raw_lines: Vec<&str> = source.lines().collect();

    if let Ok(directives) = parse_raw_directives(&source) {
        let assume_pure_ensures = collect_assume_pure_ensures_lines(&source, &directives);

        for d in directives {
            if matches!(d.kind, DirectiveKind::Verify | DirectiveKind::AssumePure) {
                continue;
            }
            // Collect exact (1-based line_no, payload) pairs for this directive.
            let mut payload_line_nos: Vec<usize> = Vec::new();
            let mut payload_slices: Vec<&str> = Vec::new();
            for line_no in d.start_line..=d.end_line {
                let Some(raw) = raw_lines.get(line_no - 1) else {
                    continue;
                };
                let Some(after_at) = strip_directive_prefix(raw) else {
                    continue;
                };
                let payload = if line_no == d.start_line {
                    strip_leading_keyword(after_at)
                } else {
                    after_at
                };
                payload_line_nos.push(line_no);
                payload_slices.push(payload);
            }
            let stripped_lines = strip_dafny_comments_and_strings(&payload_slices);

            let check_assume = matches!(d.kind, DirectiveKind::Spec | DirectiveKind::Assert);
            let check_axiom = true;
            check_stripped_stream_ver002(
                &rel,
                &raw_lines,
                &payload_line_nos,
                &stripped_lines,
                check_assume,
                check_axiom,
                findings,
            );

            // Check trivially vacuous `requires false` / `ensures true` (including parenthesized
            // and case-insensitive variants), plus `# @ assume_pure` carrying `ensures false`.
            if matches!(d.kind, DirectiveKind::Requires | DirectiveKind::Ensures) {
                let joined = stripped_lines.join(" ");
                let normalized = joined.trim().trim_end_matches(';').trim();
                let core_lower = strip_outer_parens(normalized).to_ascii_lowercase();
                let escape_allowed = is_escape_allowed(&raw_lines, d.start_line)
                    || (d.end_line != d.start_line && is_escape_allowed(&raw_lines, d.end_line));
                if !escape_allowed {
                    if d.kind == DirectiveKind::Requires && core_lower == "false" {
                        findings.push(VerifyLintFinding {
                            code: "VER002",
                            severity: LintSeverity::Error,
                            path: rel.clone(),
                            line: d.start_line,
                            message: format!(
                                "vacuous contract: `# @ requires {normalized}` makes every postcondition trivially true"
                            ),
                        });
                    } else if d.kind == DirectiveKind::Ensures && core_lower == "true" {
                        findings.push(VerifyLintFinding {
                            code: "VER002",
                            severity: LintSeverity::Error,
                            path: rel.clone(),
                            line: d.start_line,
                            message: format!(
                                "vacuous contract: `# @ ensures {normalized}` asserts nothing"
                            ),
                        });
                    } else if d.kind == DirectiveKind::Ensures
                        && core_lower == "false"
                        && assume_pure_ensures.contains(&d.start_line)
                    {
                        findings.push(VerifyLintFinding {
                            code: "VER002",
                            severity: LintSeverity::Error,
                            path: rel.clone(),
                            line: d.start_line,
                            message: format!(
                                "unsound contract: `# @ assume_pure` with `# @ ensures {normalized}` introduces an axiom of false"
                            ),
                        });
                    }
                }
            }
        }
    } else {
        // Fallback if directive parsing failed: still scan raw `#@` / `# @ ` lines for proof escapes.
        let mut line_nos = Vec::new();
        let mut payloads = Vec::new();
        for (idx, raw) in raw_lines.iter().enumerate() {
            let trimmed = raw.trim_start();
            let payload = if let Some(rest) = trimmed.strip_prefix("#@") {
                Some(rest)
            } else {
                trimmed.strip_prefix("# @ ")
            };
            if let Some(p) = payload
                && p.trim() != "assume_pure"
            {
                line_nos.push(idx + 1);
                payloads.push(p);
            }
        }
        let stripped_lines = strip_dafny_comments_and_strings(&payloads);
        check_stripped_stream_ver002(
            &rel,
            &raw_lines,
            &line_nos,
            &stripped_lines,
            true,
            true,
            findings,
        );
    }
}

/// Extract the declared name from a top-level `[ghost] predicate <Name>` or
/// `[ghost] function <Name>` line (comment/string-stripped).
/// Does NOT match `lemma` or `method`.
fn extract_top_level_helper_name(stripped_line: &str) -> Option<String> {
    let mut s = stripped_line.trim_start();
    if s.is_empty() {
        return None;
    }

    // Consume leading modifiers and attributes.
    loop {
        s = s.trim_start();
        if s.starts_with('{')
            && let Some(end) = s.find('}')
        {
            s = &s[end + 1..];
            continue;
        }
        let word_len = s
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let word = &s[..word_len];
        if matches!(word, "ghost" | "opaque" | "twostate" | "static")
            && s[word_len..].starts_with(|c: char| c.is_ascii_whitespace() || c == '{')
        {
            s = &s[word_len..];
            continue;
        }
        break;
    }

    s = s.trim_start();
    let kw_len = s
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    let kw = &s[..kw_len];
    if !matches!(kw, "predicate" | "function") {
        return None;
    }
    let rest = &s[kw_len..];
    if !rest.starts_with(|c: char| c.is_ascii_whitespace() || c == '{') {
        return None;
    }
    let mut after_kw = rest.trim_start();

    // Support legacy `function method <Name>` and inline attributes like `{:opaque}`.
    loop {
        after_kw = after_kw.trim_start();
        if after_kw.starts_with('{')
            && let Some(end) = after_kw.find('}')
        {
            after_kw = &after_kw[end + 1..];
            continue;
        }
        if kw == "function"
            && let Some(tail) = after_kw.strip_prefix("method")
            && tail.starts_with(|c: char| c.is_ascii_whitespace() || c == '{')
        {
            after_kw = tail;
            continue;
        }
        break;
    }

    after_kw = after_kw.trim_start();
    let first = after_kw.as_bytes().first().copied()?;
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return None;
    }
    let name_len = after_kw.bytes().take_while(|&b| is_ident_byte(b)).count();
    let name = &after_kw[..name_len];
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

fn contains_word_ident(text: &str, word: &str) -> bool {
    let bytes = text.as_bytes();
    let needle = word.as_bytes();
    if needle.is_empty() || needle.len() > bytes.len() {
        return false;
    }
    let mut i = 0;
    while i + needle.len() <= bytes.len() {
        if &bytes[i..i + needle.len()] == needle {
            let prev_ok = i == 0 || !is_ident_byte(bytes[i - 1]);
            let after = i + needle.len();
            let next_ok = after >= bytes.len() || !is_ident_byte(bytes[after]);
            if prev_ok && next_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Check whether a comment/string-stripped top-level line starts a non-helper root declaration
/// (`lemma`, `method`, `const`, `datatype`, `codatatype`, `type`, `newtype`, `class`, `trait`).
fn starts_top_level_root_decl(stripped_line: &str) -> bool {
    let mut s = stripped_line.trim_start();
    if s.is_empty() {
        return false;
    }
    loop {
        s = s.trim_start();
        if s.starts_with('{')
            && let Some(end) = s.find('}')
        {
            s = &s[end + 1..];
            continue;
        }
        let word_len = s
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let word = &s[..word_len];
        if matches!(
            word,
            "ghost" | "opaque" | "twostate" | "static" | "least" | "greatest"
        ) && s[word_len..].starts_with(|c: char| c.is_ascii_whitespace() || c == '{')
        {
            s = &s[word_len..];
            continue;
        }
        break;
    }
    s = s.trim_start();
    let kw_len = s
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    let kw = &s[..kw_len];
    matches!(
        kw,
        "lemma"
            | "method"
            | "const"
            | "datatype"
            | "codatatype"
            | "type"
            | "newtype"
            | "class"
            | "trait"
    ) && s[kw_len..].starts_with(|c: char| c.is_ascii_whitespace() || c == '{')
}

enum SidecarDeclKind {
    Helper(String),
    Root,
}

struct SidecarDecl {
    start_line: usize,
    kind: SidecarDeclKind,
    text: String,
}

fn check_sidecar_ver003(
    canon_root: &Path,
    sidecar_path: &Path,
    py_path: &Path,
    findings: &mut Vec<VerifyLintFinding>,
) {
    let Ok(sidecar_src) = std::fs::read_to_string(sidecar_path) else {
        return;
    };
    let Ok(py_src) = std::fs::read_to_string(py_path) else {
        return;
    };

    let sidecar_raw: Vec<&str> = sidecar_src.lines().collect();
    let sidecar_stripped = strip_dafny_comments_and_strings(&sidecar_raw);

    // 1. Partition top-level sidecar declarations into ghost helpers (`predicate`/`function`)
    //    vs root declarations (`lemma`, `method`, `const`, `datatype`, etc.).
    let mut decls: Vec<SidecarDecl> = Vec::new();
    let mut brace_depth: i32 = 0;
    for (idx, stripped) in sidecar_stripped.iter().enumerate() {
        if brace_depth == 0 {
            if let Some(name) = extract_top_level_helper_name(stripped) {
                decls.push(SidecarDecl {
                    start_line: idx + 1,
                    kind: SidecarDeclKind::Helper(name),
                    text: String::new(),
                });
            } else if starts_top_level_root_decl(stripped) {
                decls.push(SidecarDecl {
                    start_line: idx + 1,
                    kind: SidecarDeclKind::Root,
                    text: String::new(),
                });
            }
        }
        if let Some(cur) = decls.last_mut() {
            cur.text.push_str(stripped);
            cur.text.push('\n');
        } else if !stripped.trim().is_empty() {
            decls.push(SidecarDecl {
                start_line: idx + 1,
                kind: SidecarDeclKind::Root,
                text: format!("{stripped}\n"),
            });
        }
        for b in stripped.bytes() {
            if b == b'{' {
                brace_depth += 1;
            } else if b == b'}' {
                brace_depth = (brace_depth - 1).max(0);
            }
        }
    }

    let helpers: Vec<(usize, usize, &str)> = decls
        .iter()
        .enumerate()
        .filter_map(|(decl_idx, d)| match &d.kind {
            SidecarDeclKind::Helper(name) => Some((decl_idx, d.start_line, name.as_str())),
            SidecarDeclKind::Root => None,
        })
        .collect();

    if helpers.is_empty() {
        return;
    }

    // 2. Extract stripped directive lines from the paired `.py` file (verified module specs/asserts).
    let py_directive_raw: Vec<&str> = py_src.lines().filter_map(strip_directive_prefix).collect();
    let py_directive_stripped = strip_dafny_comments_and_strings(&py_directive_raw);

    // 3. Build reachability graph: seed from `.py` directives and sidecar root decls (lemmas/etc.),
    //    then BFS through helper -> helper references so unreachable mutual-recursion cycles are caught!
    let mut reachable = vec![false; helpers.len()];
    let mut queue: VecDeque<usize> = VecDeque::new();

    for (h_idx, &(_, _, name)) in helpers.iter().enumerate() {
        let used_in_py = py_directive_stripped
            .iter()
            .any(|line| contains_word_ident(line, name));
        let used_in_root = decls
            .iter()
            .any(|d| matches!(d.kind, SidecarDeclKind::Root) && contains_word_ident(&d.text, name));
        if used_in_py || used_in_root {
            reachable[h_idx] = true;
            queue.push_back(h_idx);
        }
    }

    while let Some(h_idx) = queue.pop_front() {
        let (decl_idx, _, cur_name) = helpers[h_idx];
        let body = &decls[decl_idx].text;
        for (other_idx, &(_, _, other_name)) in helpers.iter().enumerate() {
            if !reachable[other_idx]
                && other_name != cur_name
                && contains_word_ident(body, other_name)
            {
                reachable[other_idx] = true;
                queue.push_back(other_idx);
            }
        }
    }

    let rel_sidecar = rel_display(sidecar_path, canon_root);
    for (h_idx, &(_, decl_line, name)) in helpers.iter().enumerate() {
        if !reachable[h_idx] {
            findings.push(VerifyLintFinding {
                code: "VER003",
                severity: LintSeverity::Warning,
                path: rel_sidecar.clone(),
                line: decl_line,
                message: format!(
                    "unused ghost helper '{name}' in sidecar (not referenced by specs or lemmas)"
                ),
            });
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
            std::env::temp_dir().join(format!("leesh_lint_{prefix}_{}_{id}", std::process::id()));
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
    fn ver001_catches_orphan_and_stale_sidecars_and_passes_valid() {
        let dir = write_temp_workspace(
            "ver001",
            &[
                ("src/orphan.verify.dfy", "predicate P(x: int) { x > 0 }\n"),
                (
                    "src/stale.py",
                    "def add(x: int, y: int) -> int:\n    return x + y\n",
                ),
                ("src/stale.verify.dfy", "predicate Q(x: int) { x >= 0 }\n"),
                (
                    "src/good.py",
                    "# @ verify\n# @ ensures GoodPred(result)\ndef inc(x: int) -> int:\n    return x + 1\n",
                ),
                (
                    "src/good.verify.dfy",
                    "predicate GoodPred(x: int) { true }\n",
                ),
            ],
        );

        let py_files = vec![dir.join("src/good.py")];
        let findings = lint_workspace_or_targets(&dir, &py_files, &[], false);

        let ver001: Vec<&VerifyLintFinding> =
            findings.iter().filter(|f| f.code == "VER001").collect();
        assert_eq!(
            ver001.len(),
            2,
            "expected 2 VER001 findings, got: {ver001:?}"
        );
        assert!(ver001.iter().any(|f| {
            f.path == "src/orphan.verify.dfy"
                && f.severity == LintSeverity::Error
                && f.message
                    .contains("orphan sidecar: no paired Python file src/orphan.py")
        }));
        assert!(ver001.iter().any(|f| {
            f.path == "src/stale.verify.dfy"
                && f.severity == LintSeverity::Error
                && f.message.contains(
                    "stale sidecar: paired Python file src/stale.py has no # @ verify markers",
                )
        }));
        assert!(!ver001.iter().any(|f| f.path == "src/good.verify.dfy"));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn ver002_catches_escapes_and_vacuous_contracts_and_ignores_comments_strings_and_escape_hatch()
    {
        let dir = write_temp_workspace(
            "ver002",
            &[
                (
                    "src/escapes.py",
                    r#"
# @ assume_pure
def assumed_at(x: int) -> int:
    return x

# @ verify
# @ requires false
# @ ensures True
def vacuous(x: int) -> int:
    # @ assert x == x
    return x

# @ verify
# @ // leesh:allow-proof-escape: deliberate unreachable sentinel
# @ requires False
# @ ensures result == True
def allowed_vacuous(x: int) -> bool:
    return True

# @ spec lemma BadSpec(x: int)
# @ {
# @   assume x > 0;
# @ }
"#,
                ),
                (
                    "src/escapes.verify.dfy",
                    r#"// assume x > 0; should be ignored in line comments
/*
  assume y > 0;
  {:verify false}
  {:axiom}
*/
predicate Benign(s: string, assumed_at: int) {
  s == "assume x > 0; {:verify false} {:axiom}" && assumed_at >= 0
}

lemma BadAssume(x: int)
  ensures x > 0
{
  assume x > 0;
}

lemma {:verify false} BadVerifyFalse(x: int)
  ensures x == 0
{}

lemma {:verify, false} BadVerifyCommaFalse(x: int)
  ensures x == 0
{}

function {:axiom} BadAxiom(x: int): int

lemma AllowedAssume(x: int)
  ensures x > 0
{
  // leesh:allow-proof-escape: Z3 nonlinear arithmetic witness
  assume x > 0;
}

lemma EmptyReasonNotAllowed(x: int)
  ensures x > 0
{
  // leesh:allow-proof-escape:
  assume x > 0;
}
"#,
                ),
            ],
        );

        let py_files = vec![dir.join("src/escapes.py")];
        let findings = lint_workspace_or_targets(&dir, &py_files, &[], false);
        let ver002: Vec<&VerifyLintFinding> =
            findings.iter().filter(|f| f.code == "VER002").collect();

        // Python file: requires false (line 7), ensures True (line 8), assume in spec (line 22)
        let py_v2: Vec<&VerifyLintFinding> = ver002
            .iter()
            .copied()
            .filter(|f| f.path == "src/escapes.py")
            .collect();
        assert_eq!(py_v2.len(), 3, "unexpected py VER002 findings: {py_v2:?}");
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 7 && f.message.contains("requires false"))
        );
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 8 && f.message.contains("ensures True"))
        );
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 22 && f.message.contains("assume"))
        );

        // Sidecar file: BadAssume (line 14), BadVerifyFalse (line 17), BadVerifyCommaFalse (line 21),
        // BadAxiom (line 25), EmptyReasonNotAllowed (line 38).
        // Benign (comments/strings/assumed_at) and AllowedAssume (with reason) must NOT fire!
        let sc_v2: Vec<&VerifyLintFinding> = ver002
            .iter()
            .copied()
            .filter(|f| f.path == "src/escapes.verify.dfy")
            .collect();
        assert_eq!(
            sc_v2.len(),
            5,
            "unexpected sidecar VER002 findings: {sc_v2:?}"
        );
        assert!(
            sc_v2
                .iter()
                .any(|f| f.line == 14 && f.message.contains("assume"))
        );
        assert!(
            sc_v2
                .iter()
                .any(|f| f.line == 17 && f.message.contains("{:verify false}"))
        );
        assert!(
            sc_v2
                .iter()
                .any(|f| f.line == 21 && f.message.contains("{:verify false}"))
        );
        assert!(
            sc_v2
                .iter()
                .any(|f| f.line == 25 && f.message.contains("{:axiom}"))
        );
        assert!(
            sc_v2
                .iter()
                .any(|f| f.line == 38 && f.message.contains("assume"))
        );
        assert!(!sc_v2.iter().any(|f| f.line == 31));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn ver003_catches_unused_ghost_helpers_while_allowing_used_and_lemmas() {
        let dir = write_temp_workspace(
            "ver003",
            &[
                (
                    "src/helpers.py",
                    r#"
# @ verify
# @ ensures UsedInPy(result)
def inc(x: int) -> int:
    return x + 1
"#,
                ),
                (
                    "src/helpers.verify.dfy",
                    r#"predicate UsedInPy(n: int) {
  n == n
}

ghost function UsedByLemma(n: int): int {
  n + 1
}

predicate UnusedGhostPred(n: int) {
  n >= 0
}

ghost function UnusedGhostFn(n: int): int {
  n * 2
}

lemma StandaloneProof(n: int)
  ensures UsedByLemma(n) == n + 1
{}
"#,
                ),
            ],
        );

        let py_files = vec![dir.join("src/helpers.py")];
        let findings = lint_workspace_or_targets(&dir, &py_files, &[], false);
        let ver003: Vec<&VerifyLintFinding> =
            findings.iter().filter(|f| f.code == "VER003").collect();

        assert_eq!(
            ver003.len(),
            2,
            "expected 2 VER003 findings, got: {ver003:?}"
        );
        assert!(ver003.iter().all(|f| f.severity == LintSeverity::Warning));
        assert!(ver003.iter().any(|f| {
            f.line == 9
                && f.message == "unused ghost helper 'UnusedGhostPred' in sidecar (not referenced by specs or lemmas)"
        }));
        assert!(ver003.iter().any(|f| {
            f.line == 13
                && f.message == "unused ghost helper 'UnusedGhostFn' in sidecar (not referenced by specs or lemmas)"
        }));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn ver002_catches_multiline_attributes_parenthesized_vacuous_and_assume_pure_ensures_false() {
        let dir = write_temp_workspace(
            "ver002_v028",
            &[
                (
                    "src/contracts.py",
                    r#"
# @ verify
# @ requires (false)
# @ ensures ((True))
def paren_vacuous(x: int) -> int:
    return x

# @ verify
# @ requires (false) || x > 0
# @ ensures (true) && result >= 0
def non_vacuous_parens(x: int) -> int:
    return x

# @ assume_pure
# @ ensures false
def bad_axiom_1(x: int) -> int:
    return x

# @ assume_pure
# @ ensures False
def bad_axiom_2(x: int) -> int:
    return x

# @ assume_pure
# @ ensures (false)
def bad_axiom_3(x: int) -> int:
    return x

# @ spec function {:
# @   axiom
# @ } SpecMultilineAxiom(x: int): int
"#,
                ),
                (
                    "src/contracts.verify.dfy",
                    r#"function {:
axiom} MultiAxiom1(x: int): int

lemma {:
  verify
  false
} MultiVerifyFalse(x: int)
  ensures x == 0
{}

/* {:
axiom} in block comment */
predicate Clean(x: int) { x >= 0 }
"#,
                ),
            ],
        );

        let py_files = vec![dir.join("src/contracts.py")];
        let findings = lint_workspace_or_targets(&dir, &py_files, &[], false);
        let ver002: Vec<&VerifyLintFinding> =
            findings.iter().filter(|f| f.code == "VER002").collect();

        let py_v2: Vec<&VerifyLintFinding> = ver002
            .iter()
            .copied()
            .filter(|f| f.path == "src/contracts.py")
            .collect();
        assert_eq!(py_v2.len(), 6, "unexpected py VER002 findings: {py_v2:?}");
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 3 && f.message.contains("requires (false)"))
        );
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 4 && f.message.contains("ensures ((True))"))
        );
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 15 && f.message.contains("assume_pure"))
        );
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 20 && f.message.contains("assume_pure"))
        );
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 25 && f.message.contains("assume_pure"))
        );
        assert!(
            py_v2
                .iter()
                .any(|f| f.line == 29 && f.message.contains("{:axiom}"))
        );

        let sc_v2: Vec<&VerifyLintFinding> = ver002
            .iter()
            .copied()
            .filter(|f| f.path == "src/contracts.verify.dfy")
            .collect();
        assert_eq!(
            sc_v2.len(),
            2,
            "unexpected sidecar VER002 findings: {sc_v2:?}"
        );
        assert!(
            sc_v2
                .iter()
                .any(|f| f.line == 1 && f.message.contains("{:axiom}"))
        );
        assert!(
            sc_v2
                .iter()
                .any(|f| f.line == 4 && f.message.contains("{:verify false}"))
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn ver003_catches_mutually_referencing_unreachable_helpers_via_reachability() {
        let dir = write_temp_workspace(
            "ver003_graph",
            &[
                (
                    "src/graph.py",
                    r#"
# @ verify
# @ ensures LiveFromPy(result)
def inc(x: int) -> int:
    return x + 1
"#,
                ),
                (
                    "src/graph.verify.dfy",
                    r#"predicate LiveFromPy(n: int) {
  LiveTransitive(n)
}

predicate LiveTransitive(n: int) {
  n == n
}

ghost function LiveByLemma(n: int): int {
  LiveByLemmaSub(n)
}

ghost function LiveByLemmaSub(n: int): int {
  n + 1
}

lemma Proof(n: int)
  ensures LiveByLemma(n) == n + 1
{}

predicate MutualA(n: int) {
  MutualB(n)
}

predicate MutualB(n: int) {
  MutualA(n)
}

ghost function SelfRecDead(n: int): int {
  if n <= 0 then 0 else SelfRecDead(n - 1)
}
"#,
                ),
            ],
        );

        let py_files = vec![dir.join("src/graph.py")];
        let findings = lint_workspace_or_targets(&dir, &py_files, &[], false);
        let ver003: Vec<&VerifyLintFinding> =
            findings.iter().filter(|f| f.code == "VER003").collect();

        assert_eq!(
            ver003.len(),
            3,
            "expected 3 unreachable helpers, got: {ver003:?}"
        );
        assert!(ver003.iter().any(|f| f.message.contains("'MutualA'")));
        assert!(ver003.iter().any(|f| f.message.contains("'MutualB'")));
        assert!(ver003.iter().any(|f| f.message.contains("'SelfRecDead'")));
        assert!(!ver003.iter().any(|f| f.message.contains("'Live")));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn changed_mode_runs_ver001_on_changed_sidecars() {
        let dir = write_temp_workspace(
            "ver001_changed",
            &[
                ("src/orphan.verify.dfy", "predicate P(x: int) { x > 0 }\n"),
                ("src/stale.py", "def f(x: int) -> int:\n    return x\n"),
                ("src/stale.verify.dfy", "predicate Q(x: int) { x > 0 }\n"),
            ],
        );

        let changed_sidecars = vec![
            dir.join("src/orphan.verify.dfy"),
            dir.join("src/stale.verify.dfy"),
        ];
        let findings =
            lint_workspace_or_targets_with_sidecars(&dir, &[], &[], true, &changed_sidecars);
        let ver001: Vec<&VerifyLintFinding> =
            findings.iter().filter(|f| f.code == "VER001").collect();
        assert_eq!(
            ver001.len(),
            2,
            "expected 2 VER001 findings in --changed mode, got: {ver001:?}"
        );
        assert!(ver001.iter().any(|f| f.path == "src/orphan.verify.dfy"));
        assert!(ver001.iter().any(|f| f.path == "src/stale.verify.dfy"));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
