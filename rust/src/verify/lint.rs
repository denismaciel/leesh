//! Verification meta-linter (`VER001`–`VER003`) and typed sidecar stub formatter.

use crate::verify::emit_dafny;
use crate::verify::lower;
use crate::verify::spec::{DirectiveKind, parse_raw_directives};
use crate::verify::{discover_verify_roots, resolve_input_path, should_skip_dir};
use std::collections::BTreeSet;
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
    let mut findings: Vec<VerifyLintFinding> = Vec::new();
    let canon_root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());

    // 1. Collect `.verify.dfy` sidecars for VER001.
    let mut ver001_sidecars: BTreeSet<PathBuf> = BTreeSet::new();
    let mut explicit_sidecars: BTreeSet<PathBuf> = BTreeSet::new();

    if explicit_paths.is_empty() && !changed_only {
        for sr in discover_verify_roots(&canon_root) {
            for sc in walk_sidecar_files(&sr) {
                ver001_sidecars.insert(sc);
            }
        }
    } else {
        for raw in explicit_paths {
            let Ok(canon) = resolve_input_path(raw, &canon_root) else {
                continue;
            };
            if canon.is_dir() {
                for sc in walk_sidecar_files(&canon) {
                    ver001_sidecars.insert(sc);
                }
            } else if canon.is_file() && is_sidecar_file(&canon) {
                ver001_sidecars.insert(canon.clone());
                explicit_sidecars.insert(canon);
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
fn strip_dafny_comments_and_strings(lines: &[&str]) -> Vec<String> {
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

/// Detect word-boundary `assume` followed by whitespace, `{`, `(`, or end-of-line.
/// Does NOT match `assume_pure`, `assumed_at`, `obj.assume`, etc.
fn contains_raw_assume(stripped: &str) -> bool {
    let bytes = stripped.as_bytes();
    let needle = b"assume";
    let mut i = 0;
    while i + needle.len() <= bytes.len() {
        if &bytes[i..i + needle.len()] == needle {
            let prev_ok = i == 0 || (!is_ident_byte(bytes[i - 1]) && bytes[i - 1] != b'.');
            let after_idx = i + needle.len();
            let next_ok = if after_idx >= bytes.len() {
                true
            } else {
                let next = bytes[after_idx];
                next.is_ascii_whitespace() || next == b'{' || next == b'('
            };
            if prev_ok && next_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Detect `{:verify false}` or `{:verify, false}` (with flexible internal whitespace).
fn contains_verify_false_attr(stripped: &str) -> bool {
    let bytes = stripped.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if stripped[j..].starts_with(":verify") {
                j += ":verify".len();
                let mut sep = false;
                while j < bytes.len() && (bytes[j].is_ascii_whitespace() || bytes[j] == b',') {
                    sep = true;
                    j += 1;
                }
                if sep && stripped[j..].starts_with("false") {
                    j += "false".len();
                    let after_ok = j < bytes.len()
                        && !is_ident_byte(bytes[j])
                        && stripped[j..].trim_start().starts_with('}');
                    if after_ok {
                        return true;
                    }
                }
            }
        }
        i += 1;
    }
    false
}

/// Detect `{:axiom}` (with flexible internal whitespace).
fn contains_axiom_attr(stripped: &str) -> bool {
    let bytes = stripped.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if stripped[j..].starts_with(":axiom") {
                j += ":axiom".len();
                let after = stripped[j..].trim_start();
                if after.starts_with('}')
                    || after.starts_with(',')
                    || (j < bytes.len() && bytes[j].is_ascii_whitespace())
                {
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

fn check_stripped_line_ver002(
    rel_path: &str,
    raw_lines: &[&str],
    line_no: usize,
    stripped: &str,
    check_assume: bool,
    check_axiom: bool,
    findings: &mut Vec<VerifyLintFinding>,
) {
    if is_escape_allowed(raw_lines, line_no) {
        return;
    }
    if check_assume && contains_raw_assume(stripped) {
        findings.push(VerifyLintFinding {
            code: "VER002",
            severity: LintSeverity::Error,
            path: rel_path.to_string(),
            line: line_no,
            message: "forbidden proof escape: raw `assume` statement bypasses verification (use `// leesh:allow-proof-escape: <reason>` to justify)".to_string(),
        });
    }
    if contains_verify_false_attr(stripped) {
        findings.push(VerifyLintFinding {
            code: "VER002",
            severity: LintSeverity::Error,
            path: rel_path.to_string(),
            line: line_no,
            message: "forbidden proof escape: `{:verify false}` disables verification (use `// leesh:allow-proof-escape: <reason>` to justify)".to_string(),
        });
    }
    if check_axiom && contains_axiom_attr(stripped) {
        findings.push(VerifyLintFinding {
            code: "VER002",
            severity: LintSeverity::Error,
            path: rel_path.to_string(),
            line: line_no,
            message: "forbidden proof escape: `{:axiom}` introduces an unverified assumption (use `// leesh:allow-proof-escape: <reason>` to justify)".to_string(),
        });
    }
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

    for (idx, stripped) in stripped_lines.iter().enumerate() {
        check_stripped_line_ver002(&rel, &raw_lines, idx + 1, stripped, true, true, findings);
    }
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

fn check_py_ver002(canon_root: &Path, py_path: &Path, findings: &mut Vec<VerifyLintFinding>) {
    let Ok(source) = std::fs::read_to_string(py_path) else {
        return;
    };
    let rel = rel_display(py_path, canon_root);
    let raw_lines: Vec<&str> = source.lines().collect();

    if let Ok(directives) = parse_raw_directives(&source) {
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
            for (&line_no, stripped) in payload_line_nos.iter().zip(stripped_lines.iter()) {
                check_stripped_line_ver002(
                    &rel,
                    &raw_lines,
                    line_no,
                    stripped,
                    check_assume,
                    check_axiom,
                    findings,
                );
            }

            // Check trivially vacuous `requires false` / `ensures true`.
            if matches!(d.kind, DirectiveKind::Requires | DirectiveKind::Ensures) {
                let joined = stripped_lines.join(" ");
                let normalized = joined.trim().trim_end_matches(';').trim();
                let escape_allowed = is_escape_allowed(&raw_lines, d.start_line)
                    || (d.end_line != d.start_line && is_escape_allowed(&raw_lines, d.end_line));
                if !escape_allowed {
                    if d.kind == DirectiveKind::Requires
                        && (normalized == "false" || normalized == "False")
                    {
                        findings.push(VerifyLintFinding {
                            code: "VER002",
                            severity: LintSeverity::Error,
                            path: rel.clone(),
                            line: d.start_line,
                            message: format!(
                                "vacuous contract: `# @ requires {normalized}` makes every postcondition trivially true"
                            ),
                        });
                    } else if d.kind == DirectiveKind::Ensures
                        && (normalized == "true" || normalized == "True")
                    {
                        findings.push(VerifyLintFinding {
                            code: "VER002",
                            severity: LintSeverity::Error,
                            path: rel.clone(),
                            line: d.start_line,
                            message: format!(
                                "vacuous contract: `# @ ensures {normalized}` asserts nothing"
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
            if let Some(p) = payload {
                line_nos.push(idx + 1);
                payloads.push(p);
            }
        }
        let stripped_lines = strip_dafny_comments_and_strings(&payloads);
        for (&line_no, stripped) in line_nos.iter().zip(stripped_lines.iter()) {
            let is_assume_pure_line = stripped.trim() == "assume_pure";
            if !is_assume_pure_line {
                check_stripped_line_ver002(
                    &rel, &raw_lines, line_no, stripped, true, true, findings,
                );
            }
        }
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

    // Find all top-level `[ghost] predicate <Name>` and `[ghost] function <Name>` declarations.
    let mut decls: Vec<(usize, String)> = Vec::new();
    let mut brace_depth: i32 = 0;
    for (idx, stripped) in sidecar_stripped.iter().enumerate() {
        if brace_depth == 0
            && let Some(name) = extract_top_level_helper_name(stripped)
        {
            decls.push((idx + 1, name));
        }
        for b in stripped.bytes() {
            if b == b'{' {
                brace_depth += 1;
            } else if b == b'}' {
                brace_depth = (brace_depth - 1).max(0);
            }
        }
    }

    if decls.is_empty() {
        return;
    }

    // Extract stripped directive lines from the paired `.py` file.
    let py_directive_raw: Vec<&str> = py_src.lines().filter_map(strip_directive_prefix).collect();
    let py_directive_stripped = strip_dafny_comments_and_strings(&py_directive_raw);

    let rel_sidecar = rel_display(sidecar_path, canon_root);
    for (decl_line, name) in decls {
        let used_in_py = py_directive_stripped
            .iter()
            .any(|line| contains_word_ident(line, &name));
        let used_elsewhere_in_sidecar = sidecar_stripped
            .iter()
            .enumerate()
            .any(|(idx, line)| idx + 1 != decl_line && contains_word_ident(line, &name));

        if !used_in_py && !used_elsewhere_in_sidecar {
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
}
