//! Parser and AST attachment for `#@` specification comments.
//!
//! Supported directives:
//! - `#@ verify`
//! - `#@ requires <expr>`
//! - `#@ ensures <expr>`
//! - `#@ invariant <expr>`
//! - `#@ decreases <expr>`
//! - `#@ assert <expr>`
//! - `#@ spec <dafny_decl>`
//! - `#@ assume_pure`
//!
//! Multi-line continuations: a `#@` line immediately following a directive at the
//! same indentation continues that directive if it does not start a new directive
//! keyword (or is indented by 2+ spaces after `#@`, e.g., `#@   ensures ...` inside `#@ spec`).

use ruff_python_ast as py;
use ruff_text_size::Ranged;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirectiveKind {
    Verify,
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Assert,
    Spec,
    AssumePure,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RawDirective {
    pub start_line: usize,
    pub end_line: usize,
    pub indent: usize,
    pub kind: DirectiveKind,
    pub text: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FnSpec {
    pub verify: bool,
    pub assume_pure: bool,
    pub requires: Vec<String>,
    pub requires_lines: Vec<usize>,
    pub ensures: Vec<String>,
    pub ensures_lines: Vec<usize>,
    pub decreases: Vec<String>,
    pub decreases_lines: Vec<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlineSpecKind {
    Assert,
    Invariant,
    Decreases,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineSpec {
    pub line: usize,
    pub end_line: usize,
    pub kind: InlineSpecKind,
    pub text: String,
}

#[derive(Debug, Clone, Default)]
pub struct FileSpecs {
    pub module_specs: Vec<String>,
    pub module_spec_lines: Vec<usize>,
    /// Keyed by 1-based line number of the `def` keyword.
    pub fn_specs: HashMap<usize, FnSpec>,
    pub inline_specs: Vec<InlineSpec>,
}

impl FileSpecs {
    pub fn has_any_verify_marker(&self) -> bool {
        self.fn_specs.values().any(|s| s.verify)
    }
}

/// Maps byte offsets in source text to 1-based line numbers.
#[derive(Debug, Clone)]
pub struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    pub fn new(source: &str) -> Self {
        let mut line_starts = vec![0];
        for (i, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        Self { line_starts }
    }

    pub fn line_of(&self, offset: usize) -> usize {
        self.line_starts.partition_point(|&start| start <= offset)
    }
}

fn parse_directive_head(after_at: &str, can_continue_prev: bool) -> Option<(DirectiveKind, &str)> {
    // Only treat as a new directive when there are 0 or 1 spaces after `#@` / `# @`
    // if we could continue a previous directive (2+ spaces indicates an indented
    // continuation, e.g., `ensures` inside `#@ spec`). When not continuing a prior
    // directive, allow extra spaces before `verify` / other keywords cleanly.
    let leading_spaces = after_at.bytes().take_while(|&b| b == b' ').count();
    if leading_spaces > 1 && can_continue_prev {
        return None;
    }
    let rest = &after_at[leading_spaces..];
    let kw_len = rest
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    let kw = &rest[..kw_len];
    let tail = &rest[kw_len..];
    if !tail.is_empty() && !tail.starts_with(char::is_whitespace) {
        return None;
    }
    let kind = match kw {
        "verify" => DirectiveKind::Verify,
        "requires" => DirectiveKind::Requires,
        "ensures" => DirectiveKind::Ensures,
        "invariant" => DirectiveKind::Invariant,
        "decreases" => DirectiveKind::Decreases,
        "assert" => DirectiveKind::Assert,
        "spec" => DirectiveKind::Spec,
        "assume_pure" => DirectiveKind::AssumePure,
        _ => return None,
    };
    Some((kind, tail.trim_start_matches(' ')))
}

pub(crate) fn brace_delta(text: &str) -> i32 {
    let mut delta = 0i32;
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            break;
        }
        if bytes[i] == b'"' {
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
        if bytes[i] == b'{' {
            delta += 1;
        } else if bytes[i] == b'}' {
            delta -= 1;
        }
        i += 1;
    }
    delta
}

/// Return the set of 1-based line numbers containing actual Python comment tokens.
/// Returns `None` if Python parsing fails (caller falls back to raw line scanning).
fn python_comment_lines(source: &str) -> Option<HashSet<usize>> {
    let parsed = ruff_python_parser::parse_module(source).ok()?;
    let line_index = LineIndex::new(source);
    let mut lines = HashSet::new();
    for tok in parsed.tokens() {
        if tok.kind() == py::token::TokenKind::Comment {
            lines.insert(line_index.line_of(tok.range().start().to_usize()));
        }
    }
    Some(lines)
}

/// Fast check for whether `source` contains any real Python comment line starting a known
/// `#@` / `# @` verification directive (`verify`, `requires`, `ensures`, `invariant`,
/// `decreases`, `assert`, `spec`, `assume_pure`). Ignores string literals and commented-out
/// decorators like `# @dataclass`.
pub fn file_has_any_known_directive(source: &str) -> bool {
    if !source.contains("#@") && !source.contains("# @") {
        return false;
    }
    let comment_lines = python_comment_lines(source);
    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx + 1;
        if let Some(ref comments) = comment_lines
            && !comments.contains(&line_no)
        {
            continue;
        }
        let trimmed = raw_line.trim_start();
        let after_at = if let Some(rest) = trimmed.strip_prefix("#@") {
            rest
        } else if let Some(rest) = trimmed.strip_prefix("# @") {
            rest
        } else {
            continue;
        };
        if parse_directive_head(after_at, false).is_some() {
            return true;
        }
    }
    false
}

/// Extract raw `#@` (or Ruff-formatted `# @`) directives from Python source text.
pub fn parse_raw_directives(source: &str) -> Result<Vec<RawDirective>, String> {
    let comment_lines = python_comment_lines(source);
    let mut directives: Vec<RawDirective> = Vec::new();
    let mut open_braces = 0i32;
    let mut last_comment_line: Option<usize> = None;
    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx + 1;
        if let Some(ref comments) = comment_lines
            && !comments.contains(&line_no)
        {
            continue;
        }
        let trimmed = raw_line.trim_start();
        let (after_at, is_spaced_prefix) = if let Some(rest) = trimmed.strip_prefix("#@") {
            (rest, false)
        } else if let Some(rest) = trimmed.strip_prefix("# @") {
            (rest, true)
        } else {
            continue;
        };
        let indent = raw_line.len() - trimmed.len();

        // While inside an open `{ ... }` block of a `#@ assert` or `#@ spec` directive
        // at the same indentation, always treat the next contiguous `#@` / `# @` line as a
        // continuation (even if it starts with `assert` / `invariant` / `}` after 1 space).
        let force_brace_cont = open_braces > 0
            && directives.last().is_some_and(|prev| {
                prev.end_line + 1 == line_no
                    && prev.indent == indent
                    && matches!(prev.kind, DirectiveKind::Assert | DirectiveKind::Spec)
            });

        // Allow `#@ // comment` / `# @ // comment` cleanly inside or adjacent to directive blocks.
        if !force_brace_cont && after_at.trim_start().starts_with("//") {
            last_comment_line = Some(line_no);
            continue;
        }

        let can_continue_prev = directives.last().is_some_and(|prev| {
            (prev.end_line + 1 == line_no || last_comment_line.is_some_and(|cl| cl + 1 == line_no))
                && prev.indent == indent
                && !matches!(prev.kind, DirectiveKind::Verify | DirectiveKind::AssumePure)
        });

        if !force_brace_cont
            && let Some((kind, tail)) = parse_directive_head(after_at, can_continue_prev)
        {
            let text = tail.trim_end().to_string();
            match kind {
                DirectiveKind::Verify | DirectiveKind::AssumePure => {
                    if !text.is_empty() {
                        return Err(format!(
                            "line {line_no}: `#@ {kind:?}` does not take arguments: `{text}`"
                        ));
                    }
                }
                DirectiveKind::Requires
                | DirectiveKind::Ensures
                | DirectiveKind::Invariant
                | DirectiveKind::Decreases
                | DirectiveKind::Assert => {
                    // May be empty on first line if continued on next `#@` line.
                }
                DirectiveKind::Spec => {}
            }
            open_braces = brace_delta(&text).max(0);
            last_comment_line = None;
            directives.push(RawDirective {
                start_line: line_no,
                end_line: line_no,
                indent,
                kind,
                text,
            });
        } else if can_continue_prev && let Some(prev) = directives.last_mut() {
            let cont = after_at.strip_prefix(' ').unwrap_or(after_at).trim_end();
            if !prev.text.is_empty() {
                prev.text.push('\n');
            }
            prev.text.push_str(cont);
            prev.end_line = line_no;
            last_comment_line = None;
            open_braces = (open_braces + brace_delta(cont)).max(0);
        } else if is_spaced_prefix
            && !after_at.is_empty()
            && !after_at.starts_with(char::is_whitespace)
        {
            // Ignore commented-out Python decorators like `# @dataclass` or `# @pytest.mark.skip`
            // that are neither a known directive keyword nor a continuation.
            continue;
        } else {
            return Err(format!(
                "line {line_no}: unknown or misplaced `#@` directive: `{trimmed}`"
            ));
        }
    }

    for d in &directives {
        if matches!(
            d.kind,
            DirectiveKind::Requires
                | DirectiveKind::Ensures
                | DirectiveKind::Invariant
                | DirectiveKind::Decreases
                | DirectiveKind::Assert
                | DirectiveKind::Spec
        ) && d.text.trim().is_empty()
        {
            return Err(format!("line {}: empty `#@` directive", d.start_line));
        }
    }

    Ok(directives)
}

/// Extract `#@` specs from `source` and attach function-level specs to `def` nodes in `body`.
pub fn extract_file_specs(
    source: &str,
    body: &[py::Stmt],
    line_index: &LineIndex,
) -> Result<FileSpecs, String> {
    let directives = parse_raw_directives(source)?;
    let lines: Vec<&str> = source.lines().collect();
    let mut specs = FileSpecs::default();
    let mut consumed: HashSet<usize> = HashSet::new();

    // 1. Collect module-level `#@ spec` declarations.
    for (idx, d) in directives.iter().enumerate() {
        if d.kind == DirectiveKind::Spec {
            specs.module_specs.push(d.text.clone());
            specs.module_spec_lines.push(d.start_line);
            consumed.insert(idx);
        }
    }

    // 2. Collect all FunctionDef nodes (top-level and class methods).
    let mut funcs: Vec<&py::StmtFunctionDef> = Vec::new();
    for stmt in body {
        match stmt {
            py::Stmt::FunctionDef(f) => funcs.push(f),
            py::Stmt::ClassDef(c) => {
                for member in &c.body {
                    if let py::Stmt::FunctionDef(m) = member {
                        funcs.push(m);
                    }
                }
            }
            _ => {}
        }
    }

    // 3. Attach preceding `#@` blocks and top-of-body `#@` blocks to each `def`.
    for f in &funcs {
        let def_line = line_index.line_of(f.name.range().start().to_usize());
        let first_dec_line = f
            .decorator_list
            .first()
            .map(|d| line_index.line_of(d.range().start().to_usize()))
            .unwrap_or(def_line);

        let mut fn_spec = FnSpec::default();
        let mut attached_any = false;

        // Walk backward from `def_line - 1` through contiguous `#@` directives,
        // decorators on this `def`, and plain `#` comments (stopping at blank lines or code).
        let mut preceding_indices = Vec::new();
        let mut cursor = def_line.saturating_sub(1);
        while cursor >= 1 {
            let line_text = lines.get(cursor - 1).copied().unwrap_or("");
            let trimmed = line_text.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some((idx, d)) = directives
                .iter()
                .enumerate()
                .find(|(i, d)| !consumed.contains(i) && d.end_line == cursor)
            {
                if is_fn_header_directive(d.kind) {
                    preceding_indices.push(idx);
                    cursor = d.start_line.saturating_sub(1);
                    continue;
                } else {
                    break;
                }
            }
            // Allow plain comments (not `#@`), `#@ // ...`, `#@ spec` lines already consumed,
            // or decorator lines belonging to this `def` (between `first_dec_line` and `def_line`).
            if trimmed.starts_with('#') || cursor >= first_dec_line {
                cursor = cursor.saturating_sub(1);
                continue;
            }
            break;
        }
        preceding_indices.reverse();
        for idx in preceding_indices {
            apply_fn_directive(&mut fn_spec, &directives[idx]);
            consumed.insert(idx);
            attached_any = true;
        }

        // Also check top of `def` body (after optional docstring, before first executable stmt).
        let first_exec_stmt = f.body.iter().find(|s| !is_docstring_stmt(s));
        let first_is_loop = matches!(first_exec_stmt, Some(py::Stmt::For(_) | py::Stmt::While(_)));
        let body_start_line = def_line + 1;
        let body_limit_line = first_exec_stmt
            .map(|s| line_index.line_of(s.range().start().to_usize()))
            .unwrap_or_else(|| line_index.line_of(f.range().end().to_usize()) + 1);
        for (idx, d) in directives.iter().enumerate() {
            if consumed.contains(&idx) {
                continue;
            }
            if d.start_line >= body_start_line
                && d.end_line < body_limit_line
                && is_fn_header_directive(d.kind)
            {
                // If the very first executable statement is a loop, leave body-top
                // `#@ decreases` as an inline loop directive rather than a function clause.
                if first_is_loop && d.kind == DirectiveKind::Decreases {
                    continue;
                }
                apply_fn_directive(&mut fn_spec, d);
                consumed.insert(idx);
                attached_any = true;
            }
        }

        if attached_any {
            specs.fn_specs.insert(def_line, fn_spec);
        }
    }

    // 4. Remaining inline directives (`assert`, `invariant`, `decreases`).
    for (idx, d) in directives.iter().enumerate() {
        if consumed.contains(&idx) {
            continue;
        }
        match d.kind {
            DirectiveKind::Assert => {
                specs.inline_specs.push(InlineSpec {
                    line: d.start_line,
                    end_line: d.end_line,
                    kind: InlineSpecKind::Assert,
                    text: d.text.clone(),
                });
            }
            DirectiveKind::Invariant => {
                specs.inline_specs.push(InlineSpec {
                    line: d.start_line,
                    end_line: d.end_line,
                    kind: InlineSpecKind::Invariant,
                    text: d.text.clone(),
                });
            }
            DirectiveKind::Decreases => {
                specs.inline_specs.push(InlineSpec {
                    line: d.start_line,
                    end_line: d.end_line,
                    kind: InlineSpecKind::Decreases,
                    text: d.text.clone(),
                });
            }
            DirectiveKind::Verify
            | DirectiveKind::Requires
            | DirectiveKind::Ensures
            | DirectiveKind::AssumePure => {
                return Err(format!(
                    "line {}: `#@` function specification directive is not attached to any `def`",
                    d.start_line
                ));
            }
            DirectiveKind::Spec => unreachable!(),
        }
    }

    Ok(specs)
}

fn is_fn_header_directive(kind: DirectiveKind) -> bool {
    matches!(
        kind,
        DirectiveKind::Verify
            | DirectiveKind::AssumePure
            | DirectiveKind::Requires
            | DirectiveKind::Ensures
            | DirectiveKind::Decreases
    )
}

fn apply_fn_directive(spec: &mut FnSpec, d: &RawDirective) {
    match d.kind {
        DirectiveKind::Verify => spec.verify = true,
        DirectiveKind::AssumePure => spec.assume_pure = true,
        DirectiveKind::Requires => {
            spec.requires.push(d.text.clone());
            spec.requires_lines.push(d.start_line);
        }
        DirectiveKind::Ensures => {
            spec.ensures.push(d.text.clone());
            spec.ensures_lines.push(d.start_line);
        }
        DirectiveKind::Decreases => {
            spec.decreases.push(d.text.clone());
            spec.decreases_lines.push(d.start_line);
        }
        _ => {}
    }
}

pub fn is_docstring_stmt(stmt: &py::Stmt) -> bool {
    matches!(
        stmt,
        py::Stmt::Expr(py::StmtExpr { value, .. }) if matches!(value.as_ref(), py::Expr::StringLiteral(_))
    )
}

/// Rewrite standalone identifier `self` to `this` inside `#@` method specs
/// (e.g. `self.foo` -> `this.foo`, `self == x` -> `this == x`), without touching
/// `myself`, `self_id`, `obj.self`, string literals, or `//` comments.
pub fn rewrite_self_to_this(text: &str) -> String {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0;
    let mut prev_non_ws: Option<u8> = None;

    while i < len {
        let b = bytes[i];
        // Line comment: copy through end of line untouched.
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            let start = i;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&text[start..i]);
            continue;
        }
        // String literal: copy through closing quote untouched.
        if b == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push_str(&text[start..i]);
            prev_non_ws = Some(b'"');
            continue;
        }
        // Identifier token
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &text[start..i];
            if ident == "self" && prev_non_ws != Some(b'.') {
                out.push_str("this");
            } else {
                out.push_str(ident);
            }
            prev_non_ws = Some(b'a');
            continue;
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        if !ch.is_whitespace() {
            prev_non_ws = Some(b);
        }
        i += ch.len_utf8();
    }

    out
}

/// Auto-insert `ghost ` before `predicate ` / `function ` at the start of a `#@ spec`
/// declaration when `ghost ` is not already present (preventing Dafny 4 non-ghost
/// quantifier errors while keeping pure spec helpers valid in all specs/lemmas).
pub fn normalize_spec_decl_ghost(spec: &str) -> String {
    let mut out = String::with_capacity(spec.len() + 6);
    let mut patched = false;
    for (idx, line) in spec.lines().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        if !patched {
            let trimmed = line.trim_start();
            if !trimmed.is_empty() && !trimmed.starts_with("//") {
                patched = true;
                if trimmed.starts_with("predicate ") || trimmed.starts_with("function ") {
                    let indent = &line[..line.len() - trimmed.len()];
                    out.push_str(indent);
                    out.push_str("ghost ");
                    out.push_str(trimmed);
                    continue;
                }
            }
        }
        out.push_str(line);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_ruff_spaced_directives_and_continuations() {
        let src = r#"
# @dataclass
# @pytest.mark.skip
# @ spec predicate Positive(x: int) {
# @   x > 0
# @ }

# @ // header comment
# @ verify
# @ requires x > 0
# @   and y > 0
# @ ensures result >= x
def add_pos(x: int, y: int) -> int:
    # @ assert x > 0 by {
    # @   assert x >= 1;
    # @ }
    return x + y

# @  verify
def extra_space(z: int) -> int:
    return z

#@  verify
def extra_space_unspaced(z: int) -> int:
    return z
"#;
        let parsed = ruff_python_parser::parse_module(src).unwrap();
        let stmts: Vec<py::Stmt> = parsed.into_syntax().body.into_iter().collect();
        let line_index = LineIndex::new(src);
        let specs = extract_file_specs(src, &stmts, &line_index).unwrap();

        assert_eq!(specs.module_specs.len(), 1);
        assert_eq!(
            specs.module_specs[0],
            "predicate Positive(x: int) {\n  x > 0\n}"
        );
        assert!(specs.has_any_verify_marker());
        assert_eq!(specs.fn_specs.len(), 3);

        // Verify add_pos spec attached cleanly
        let add_fn = specs
            .fn_specs
            .values()
            .find(|s| !s.requires.is_empty())
            .expect("add_pos spec");
        assert!(add_fn.verify);
        assert_eq!(add_fn.requires, vec!["x > 0\n  and y > 0"]);
        assert_eq!(add_fn.ensures, vec!["result >= x"]);

        assert_eq!(specs.inline_specs.len(), 1);
        assert_eq!(specs.inline_specs[0].kind, InlineSpecKind::Assert);
        assert_eq!(
            specs.inline_specs[0].text,
            "x > 0 by {\n  assert x >= 1;\n}"
        );
    }

    #[test]
    fn rejects_unknown_ruff_spaced_directive() {
        let err = parse_raw_directives("# @ bogus foo\ndef f() -> int: return 1\n").unwrap_err();
        assert!(err.contains("unknown or misplaced"));
    }

    #[test]
    fn ignores_directives_inside_multiline_strings() {
        let src = r#"
DOC = '''
# @ verify
# @ requires false
'''
def f(x: int) -> int:
    return x
"#;
        assert!(!file_has_any_known_directive(src));
        assert!(parse_raw_directives(src).unwrap().is_empty());

        let real = "# @ requires x > 0\n\ndef f(x: int) -> int:\n    return x\n";
        assert!(file_has_any_known_directive(real));
        let parsed = ruff_python_parser::parse_module(real).unwrap();
        let stmts: Vec<py::Stmt> = parsed.into_syntax().body.into_iter().collect();
        let line_index = LineIndex::new(real);
        let err = extract_file_specs(real, &stmts, &line_index).unwrap_err();
        assert!(err.contains("not attached to any `def`"));
    }
}
