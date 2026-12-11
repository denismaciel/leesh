//! Parser and Pythonic pretty-printer for Dafny 4.11 `--extract-counterexample` output.

use crate::verify::ir::SourceLoc;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CounterexampleState {
    pub is_initial: bool,
    #[allow(dead_code)]
    pub dfy_line: Option<usize>,
    pub location: Option<String>, // mapped `py_path:line` or `dfy_line`
    pub bindings: Vec<String>,    // formatted Pythonic bindings like `limit = 39`, `ok = True`
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Counterexample {
    pub states: Vec<CounterexampleState>,
}

/// Transform raw Dafny `--extract-counterexample` output into clean diagnostics
/// where each `Related counterexample:` block is replaced by a concise Pythonic
/// `  Counterexample (best-effort):` section with source-mapped state locations.
/// Non-counterexample lines are passed through unchanged (caller still runs
/// `rewrite_dafny_diagnostics` on error/related lines, or calls this before/after).
pub fn format_counterexamples_in_output(
    raw_output: &str,
    source_map: &[Option<SourceLoc>],
) -> String {
    if raw_output.is_empty() {
        return String::new();
    }

    let had_trailing_newline = raw_output.ends_with('\n');
    let lines: Vec<&str> = raw_output.lines().collect();
    let mut out_lines: Vec<String> = Vec::with_capacity(lines.len());
    let mut i = 0;

    while i < lines.len() {
        if lines[i].trim() == "Related counterexample:" {
            i += 1;
            let mut block_lines: Vec<&str> = Vec::new();
            while i < lines.len() {
                let line = lines[i];
                if line.trim().is_empty() {
                    // Consume the single blank separator line terminating a Dafny counterexample block.
                    i += 1;
                    break;
                }
                if line.trim() == "Related counterexample:" {
                    break;
                }
                if !line.starts_with(' ') && !line.starts_with('\t') {
                    // Non-indented diagnostic line terminates the counterexample block.
                    break;
                }
                block_lines.push(line);
                i += 1;
            }

            let ce = parse_counterexample_block(&block_lines, source_map);
            render_counterexample(&ce, &mut out_lines);
        } else {
            out_lines.push(lines[i].to_string());
            i += 1;
        }
    }

    let mut out = out_lines.join("\n");
    if had_trailing_newline && (!out_lines.is_empty() || raw_output == "\n") {
        out.push('\n');
    }
    out
}

/// Return candidate calls for source-mapped Python assertion failures only.
/// The diagnostic formatter is deliberately lossy, so accept only complete
/// scalar inputs and never interpolate arbitrary model expressions.
pub(super) fn regression_calls(output: &str, source: &str, source_path: &str) -> Vec<String> {
    use ruff_python_ast::Stmt;
    use ruff_text_size::Ranged;

    let Ok(module) = ruff_python_parser::parse_module(source) else {
        return Vec::new();
    };
    let lines = super::spec::LineIndex::new(source);
    let diagnostics: Vec<_> = output.lines().collect();
    diagnostics
        .windows(3)
        .filter_map(|block| {
            let [diagnostic, "  Counterexample (best-effort):", inputs] = block else {
                return None;
            };
            let (line, _) = diagnostic
                .strip_prefix(source_path)?
                .strip_prefix(':')?
                .strip_suffix("]: Error: assertion might not hold")?
                .split_once(" [")?;
            let line = line.parse::<usize>().ok()?;
            let inputs = inputs.strip_prefix("    inputs: ")?;
            let function = module.syntax().body.iter().find_map(|stmt| {
                let Stmt::FunctionDef(f) = stmt else {
                    return None;
                };
                f.body
                    .iter()
                    .any(|s| {
                        matches!(s, Stmt::Assert(_))
                            && lines.line_of(s.range().start().to_usize()) == line
                    })
                    .then_some(f)
            })?;
            regression_call(source, function, inputs)
        })
        .collect()
}

fn regression_call(
    source: &str,
    f: &ruff_python_ast::StmtFunctionDef,
    inputs: &str,
) -> Option<String> {
    let name = f.name.as_str();
    let params = &f.parameters;
    if !name.starts_with("test_")
        || !is_plain_ident(name)
        || f.is_async
        || params.args.is_empty()
        || params.args.len() != params.len()
    {
        return None;
    }
    let suffix = if matches!(
        super::strategies::domains(source, f).ok()?,
        super::strategies::Domain::Given(_)
    ) {
        ".hypothesis.inner_test"
    } else {
        ""
    };
    let mut bindings = HashMap::new();
    for item in inputs.split(", ") {
        let (key, value) = item.split_once(" = ")?;
        if bindings.insert(key, value).is_some() {
            return None;
        }
    }
    let mut args = Vec::new();
    for p in &params.args {
        let arg = p.name().as_str();
        if !is_plain_ident(arg) {
            return None;
        }
        let raw = bindings.remove(super::ir::sanitize_ident(arg).as_str())?;
        let value = match p.annotation()?.as_name_expr()?.id.as_str() {
            "bool" if matches!(raw, "True" | "False") => raw.to_owned(),
            "int" => raw.parse::<i64>().ok()?.to_string(),
            _ => return None,
        };
        args.push(format!("{arg}={value}"));
    }
    bindings
        .is_empty()
        .then(|| format!("{name}{suffix}({})", args.join(", ")))
}

fn render_counterexample(ce: &Counterexample, out_lines: &mut Vec<String>) {
    if ce.states.is_empty() {
        return;
    }
    out_lines.push("  Counterexample (best-effort):".to_string());
    for state in &ce.states {
        let joined = state.bindings.join(", ");
        if state.is_initial {
            out_lines.push(format!("    inputs: {joined}"));
        } else if let Some(loc) = &state.location {
            out_lines.push(format!("    at {loc}: {joined}"));
        } else {
            out_lines.push(format!("    step: {joined}"));
        }
    }
}

struct RawState {
    is_initial: bool,
    dfy_line: Option<usize>,
    location: Option<String>,
    assumes: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum BindingKey {
    Assign(String),
    LenEq(String),
    Exact(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedBinding {
    key: BindingKey,
    text: String,
    is_internal_temp: bool,
}

fn parse_counterexample_block(
    block_lines: &[&str],
    source_map: &[Option<SourceLoc>],
) -> Counterexample {
    let mut raw_states: Vec<RawState> = Vec::new();
    let mut i = 0;

    while i < block_lines.len() {
        let trimmed = block_lines[i].trim();
        if trimmed.is_empty() || trimmed.starts_with("WARNING:") {
            i += 1;
            continue;
        }

        if let Some((is_initial, dfy_line, location)) = parse_state_header(trimmed, source_map) {
            raw_states.push(RawState {
                is_initial,
                dfy_line,
                location,
                assumes: Vec::new(),
            });
            i += 1;
            continue;
        }

        if trimmed.starts_with("assume ") || trimmed == "assume" {
            let mut stmt = trimmed.to_string();
            i += 1;
            while !stmt.ends_with(';') && i < block_lines.len() {
                let next_trimmed = block_lines[i].trim();
                if next_trimmed.is_empty()
                    || next_trimmed.starts_with("WARNING:")
                    || next_trimmed.starts_with("assume ")
                    || parse_state_header(next_trimmed, source_map).is_some()
                {
                    break;
                }
                stmt.push(' ');
                stmt.push_str(next_trimmed);
                i += 1;
            }
            if raw_states.is_empty() {
                raw_states.push(RawState {
                    is_initial: true,
                    dfy_line: None,
                    location: None,
                    assumes: Vec::new(),
                });
            }
            if let Some(current) = raw_states.last_mut() {
                current.assumes.push(stmt);
            }
            continue;
        }

        i += 1;
    }

    let mut last_seen: HashMap<BindingKey, String> = HashMap::new();
    let mut states: Vec<CounterexampleState> = Vec::new();

    for raw in raw_states {
        let mut parsed: Vec<ParsedBinding> = Vec::new();
        let mut seen_in_state: HashSet<String> = HashSet::new();
        for stmt in &raw.assumes {
            for binding in parse_assume_stmt(stmt) {
                if seen_in_state.insert(binding.text.clone()) {
                    parsed.push(binding);
                }
            }
        }

        let has_non_temp = parsed.iter().any(|b| !b.is_internal_temp);
        if has_non_temp {
            parsed.retain(|b| !b.is_internal_temp);
        }

        let mut emitted: Vec<String> = Vec::new();
        for binding in parsed {
            if last_seen
                .get(&binding.key)
                .is_some_and(|prev| prev == &binding.text)
            {
                continue;
            }
            last_seen.insert(binding.key, binding.text.clone());
            emitted.push(binding.text);
        }

        if !emitted.is_empty() {
            states.push(CounterexampleState {
                is_initial: raw.is_initial,
                dfy_line: raw.dfy_line,
                location: raw.location,
                bindings: emitted,
            });
        }
    }

    Counterexample { states }
}

fn lookup_source_map(source_map: &[Option<SourceLoc>], dfy_line: usize) -> Option<String> {
    dfy_line
        .checked_sub(1)
        .and_then(|idx| source_map.get(idx))
        .and_then(|opt| opt.as_ref())
        .map(|loc| format!("{}:{}", loc.path, loc.line))
}

/// Parse a Dafny counterexample state header such as:
/// - `/tmp/ce_probe.dfy(5,11): initial state:`
/// - `<stdin>(19,25):`
/// - `probe.py:19 [/tmp/ce_probe.dfy.gen:19,25]:`
/// - `[/tmp/ce_probe.dfy.gen:19,25]: initial state:`
fn parse_state_header(
    trimmed: &str,
    source_map: &[Option<SourceLoc>],
) -> Option<(bool, Option<usize>, Option<String>)> {
    if trimmed.starts_with("assume ") || trimmed.starts_with("WARNING:") {
        return None;
    }

    let (loc_part, is_initial) = if let Some(prefix) = trimmed.strip_suffix(": initial state:") {
        (prefix.trim(), true)
    } else {
        let prefix = trimmed.strip_suffix(':')?;
        (prefix.trim(), false)
    };

    if loc_part.ends_with(')') {
        let open_paren = loc_part.rfind('(')?;
        let path_part = loc_part[..open_paren].trim();
        if path_part.is_empty() {
            return None;
        }
        let coords = &loc_part[open_paren + 1..loc_part.len() - 1];
        let (line_s, col_s) = coords.split_once(',')?;
        let dfy_line: usize = line_s.trim().parse().ok()?;
        let _dfy_col: usize = col_s.trim().parse().ok()?;
        let mapped = lookup_source_map(source_map, dfy_line);
        return Some((is_initial, Some(dfy_line), mapped));
    }

    if loc_part.ends_with(']') {
        let open_bracket = loc_part.rfind('[')?;
        let inner = &loc_part[open_bracket + 1..loc_part.len() - 1];
        let colon = inner.rfind(':')?;
        let coords = &inner[colon + 1..];
        let (line_s, col_s) = coords.split_once(',')?;
        let dfy_line: usize = line_s.trim().parse().ok()?;
        let _dfy_col: usize = col_s.trim().parse().ok()?;
        let py_prefix = loc_part[..open_bracket].trim();
        let mapped = lookup_source_map(source_map, dfy_line)
            .or_else(|| (!py_prefix.is_empty()).then(|| py_prefix.to_string()));
        return Some((is_initial, Some(dfy_line), mapped));
    }

    None
}

fn parse_assume_stmt(stmt: &str) -> Vec<ParsedBinding> {
    let trimmed = stmt.trim();
    let without_assume = trimmed
        .strip_prefix("assume")
        .map(str::trim_start)
        .unwrap_or(trimmed);
    let body = without_assume
        .strip_suffix(';')
        .unwrap_or(without_assume)
        .trim();
    if body.is_empty() {
        return Vec::new();
    }

    let mut bindings = Vec::new();
    for raw_conjunct in split_top_level_conjuncts(body) {
        if let Some(binding) = format_conjunct(raw_conjunct) {
            bindings.push(binding);
        }
    }
    bindings
}

fn format_conjunct(raw: &str) -> Option<ParsedBinding> {
    let conjunct = strip_outer_non_tuple_parens(raw.trim());
    if conjunct.is_empty() || conjunct == "true" || conjunct == "false" {
        return None;
    }

    if let Some((lhs_raw, op, rhs_raw)) = split_top_level_comparison(conjunct) {
        let lhs_raw = strip_outer_non_tuple_parens(lhs_raw.trim());
        let rhs_raw = strip_outer_non_tuple_parens(rhs_raw.trim());

        // Skip tautological/noisy discriminator equalities like `true == item.Item?`.
        if is_discriminator_expr(lhs_raw) || is_discriminator_expr(rhs_raw) {
            return None;
        }

        if op == "==" {
            return format_equality(lhs_raw, rhs_raw);
        }

        let lhs_is_target = is_var_place(lhs_raw) || is_len_expr(lhs_raw);
        let rhs_is_target = is_var_place(rhs_raw) || is_len_expr(rhs_raw);
        let (left_expr, norm_op, right_expr) = if !lhs_is_target && rhs_is_target {
            (rhs_raw, flip_cmp_op(op), lhs_raw)
        } else {
            (lhs_raw, op, rhs_raw)
        };

        let left_fmt = format_expr(left_expr);
        let right_fmt = format_expr(right_expr);
        let text = format!("{left_fmt} {norm_op} {right_fmt}");
        let is_temp = is_internal_temp_expr(&left_fmt);
        return Some(ParsedBinding {
            key: BindingKey::Exact(text.clone()),
            text,
            is_internal_temp: is_temp,
        });
    }

    // Pure discriminator checks like `item.Item?`, `x.Some?`, `!x.None?` without `==`.
    if is_discriminator_expr(conjunct) {
        return None;
    }

    if let Some((lhs_raw, op, rhs_raw)) = split_top_level_membership(conjunct) {
        let left_fmt = format_expr(lhs_raw.trim());
        let right_fmt = format_expr(rhs_raw.trim());
        let text = format!("{left_fmt} {op} {right_fmt}");
        let is_temp = is_internal_temp_expr(&left_fmt) && is_internal_temp_expr(&right_fmt);
        return Some(ParsedBinding {
            key: BindingKey::Exact(text.clone()),
            text,
            is_internal_temp: is_temp,
        });
    }

    let formatted = format_expr(conjunct);
    if formatted.is_empty() || formatted == "True" || formatted == "False" {
        return None;
    }
    let is_temp = is_internal_temp_expr(&formatted);
    Some(ParsedBinding {
        key: BindingKey::Exact(formatted.clone()),
        text: formatted,
        is_internal_temp: is_temp,
    })
}

fn format_equality(lhs_raw: &str, rhs_raw: &str) -> Option<ParsedBinding> {
    let lhs_len = is_len_expr(lhs_raw);
    let rhs_len = is_len_expr(rhs_raw);
    if lhs_len || rhs_len {
        let (left_raw, right_raw) = if !lhs_len && rhs_len {
            (rhs_raw, lhs_raw)
        } else {
            (lhs_raw, rhs_raw)
        };
        let left_fmt = format_expr(left_raw);
        let right_fmt = format_expr(right_raw);
        if left_fmt == right_fmt {
            return None;
        }
        let text = format!("{left_fmt} == {right_fmt}");
        let is_temp = is_internal_temp_expr(&left_fmt);
        return Some(ParsedBinding {
            key: BindingKey::LenEq(left_fmt),
            text,
            is_internal_temp: is_temp,
        });
    }

    let lhs_var = is_var_place(lhs_raw);
    let rhs_var = is_var_place(rhs_raw);
    if lhs_var || rhs_var {
        let (var_raw, val_raw) = if !lhs_var && rhs_var {
            (rhs_raw, lhs_raw)
        } else {
            (lhs_raw, rhs_raw)
        };
        let var_fmt = format_expr(var_raw);
        let val_fmt = format_expr(val_raw);
        if var_fmt == val_fmt {
            return None;
        }
        let text = format!("{var_fmt} = {val_fmt}");
        let is_temp = is_internal_temp_expr(&var_fmt);
        return Some(ParsedBinding {
            key: BindingKey::Assign(var_fmt),
            text,
            is_internal_temp: is_temp,
        });
    }

    // Secondary lvalue check: single uppercase variable name vs a literal (e.g. `5 == N`).
    let lhs_ident = is_plain_ident(lhs_raw) && !is_keyword_literal(lhs_raw);
    let rhs_ident = is_plain_ident(rhs_raw) && !is_keyword_literal(rhs_raw);
    if rhs_ident && !lhs_ident {
        let var_fmt = format_expr(rhs_raw);
        let val_fmt = format_expr(lhs_raw);
        if var_fmt == val_fmt {
            return None;
        }
        let text = format!("{var_fmt} = {val_fmt}");
        let is_temp = is_internal_temp_expr(&var_fmt);
        return Some(ParsedBinding {
            key: BindingKey::Assign(var_fmt),
            text,
            is_internal_temp: is_temp,
        });
    }
    if lhs_ident && !rhs_ident {
        let var_fmt = format_expr(lhs_raw);
        let val_fmt = format_expr(rhs_raw);
        if var_fmt == val_fmt {
            return None;
        }
        let text = format!("{var_fmt} = {val_fmt}");
        let is_temp = is_internal_temp_expr(&var_fmt);
        return Some(ParsedBinding {
            key: BindingKey::Assign(var_fmt),
            text,
            is_internal_temp: is_temp,
        });
    }

    let left_fmt = format_expr(lhs_raw);
    let right_fmt = format_expr(rhs_raw);
    if left_fmt == right_fmt {
        return None;
    }
    let text = format!("{left_fmt} == {right_fmt}");
    let is_temp = is_internal_temp_expr(&left_fmt) && is_internal_temp_expr(&right_fmt);
    Some(ParsedBinding {
        key: BindingKey::Exact(text.clone()),
        text,
        is_internal_temp: is_temp,
    })
}

fn flip_cmp_op(op: &str) -> &'static str {
    match op {
        "!=" => "!=",
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => "==",
    }
}

fn is_discriminator_expr(expr: &str) -> bool {
    let s = strip_outer_non_tuple_parens(expr.trim());
    let s = s.strip_prefix('!').map(str::trim).unwrap_or(s);
    s.ends_with('?') && !s.is_empty()
}

fn is_keyword_literal(s: &str) -> bool {
    matches!(s, "true" | "false" | "null" | "True" | "False" | "None")
}

fn is_plain_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_len_expr(s: &str) -> bool {
    let s = s.trim();
    if s.len() < 3 || !s.starts_with('|') || !s.ends_with('|') {
        return false;
    }
    if s.starts_with("||") {
        return false;
    }
    // Verify no unmatched `|` at depth 0 inside `|...|`.
    let inner = &s[1..s.len() - 1];
    let bytes = inner.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'|' if paren == 0 && bracket == 0 && brace == 0 => return false,
            _ => {}
        }
        i += 1;
    }
    paren == 0 && bracket == 0 && brace == 0 && quote.is_none()
}

/// True for variable/field/subscript places like `limit`, `item.price`, `this.x`, `xs[0]`.
/// False for literals, constructor calls, qualified enum/datatype paths, and length expressions.
fn is_var_place(s: &str) -> bool {
    let s = strip_outer_non_tuple_parens(s.trim());
    if s.is_empty() || is_keyword_literal(s) {
        return false;
    }
    let first = s.as_bytes()[0];
    if !(first.is_ascii_lowercase() || first == b'_') {
        return false;
    }
    // Reject `map[...]` literals and expressions with whitespace, calls, or generics.
    if s.starts_with("map[") {
        return false;
    }
    let mut bracket_depth = 0usize;
    for &b in s.as_bytes() {
        match b {
            b'[' => bracket_depth += 1,
            b']' => {
                if bracket_depth == 0 {
                    return false;
                }
                bracket_depth -= 1;
            }
            b'(' | b')' | b'{' | b'}' | b'<' | b'>' | b'?' | b' ' | b'\t' if bracket_depth == 0 => {
                return false;
            }
            _ => {}
        }
    }
    bracket_depth == 0
}

fn is_internal_temp_expr(formatted_expr: &str) -> bool {
    let mut s = formatted_expr.trim();
    if let Some(inner) = s.strip_prefix("len(").and_then(|t| t.strip_suffix(')')) {
        s = inner.trim();
    }
    if let Some(inner) = s.strip_prefix("not ") {
        s = inner.trim();
    }
    let root_end = s
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .unwrap_or(s.len());
    let root = &s[..root_end];
    is_internal_temp_ident(root)
}

fn is_internal_temp_ident(ident: &str) -> bool {
    if ident.is_empty() {
        return false;
    }
    if ident.starts_with('_') {
        return true;
    }
    if let Some(rest) = ident.strip_prefix("v_")
        && !rest.is_empty()
        && rest.bytes().all(|b| b.is_ascii_digit())
    {
        return true;
    }
    if let Some(rest) = ident.strip_prefix("zip_seq_")
        && !rest.is_empty()
        && rest.bytes().all(|b| b.is_ascii_digit() || b == b'_')
    {
        return true;
    }
    const TEMP_PREFIXES: &[&str] = &[
        "range_stop",
        "iter_seq",
        "iter_map",
        "enum_seq",
        "enum_start",
        "guard_r",
        "unit_r",
    ];
    for prefix in TEMP_PREFIXES {
        if ident == *prefix {
            return true;
        }
        if let Some(rest) = ident.strip_prefix(prefix)
            && let Some(digits) = rest.strip_prefix('_')
            && !digits.is_empty()
            && digits.bytes().all(|b| b.is_ascii_digit())
        {
            return true;
        }
    }
    false
}

/// Format a Dafny expression into clean Pythonic syntax.
fn format_expr(raw: &str) -> String {
    let s = strip_outer_non_tuple_parens(raw.trim());
    if s.is_empty() {
        return String::new();
    }

    match s {
        "true" => return "True".to_string(),
        "false" => return "False".to_string(),
        "null" | "None" => return "None".to_string(),
        "this" => return "self".to_string(),
        _ => {}
    }

    if is_len_expr(s) {
        let inner = &s[1..s.len() - 1];
        return format!("len({})", format_expr(inner));
    }

    if let Some(rest) = s.strip_prefix('!')
        && !rest.starts_with('=')
    {
        let inner = format_expr(rest);
        return format!("not {inner}");
    }

    // Sequence literal `[...]` (with char-seq -> Python string literal conversion).
    if s.starts_with('[') && matching_close_delimiter(s, 0, b'[', b']') == Some(s.len() - 1) {
        let inner = s[1..s.len() - 1].trim();
        if inner.is_empty() {
            return "[]".to_string();
        }
        let elems = split_top_level_commas(inner);
        if let Some(py_str) = try_format_char_seq(&elems) {
            return py_str;
        }
        let formatted: Vec<String> = elems.into_iter().map(format_expr).collect();
        return format!("[{}]", formatted.join(", "));
    }

    // Set literal `{...}`.
    if s.starts_with('{') && matching_close_delimiter(s, 0, b'{', b'}') == Some(s.len() - 1) {
        let inner = s[1..s.len() - 1].trim();
        if inner.is_empty() {
            return "set()".to_string();
        }
        let elems = split_top_level_commas(inner);
        let formatted: Vec<String> = elems.into_iter().map(format_expr).collect();
        return format!("{{{}}}", formatted.join(", "));
    }

    // Map literal `map[k := v, ...]`.
    if let Some(after_map) = s.strip_prefix("map")
        && after_map.starts_with('[')
        && matching_close_delimiter(after_map, 0, b'[', b']') == Some(after_map.len() - 1)
    {
        let inner = after_map[1..after_map.len() - 1].trim();
        if inner.is_empty() {
            return "{}".to_string();
        }
        let entries = split_top_level_commas(inner);
        let mut formatted_entries = Vec::with_capacity(entries.len());
        for entry in entries {
            if let Some((k, v)) = split_top_level_colon_eq(entry) {
                formatted_entries.push(format!("{}: {}", format_expr(k), format_expr(v)));
            } else {
                formatted_entries.push(format_expr(entry));
            }
        }
        return format!("{{{}}}", formatted_entries.join(", "));
    }

    // Tuple literal `(a, b, ...)`.
    if s.starts_with('(') && matching_close_delimiter(s, 0, b'(', b')') == Some(s.len() - 1) {
        let inner = s[1..s.len() - 1].trim();
        if inner.is_empty() {
            return "()".to_string();
        }
        let elems = split_top_level_commas(inner);
        let formatted: Vec<String> = elems.into_iter().map(format_expr).collect();
        return format!("({})", formatted.join(", "));
    }

    // Binary arithmetic / membership inside value expressions (e.g., `this.x + 1`).
    if let Some((lhs, op, rhs)) = split_top_level_binary_expr(s) {
        return format!("{} {op} {}", format_expr(lhs), format_expr(rhs));
    }

    // Unary negation (`-40`, `-(1)`, `-x`).
    if let Some(rest) = s.strip_prefix('-') {
        let rest_trimmed = rest.trim();
        if !rest_trimmed.is_empty() {
            return format!("-{}", format_expr(rest_trimmed));
        }
    }

    // Constructor / function / method call: `<callee>(<args>)`.
    if s.ends_with(')')
        && let Some(open_paren) = matching_open_delimiter_from_end(s, b'(', b')')
        && open_paren > 0
    {
        let callee = s[..open_paren].trim();
        let args_raw = s[open_paren + 1..s.len() - 1].trim();
        let args: Vec<String> = if args_raw.is_empty() {
            Vec::new()
        } else {
            split_top_level_commas(args_raw)
                .into_iter()
                .map(format_expr)
                .collect()
        };
        return format_call(callee, &args);
    }

    // Subscript: `<base>[<idx>]`.
    if s.ends_with(']')
        && let Some(open_bracket) = matching_open_delimiter_from_end(s, b'[', b']')
        && open_bracket > 0
    {
        let base = s[..open_bracket].trim();
        let idx = s[open_bracket + 1..s.len() - 1].trim();
        return format!("{}[{}]", format_expr(base), format_expr(idx));
    }

    // Trailing field access on a call/subscript (e.g., `this.items[0].price`).
    if let Some(dot_idx) = find_last_top_level_dot(s) {
        let prefix = &s[..dot_idx];
        let suffix = &s[dot_idx + 1..];
        if prefix.contains('[') || prefix.contains('(') {
            return format!("{}.{}", format_expr(prefix), suffix.trim());
        }
        return format_dotted_path(s);
    }

    s.to_string()
}

fn format_call(callee: &str, args: &[String]) -> String {
    if callee.contains('[') || callee.contains('(') {
        return format!("{}({})", format_expr(callee), args.join(", "));
    }

    let segments = split_dotted_segments_strip_generics(callee);
    let n = segments.len();

    if n >= 2 {
        let prev = segments[n - 2].as_str();
        let last = segments[n - 1].as_str();

        // `SomeMod.Option<...>.Some(v)` / `Option<...>.Some(v)` -> `v`
        if prev == "Option" && last == "Some" && args.len() == 1 {
            return args[0].clone();
        }
        // `SomeMod.Result<...>.Ok(v)` -> `Ok(v)`, `Err(e)` -> `Err(e)`
        if prev == "Result" && (last == "Ok" || last == "Err") && args.len() == 1 {
            return format!("{last}({})", args[0]);
        }
        // `SomeMod.MyClass.MyClass(a, b)` / `MyClass.MyClass(a, b)` -> `MyClass(a, b)`
        if prev == last {
            return format!("{last}({})", args.join(", "));
        }
        // `SomeMod.UnionType.Variant(a, b)` -> `UnionType.Variant(a, b)`
        if n >= 3 && is_module_or_type_prefix(&segments[0]) && starts_ascii_upper(prev) {
            return format!("{prev}.{last}({})", args.join(", "));
        }
    }

    if n >= 1 && segments[0] == "this" {
        let mut replaced = segments;
        replaced[0] = "self".to_string();
        return format!("{}({})", replaced.join("."), args.join(", "));
    }

    if n >= 2 {
        return format!("{}({})", segments.join("."), args.join(", "));
    }

    format!("{callee}({})", args.join(", "))
}

fn format_dotted_path(path: &str) -> String {
    let segments = split_dotted_segments_strip_generics(path);
    let n = segments.len();
    if n == 0 {
        return path.to_string();
    }

    if n >= 2 {
        let prev = segments[n - 2].as_str();
        let last = segments[n - 1].as_str();

        // `SomeMod.Option<...>.None` / `Option<...>.None` -> `None`
        if prev == "Option" && last == "None" {
            return "None".to_string();
        }

        // `this.x` -> `self.x`
        if segments[0] == "this" {
            let mut replaced = segments;
            replaced[0] = "self".to_string();
            return replaced.join(".");
        }

        // Qualified datatype/enum constant starting with module or type prefix.
        if is_module_or_type_prefix(&segments[0]) {
            // `SomeMod.Unit.Unit` -> `Unit`
            if prev == last {
                return last.to_string();
            }
            // `SomeMod.Enum.Variant` -> `Enum.Variant`
            if n >= 3 && starts_ascii_upper(prev) {
                return format!("{prev}.{last}");
            }
            // `Enum.Variant` -> `Enum.Variant`
            return segments.join(".");
        }
    }

    if segments[0] == "this" {
        return "self".to_string();
    }

    segments.join(".")
}

fn starts_ascii_upper(s: &str) -> bool {
    s.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
}

fn is_module_or_type_prefix(seg: &str) -> bool {
    starts_ascii_upper(seg) || seg == "_module" || seg == "_default"
}

/// Split a dotted path like `Probe.Option<seq<char>>.Some` into `["Probe", "Option", "Some"]`,
/// stripping `<...>` type arguments from every segment.
fn split_dotted_segments_strip_generics(path: &str) -> Vec<String> {
    let mut segments = Vec::new();
    let mut current = String::new();
    let mut angle_depth = 0usize;

    for ch in path.chars() {
        match ch {
            '<' => angle_depth += 1,
            '>' => angle_depth = angle_depth.saturating_sub(1),
            '.' if angle_depth == 0 => {
                segments.push(current.trim().to_string());
                current.clear();
            }
            _ if angle_depth == 0 => current.push(ch),
            _ => {}
        }
    }
    if !current.trim().is_empty() || !segments.is_empty() {
        segments.push(current.trim().to_string());
    }
    segments
}

/// Convert a non-empty list of Dafny char literals like `['a', 'b']` into a Python string `"ab"`.
fn try_format_char_seq(elems: &[&str]) -> Option<String> {
    if elems.is_empty() {
        return None;
    }
    let mut chars = String::with_capacity(elems.len());
    for &elem in elems {
        let ch = parse_dafny_char_lit(elem.trim())?;
        chars.push(ch);
    }
    Some(format_python_string(&chars))
}

fn parse_dafny_char_lit(s: &str) -> Option<char> {
    let inner = s.strip_prefix('\'')?.strip_suffix('\'')?;
    if inner.is_empty() {
        return None;
    }
    let mut chars = inner.chars();
    let first = chars.next()?;
    if first != '\\' {
        if chars.next().is_none() {
            return Some(first);
        }
        return None;
    }
    let esc = chars.next()?;
    match esc {
        'n' if chars.next().is_none() => Some('\n'),
        'r' if chars.next().is_none() => Some('\r'),
        't' if chars.next().is_none() => Some('\t'),
        '0' if chars.next().is_none() => Some('\0'),
        '\\' if chars.next().is_none() => Some('\\'),
        '\'' if chars.next().is_none() => Some('\''),
        '"' if chars.next().is_none() => Some('"'),
        'u' => {
            let hex: String = chars.collect();
            if hex.len() == 4 {
                u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32)
            } else {
                None
            }
        }
        'U' => {
            let rest: String = chars.collect();
            let hex = rest.strip_prefix('{')?.strip_suffix('}')?;
            u32::from_str_radix(hex, 16).ok().and_then(char::from_u32)
        }
        _ => None,
    }
}

fn format_python_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Strip matching outer `(...)` if they wrap the entire expression and do NOT form a tuple.
fn strip_outer_non_tuple_parens(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim();
        if trimmed.len() >= 2
            && trimmed.starts_with('(')
            && matching_close_delimiter(trimmed, 0, b'(', b')') == Some(trimmed.len() - 1)
        {
            let inner = &trimmed[1..trimmed.len() - 1];
            if inner.trim().is_empty() || split_top_level_commas(inner).len() > 1 {
                return trimmed;
            }
            s = inner.trim();
        } else {
            return trimmed;
        }
    }
}

/// Split a string by top-level `&&` respecting `(...)`, `[...]`, `{...}`, and `"..."` / `'...'`.
fn split_top_level_conjuncts(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'&' if paren == 0 && bracket == 0 && brace == 0 && bytes.get(i + 1) == Some(&b'&') => {
                parts.push(s[start..i].trim());
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }

    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

/// Split by top-level commas respecting `(...)`, `[...]`, `{...}`, `<...>` (in type args), and quotes.
fn split_top_level_commas(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'<' if is_generic_open(bytes, i) => angle += 1,
            b'>' if angle > 0 => angle -= 1,
            b',' if paren == 0 && bracket == 0 && brace == 0 && angle == 0 => {
                parts.push(s[start..i].trim());
                i += 1;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }

    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn split_top_level_colon_eq(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b':' if paren == 0 && bracket == 0 && brace == 0 && bytes.get(i + 1) == Some(&b'=') => {
                return Some((s[..i].trim(), s[i + 2..].trim()));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// True if `<` at index `i` begins a generic type argument list such as `Option<int>` or `seq<char>`.
fn is_generic_open(bytes: &[u8], i: usize) -> bool {
    let prev = i.checked_sub(1).and_then(|p| bytes.get(p)).copied();
    let next = bytes.get(i + 1).copied();
    let prev_ok = prev.is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_');
    let next_ok = next.is_some_and(|b| b.is_ascii_alphabetic() || b == b'_' || b == b'(');
    prev_ok && next_ok
}

/// Find a top-level comparison operator (`==`, `!=`, `<=`, `>=`, `<`, `>`), ignoring
/// generic `<...>` type arguments, implications (`==>`, `<==>`), quotes, and nested delimiters.
fn split_top_level_comparison(s: &str) -> Option<(&str, &'static str, &str)> {
    // Pass 1: look for `==` or `!=` first so generic `<...>` on either side cannot interfere.
    if let Some(found) = find_top_level_op(s, &["==", "!="]) {
        return Some(found);
    }
    // Pass 2: look for `<=`, `>=`, `<`, `>` outside generic `<...>` lists.
    find_top_level_op(s, &["<=", ">=", "<", ">"])
}

fn find_top_level_op<'a>(
    s: &'a str,
    ops: &[&'static str],
) -> Option<(&'a str, &'static str, &'a str)> {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => {
                quote = Some(b);
                i += 1;
                continue;
            }
            b'(' => {
                paren += 1;
                i += 1;
                continue;
            }
            b')' => {
                paren = paren.saturating_sub(1);
                i += 1;
                continue;
            }
            b'[' => {
                bracket += 1;
                i += 1;
                continue;
            }
            b']' => {
                bracket = bracket.saturating_sub(1);
                i += 1;
                continue;
            }
            b'{' => {
                brace += 1;
                i += 1;
                continue;
            }
            b'}' => {
                brace = brace.saturating_sub(1);
                i += 1;
                continue;
            }
            b'<' if is_generic_open(bytes, i) => {
                angle += 1;
                i += 1;
                continue;
            }
            b'>' if angle > 0 => {
                angle -= 1;
                i += 1;
                continue;
            }
            _ => {}
        }

        if paren == 0 && bracket == 0 && brace == 0 && angle == 0 {
            for &op in ops {
                if s[i..].starts_with(op) && is_valid_op_boundary(bytes, i, op) {
                    let lhs = &s[..i];
                    let rhs = &s[i + op.len()..];
                    if !lhs.trim().is_empty() && !rhs.trim().is_empty() {
                        return Some((lhs, op, rhs));
                    }
                }
            }
        }
        i += 1;
    }
    None
}

fn is_valid_op_boundary(bytes: &[u8], i: usize, op: &str) -> bool {
    let prev = i.checked_sub(1).and_then(|p| bytes.get(p)).copied();
    let next = bytes.get(i + op.len()).copied();
    match op {
        "==" => {
            !matches!(prev, Some(b'=' | b'<' | b'!' | b'>')) && !matches!(next, Some(b'=' | b'>'))
        }
        "!=" => !matches!(next, Some(b'=')),
        "<=" => !matches!(prev, Some(b'<')) && !matches!(next, Some(b'=' | b'>')),
        ">=" => !matches!(prev, Some(b'=')) && !matches!(next, Some(b'=')),
        "<" => !matches!(prev, Some(b'<')) && !matches!(next, Some(b'=' | b'-')),
        ">" => !matches!(prev, Some(b'=' | b'-')) && !matches!(next, Some(b'=')),
        _ => true,
    }
}

fn split_top_level_membership(s: &str) -> Option<(&str, &'static str, &str)> {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            _ if paren == 0 && bracket == 0 && brace == 0 => {
                if s[i..].starts_with(" !in ") {
                    return Some((&s[..i], "not in", &s[i + 5..]));
                }
                if s[i..].starts_with(" in ") {
                    return Some((&s[..i], "in", &s[i + 4..]));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn split_top_level_binary_expr(s: &str) -> Option<(&str, &'static str, &str)> {
    const OPS: &[(&str, &str)] = &[
        (" + ", "+"),
        (" - ", "-"),
        (" * ", "*"),
        (" / ", "/"),
        (" % ", "%"),
    ];
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            _ if paren == 0 && bracket == 0 && brace == 0 => {
                for &(pat, sym) in OPS {
                    if s[i..].starts_with(pat) {
                        let lhs = s[..i].trim();
                        let rhs = s[i + pat.len()..].trim();
                        if !lhs.is_empty() && !rhs.is_empty() {
                            return Some((lhs, sym, rhs));
                        }
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn matching_close_delimiter(s: &str, open_idx: usize, open: u8, close: u8) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(open_idx) != Some(&open) {
        return None;
    }
    let mut depth = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = open_idx;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            quote = Some(b);
        } else if b == open {
            depth += 1;
        } else if b == close {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn matching_open_delimiter_from_end(s: &str, open: u8, close: u8) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.last() != Some(&close) {
        return None;
    }
    let mut stack: Vec<usize> = Vec::new();
    let mut quote: Option<u8> = None;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            quote = Some(b);
        } else if b == open {
            stack.push(i);
        } else if b == close {
            let open_pos = stack.pop()?;
            if i == bytes.len() - 1 {
                return Some(open_pos);
            }
        }
        i += 1;
    }
    None
}

fn find_last_top_level_dot(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;
    let mut quote: Option<u8> = None;
    let mut last_dot = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => quote = Some(b),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'<' if is_generic_open(bytes, i) => angle += 1,
            b'>' if angle > 0 => angle -= 1,
            b'.' if paren == 0 && bracket == 0 && brace == 0 && angle == 0 => {
                // Ignore decimal point in numeric literals like `3.14`.
                let prev_digit = i
                    .checked_sub(1)
                    .and_then(|p| bytes.get(p))
                    .is_some_and(u8::is_ascii_digit);
                let next_digit = bytes.get(i + 1).is_some_and(u8::is_ascii_digit);
                if !(prev_digit && next_digit) {
                    last_dot = Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    last_dot
}

#[cfg(test)]
mod tests {
    use super::*;

    fn loc(path: &str, line: usize) -> Option<SourceLoc> {
        Some(SourceLoc {
            path: path.to_string(),
            line,
        })
    }

    #[test]
    fn regression_calls_use_only_the_failing_assertions_initial_inputs() {
        let source = "from hypothesis import given, strategies as st
@given(n=st.integers(min_value=0))
def test_next(n: int):
    assert n != 1236

def test_simple(n: int, flag: bool):
    assert n != -3 or flag
";
        let output = "test.py:4 [/tmp/test.dfy.gen:73,4]: Error: assertion might not hold
  Counterexample (best-effort):
    inputs: n = 1236
test.py:7 [/tmp/test.dfy.gen:80,4]: Error: assertion might not hold
  Counterexample (best-effort):
    inputs: flag = False, n = -3
    at test.py:7: n = 7
";
        assert_eq!(
            regression_calls(output, source, "test.py"),
            [
                "test_next.hypothesis.inner_test(n=1236)",
                "test_simple(n=-3, flag=False)"
            ]
        );
        assert!(regression_calls(output, source, "other.py").is_empty());
    }

    #[test]
    fn regression_calls_skip_ambiguous_or_unsafe_models() {
        let source = "def test_simple(n: int, flag: bool):\n    assert flag";
        for inputs in [
            "n = 1",
            "n = 1, n = 2, flag = False",
            "n > 1, flag = False",
            "n = True, flag = False",
            "n = 0, flag = 1",
            "n = f(), flag = False",
            "n = 0, flag = True); run()",
            "n = 0, flag = True, extra = 1",
        ] {
            let output = format!(
                "test.py:2 [test.dfy.gen:5,1]: Error: assertion might not hold\n  Counterexample (best-effort):\n    inputs: {inputs}"
            );
            assert!(
                regression_calls(&output, source, "test.py").is_empty(),
                "{inputs}"
            );
        }
    }

    #[test]
    fn formats_function_counterexample_bad_tier() {
        let raw = "\
/tmp/ce_probe.dfy(11,22): Error: a postcondition could not be proved on this return path
 Related counterexample:
 WARNING: the following counterexample may be inconsistent or invalid. See dafny.org/dafny/DafnyRef/DafnyRef#sec-counterexamples
 /tmp/ce_probe.dfy(5,11): initial state:
 assume 1 == |requested| && Probe.Option<seq<char>>.Some([]) == reported && [] == result;
 
/tmp/ce_probe.dfy(7,62): Related location: this is the postcondition that could not be proved
";
        let mut source_map = vec![None; 12];
        source_map[4] = loc("probe.py", 5);

        let formatted = format_counterexamples_in_output(raw, &source_map);
        let expected = "\
/tmp/ce_probe.dfy(11,22): Error: a postcondition could not be proved on this return path
  Counterexample (best-effort):
    inputs: len(requested) == 1, reported = [], result = []
/tmp/ce_probe.dfy(7,62): Related location: this is the postcondition that could not be proved
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn formats_multistate_method_counterexample_with_deduplication() {
        let raw = "\
/tmp/ce_probe.dfy(18,2): Error: a postcondition could not be proved on this return path
 Related counterexample:
 WARNING: the following counterexample may be inconsistent or invalid. See dafny.org/dafny/DafnyRef/DafnyRef#sec-counterexamples
 /tmp/ce_probe.dfy(18,2): initial state:
 assume item.Item? && 40 == item.price && item == Probe.Item.Item(40, item.tag) && 39 == limit;
 /tmp/ce_probe.dfy(19,25):
 assume item.Item? && 40 == item.price && item == Probe.Item.Item(40, item.tag) && 39 == limit && true == ok;
 
/tmp/ce_probe.dfy(17,30): Related location: this is the postcondition that could not be proved
";
        let mut source_map = vec![None; 25];
        source_map[17] = loc("probe.py", 18);
        source_map[18] = loc("probe.py", 19);

        let formatted = format_counterexamples_in_output(raw, &source_map);
        let expected = "\
/tmp/ce_probe.dfy(18,2): Error: a postcondition could not be proved on this return path
  Counterexample (best-effort):
    inputs: item.price = 40, item = Item(40, item.tag), limit = 39
    at probe.py:19: ok = True
/tmp/ce_probe.dfy(17,30): Related location: this is the postcondition that could not be proved
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn formats_stdin_and_unmapped_step_locations() {
        let raw = "\
<stdin>(10,4): Error: assertion might not hold
 Related counterexample:
 WARNING: the following counterexample may be inconsistent or invalid.
 <stdin>(8,2): initial state:
 assume 0 == x;
 <stdin>(9,4):
 assume 0 == x && 1 == y;
 <stdin>(10,4):
 assume 0 == x && 1 == y;
 
Dafny program verifier finished with 0 verified, 1 error
";
        let formatted = format_counterexamples_in_output(raw, &[]);
        let expected = "\
<stdin>(10,4): Error: assertion might not hold
  Counterexample (best-effort):
    inputs: x = 0
    step: y = 1
Dafny program verifier finished with 0 verified, 1 error
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn formats_already_rewritten_state_headers() {
        let raw = "\
probe.py:18 [/tmp/ce.dfy.gen:18,2]: Error: a postcondition could not be proved
 Related counterexample:
 WARNING: the following counterexample may be inconsistent or invalid.
 probe.py:18 [/tmp/ce.dfy.gen:18,2]: initial state:
 assume 39 == limit;
 probe.py:19 [/tmp/ce.dfy.gen:19,25]:
 assume 39 == limit && false == ok;
 
probe.py:17 [/tmp/ce.dfy.gen:17,30]: Related location: postcondition
";
        let formatted = format_counterexamples_in_output(raw, &[]);
        let expected = "\
probe.py:18 [/tmp/ce.dfy.gen:18,2]: Error: a postcondition could not be proved
  Counterexample (best-effort):
    inputs: limit = 39
    at probe.py:19: ok = False
probe.py:17 [/tmp/ce.dfy.gen:17,30]: Related location: postcondition
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn formats_option_result_enum_dataclass_bool_char_seq_len_and_self() {
        let raw = "\
<stdin>(20,4): Error: postcondition failed
 Related counterexample:
 WARNING: inconsistent
 <stdin>(12,4): initial state:
 assume Probe.Option<int>.None == opt_none && Probe.Option<seq<char>>.Some(['h', 'i']) == opt_some && Probe.Result<int, seq<char>>.Ok(7) == r_ok && Probe.Result<int, seq<char>>.Err(['b', 'a', 'd']) == r_err && Probe.Tier.GOLD == tier && Probe.Item.Item(10, false) == item && 2 == |this.items| && 42 == this.count && 0 < limit && 3.5 == rate;
 
";
        let formatted = format_counterexamples_in_output(raw, &[]);
        let expected = "\
<stdin>(20,4): Error: postcondition failed
  Counterexample (best-effort):
    inputs: opt_none = None, opt_some = \"hi\", r_ok = Ok(7), r_err = Err(\"bad\"), tier = Tier.GOLD, item = Item(10, False), len(self.items) == 2, self.count = 42, limit > 0, rate = 3.5
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn formats_unqualified_option_result_and_nested_values() {
        assert_eq!(format_expr("Option<int>.None"), "None");
        assert_eq!(format_expr("Option.None"), "None");
        assert_eq!(format_expr("None"), "None");
        assert_eq!(format_expr("Option<int>.Some(99)"), "99");
        assert_eq!(format_expr("Option.Some(true)"), "True");
        assert_eq!(
            format_expr(
                "Probe.Option<Probe.Item>.Some(Probe.Item.Item(1, Probe.Option<seq<char>>.None))"
            ),
            "Item(1, None)"
        );
        assert_eq!(format_expr("Result<int, string>.Ok(1)"), "Ok(1)");
        assert_eq!(
            format_expr("Result<int, seq<char>>.Err(['n', 'o'])"),
            "Err(\"no\")"
        );
        assert_eq!(format_expr("this"), "self");
        assert_eq!(format_expr("this.field"), "self.field");
        assert_eq!(format_expr("this.items[0].price"), "self.items[0].price");
        assert_eq!(
            format_expr("['a', '\\n', '\"', '\\\\']"),
            "\"a\\n\\\"\\\\\""
        );
        assert_eq!(format_expr("map[]"), "{}");
        assert_eq!(format_expr("map[['k'] := 1]"), "{\"k\": 1}");
        assert_eq!(format_expr("{}"), "set()");
    }

    #[test]
    fn skips_internal_temporaries_unless_only_binding() {
        let raw_with_user_var = "\
<stdin>(5,1): Error: failed
 Related counterexample:
 <stdin>(3,1): initial state:
 assume 1 == v_0 && 2 == _v0 && 3 == range_stop && 9 == limit;
 
";
        let out = format_counterexamples_in_output(raw_with_user_var, &[]);
        assert!(out.contains("inputs: limit = 9"), "got: {out}");
        assert!(!out.contains("v_0"));
        assert!(!out.contains("_v0"));
        assert!(!out.contains("range_stop"));

        let raw_only_temp = "\
<stdin>(5,1): Error: failed
 Related counterexample:
 <stdin>(3,1): initial state:
 assume 1 == v_0;
 
";
        let out_only = format_counterexamples_in_output(raw_only_temp, &[]);
        assert!(out_only.contains("inputs: v_0 = 1"), "got: {out_only}");
    }

    #[test]
    fn omits_empty_or_purely_noisy_counterexample_block() {
        let raw = "\
/tmp/ce_probe.dfy(11,22): Error: a postcondition could not be proved
 Related counterexample:
 WARNING: the following counterexample may be inconsistent or invalid.
 /tmp/ce_probe.dfy(5,11): initial state:
 assume item.Item? && x.Some? && true == item.Item?;
 
/tmp/ce_probe.dfy(7,62): Related location: this is the postcondition that could not be proved
";
        let formatted = format_counterexamples_in_output(raw, &[]);
        let expected = "\
/tmp/ce_probe.dfy(11,22): Error: a postcondition could not be proved
/tmp/ce_probe.dfy(7,62): Related location: this is the postcondition that could not be proved
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn passes_through_non_counterexample_output_untouched() {
        let raw = "\
/tmp/foo.dfy(10,4): Error: assertion might not hold
/tmp/foo.dfy(12,8): Related location: see here

Dafny program verifier finished with 2 verified, 1 error
";
        assert_eq!(format_counterexamples_in_output(raw, &[]), raw);
        assert_eq!(format_counterexamples_in_output("", &[]), "");
        assert_eq!(
            format_counterexamples_in_output("plain line", &[]),
            "plain line"
        );
    }

    #[test]
    fn tracks_state_changes_including_reverts_and_inequalities() {
        let raw = "\
<stdin>(20,2): Error: failed
 Related counterexample:
 <stdin>(10,2): initial state:
 assume 1 == count && 0 != limit && 10 > count;
 <stdin>(12,2):
 assume 2 == count && 0 != limit && 10 > count;
 <stdin>(14,2):
 assume 1 == count && 0 != limit && 10 > count;
 
";
        let mut source_map = vec![None; 20];
        source_map[9] = loc("app.py", 10);
        source_map[11] = loc("app.py", 12);
        source_map[13] = loc("app.py", 14);

        let formatted = format_counterexamples_in_output(raw, &source_map);
        let expected = "\
<stdin>(20,2): Error: failed
  Counterexample (best-effort):
    inputs: count = 1, limit != 0, count < 10
    at app.py:12: count = 2
    at app.py:14: count = 1
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn handles_conjuncts_with_nested_delimiters_and_quotes() {
        let raw = "\
<stdin>(10,2): Error: failed
 Related counterexample:
 <stdin>(5,2): initial state:
 assume \"a && b\" == msg && Probe.Pair.Pair(1, 2) == p;
 
";
        let formatted = format_counterexamples_in_output(raw, &[]);
        let expected = "\
<stdin>(10,2): Error: failed
  Counterexample (best-effort):
    inputs: msg = \"a && b\", p = Pair(1, 2)
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn formats_combined_multi_error_output_and_multiple_assumes() {
        let raw = "\
/tmp/ce_probe.dfy(11,22): Error: a postcondition could not be proved on this return path
 Related counterexample:
 WARNING: the following counterexample may be inconsistent or invalid. See dafny.org/dafny/DafnyRef/DafnyRef#sec-counterexamples
 /tmp/ce_probe.dfy(5,11): initial state:
 assume 1 == |requested| && Probe.Option<seq<char>>.Some([]) == reported && [] == result;
 
/tmp/ce_probe.dfy(7,62): Related location: this is the postcondition that could not be proved
/tmp/ce_probe.dfy(18,2): Error: a postcondition could not be proved on this return path
 Related counterexample:
 WARNING: the following counterexample may be inconsistent or invalid. See dafny.org/dafny/DafnyRef/DafnyRef#sec-counterexamples
 /tmp/ce_probe.dfy(18,2): initial state:
 assume item.Item? && 40 == item.price && item == Probe.Item.Item(40, item.tag) && 39 == limit;
 /tmp/ce_probe.dfy(19,25):
 assume item.Item? && 40 == item.price && item == Probe.Item.Item(40, item.tag) && 39 == limit && true == ok;
 
/tmp/ce_probe.dfy(17,30): Related location: this is the postcondition that could not be proved
";
        let mut source_map = vec![None; 25];
        source_map[4] = loc("probe.py", 5);
        source_map[17] = loc("probe.py", 18);
        source_map[18] = loc("probe.py", 19);

        let formatted = format_counterexamples_in_output(raw, &source_map);
        let expected = "\
/tmp/ce_probe.dfy(11,22): Error: a postcondition could not be proved on this return path
  Counterexample (best-effort):
    inputs: len(requested) == 1, reported = [], result = []
/tmp/ce_probe.dfy(7,62): Related location: this is the postcondition that could not be proved
/tmp/ce_probe.dfy(18,2): Error: a postcondition could not be proved on this return path
  Counterexample (best-effort):
    inputs: item.price = 40, item = Item(40, item.tag), limit = 39
    at probe.py:19: ok = True
/tmp/ce_probe.dfy(17,30): Related location: this is the postcondition that could not be proved
";
        assert_eq!(formatted, expected);
    }

    #[test]
    fn parses_counterexample_struct_and_skips_reflexive_tautologies() {
        let block = vec![
            " WARNING: may be inconsistent",
            " /tmp/ce.dfy(5,2): initial state:",
            " assume x == x && 40 == item.price;",
            " assume 39 == limit;",
            " /tmp/ce.dfy(6,4):",
            " assume 40 == item.price && 39 == limit && true == ok;",
        ];
        let mut source_map = vec![None; 10];
        source_map[4] = loc("probe.py", 10);
        source_map[5] = loc("probe.py", 11);

        let ce = parse_counterexample_block(&block, &source_map);
        assert_eq!(
            ce,
            Counterexample {
                states: vec![
                    CounterexampleState {
                        is_initial: true,
                        dfy_line: Some(5),
                        location: Some("probe.py:10".to_string()),
                        bindings: vec!["item.price = 40".to_string(), "limit = 39".to_string()],
                    },
                    CounterexampleState {
                        is_initial: false,
                        dfy_line: Some(6),
                        location: Some("probe.py:11".to_string()),
                        bindings: vec!["ok = True".to_string()],
                    },
                ],
            }
        );
    }
}
