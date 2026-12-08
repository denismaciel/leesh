//! Pythonic contract expression DSL desugarer (`# @` / `#@` specs -> Dafny).
//!
//! Translates ergonomic Pythonic contract syntax (`and`, `or`, `not`, `not in`, `True`, `False`,
//! `=>`, `<=>`, `implies(a, b)`, `x is None`, `x is not None`, `len(xs)`, `float(x)`, `Decimal(x)`,
//! tuple indexing `result[0]`, `all(... for ... in ...)`, `any(... for ... in ...)`, and
//! flow-sensitive Option `.value` unwrapping) into valid Dafny 4.11 expressions while remaining
//! 100% backwards-compatible with existing raw Dafny specs.

use std::collections::HashSet;

#[derive(Debug, Clone, Default)]
pub struct SpecTypeContext {
    /// Variable names or dotted paths (`x`, `self.foo`, `result`) known to have `Option<T>` type.
    pub option_paths: HashSet<String>,
    /// Variable names (`result`, `pair`, ...) known to have `Tuple` type.
    pub tuple_vars: HashSet<String>,
}

impl SpecTypeContext {
    fn without_bound_vars(&self, bound: &[String]) -> Self {
        if bound.is_empty() {
            return self.clone();
        }
        let mut next = self.clone();
        next.option_paths.retain(|p| {
            let root = p.split('.').next().unwrap_or(p);
            !bound.iter().any(|b| b == root)
        });
        next.tuple_vars.retain(|v| !bound.iter().any(|b| b == v));
        next
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Ws,
    Comment,
    Str,
    Char,
    Ident,
    Number,
    Op,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Dot,
    Comma,
    Other,
}

#[derive(Debug, Clone)]
struct Tok {
    kind: TokKind,
    text: String,
    /// True when this `Some?` / `None?` token was synthesized from Pythonic
    /// `is not None` / `is None` (so flow-sensitive unwrapping only fires for
    /// Pythonic guards and never mutates raw Dafny `x.Some? && y == x`).
    from_pythonic_is: bool,
}

impl Tok {
    fn new(kind: TokKind, text: impl Into<String>) -> Self {
        Self {
            kind,
            text: text.into(),
            from_pythonic_is: false,
        }
    }

    fn pythonic_disc(text: impl Into<String>) -> Self {
        Self {
            kind: TokKind::Ident,
            text: text.into(),
            from_pythonic_is: true,
        }
    }

    fn is_trivia(&self) -> bool {
        matches!(self.kind, TokKind::Ws | TokKind::Comment)
    }

    fn is_ident(&self, s: &str) -> bool {
        self.kind == TokKind::Ident && self.text == s
    }

    fn is_op(&self, s: &str) -> bool {
        self.kind == TokKind::Op && self.text == s
    }
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

fn tokenize(input: &str) -> Vec<Tok> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut out = Vec::new();
    let mut i = 0;

    while i < len {
        let b = bytes[i];

        // Whitespace
        if b.is_ascii_whitespace() {
            let start = i;
            while i < len && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            out.push(Tok::new(TokKind::Ws, &input[start..i]));
            continue;
        }

        // `//`: Python floor division when preceded on the same line by an arithmetic value
        // and followed by an arithmetic operand; otherwise Dafny line comment `// ...`.
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            if is_floor_div_position(&out, input, i + 2) {
                out.push(Tok::new(TokKind::Op, "//"));
                i += 2;
                continue;
            }
            let start = i;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push(Tok::new(TokKind::Comment, &input[start..i]));
            continue;
        }

        // String literal `"..."`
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
            out.push(Tok::new(TokKind::Str, &input[start..i]));
            continue;
        }

        // Char literal `'a'` / `'\n'`
        if b == b'\'' {
            let start = i;
            let mut j = i + 1;
            let mut closed = false;
            while j < len && bytes[j] != b'\n' {
                if bytes[j] == b'\\' && j + 1 < len {
                    j += 2;
                } else if bytes[j] == b'\'' {
                    j += 1;
                    closed = true;
                    break;
                } else {
                    j += 1;
                }
            }
            if closed {
                out.push(Tok::new(TokKind::Char, &input[start..j]));
                i = j;
            } else {
                out.push(Tok::new(TokKind::Other, "'"));
                i += 1;
            }
            continue;
        }

        // Identifier (including optional Dafny discriminator `?`, e.g. `Some?`)
        if is_ident_start(b) {
            let start = i;
            i += 1;
            while i < len && is_ident_cont(bytes[i]) {
                i += 1;
            }
            if i < len && bytes[i] == b'?' {
                i += 1;
            }
            out.push(Tok::new(TokKind::Ident, &input[start..i]));
            continue;
        }

        // Number literal (integer or real `0.8`, careful not to consume `..`)
        if b.is_ascii_digit() {
            let start = i;
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            if i + 1 < len && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit() {
                i += 1;
                while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            out.push(Tok::new(TokKind::Number, &input[start..i]));
            continue;
        }

        // Multi-character operators (longest match first)
        let rest = &input[i..];
        if rest.starts_with("<==>") {
            out.push(Tok::new(TokKind::Op, "<==>"));
            i += 4;
            continue;
        }
        if rest.starts_with("==>") {
            out.push(Tok::new(TokKind::Op, "==>"));
            i += 3;
            continue;
        }
        if rest.starts_with("<=>") {
            out.push(Tok::new(TokKind::Op, "<=>"));
            i += 3;
            continue;
        }
        if rest.starts_with("!in") && (i + 3 >= len || !is_ident_cont(bytes[i + 3])) {
            out.push(Tok::new(TokKind::Op, "!in"));
            i += 3;
            continue;
        }
        let two = rest.get(..2);
        if let Some(op2) = two
            && matches!(
                op2,
                "&&" | "||" | "=>" | "::" | ":=" | ".." | "<=" | ">=" | "==" | "!="
            )
        {
            out.push(Tok::new(TokKind::Op, op2));
            i += 2;
            continue;
        }

        // Single-character delimiters & operators
        match b {
            b'(' => {
                out.push(Tok::new(TokKind::LParen, "("));
                i += 1;
            }
            b')' => {
                out.push(Tok::new(TokKind::RParen, ")"));
                i += 1;
            }
            b'[' => {
                out.push(Tok::new(TokKind::LBracket, "["));
                i += 1;
            }
            b']' => {
                out.push(Tok::new(TokKind::RBracket, "]"));
                i += 1;
            }
            b'{' => {
                out.push(Tok::new(TokKind::LBrace, "{"));
                i += 1;
            }
            b'}' => {
                out.push(Tok::new(TokKind::RBrace, "}"));
                i += 1;
            }
            b'.' => {
                out.push(Tok::new(TokKind::Dot, "."));
                i += 1;
            }
            b',' => {
                out.push(Tok::new(TokKind::Comma, ","));
                i += 1;
            }
            b'+' | b'-' | b'*' | b'/' | b'%' | b'<' | b'>' | b'!' | b'|' | b'=' => {
                out.push(Tok::new(TokKind::Op, &input[i..i + 1]));
                i += 1;
            }
            _ => {
                let ch = input[i..].chars().next().unwrap();
                out.push(Tok::new(TokKind::Other, ch.to_string()));
                i += ch.len_utf8();
            }
        }
    }

    out
}

fn render_tokens(tokens: &[Tok]) -> String {
    let total: usize = tokens.iter().map(|t| t.text.len()).sum();
    let mut out = String::with_capacity(total);
    for t in tokens {
        out.push_str(&t.text);
    }
    out
}

fn find_matching_delim(tokens: &[Tok], open_idx: usize) -> Option<usize> {
    let (open_k, close_k) = match tokens.get(open_idx)?.kind {
        TokKind::LParen => (TokKind::LParen, TokKind::RParen),
        TokKind::LBracket => (TokKind::LBracket, TokKind::RBracket),
        TokKind::LBrace => (TokKind::LBrace, TokKind::RBrace),
        _ => return None,
    };
    let mut depth = 0usize;
    for (idx, t) in tokens.iter().enumerate().skip(open_idx) {
        if t.kind == open_k {
            depth += 1;
        } else if t.kind == close_k {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn next_non_trivia(tokens: &[Tok], mut idx: usize) -> Option<usize> {
    while idx < tokens.len() {
        if !tokens[idx].is_trivia() {
            return Some(idx);
        }
        idx += 1;
    }
    None
}

fn prev_non_trivia(tokens: &[Tok], mut idx: usize) -> Option<usize> {
    while idx > 0 {
        idx -= 1;
        if !tokens[idx].is_trivia() {
            return Some(idx);
        }
    }
    None
}

fn trim_ws_slice(tokens: &[Tok]) -> &[Tok] {
    let mut start = 0;
    while start < tokens.len() && tokens[start].kind == TokKind::Ws {
        start += 1;
    }
    let mut end = tokens.len();
    while end > start && tokens[end - 1].kind == TokKind::Ws {
        end -= 1;
    }
    &tokens[start..end]
}

fn split_top_level_commas(tokens: &[Tok]) -> Vec<&[Tok]> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i < tokens.len() {
        match tokens[i].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    continue;
                }
            }
            TokKind::Comma => {
                parts.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(&tokens[start..]);
    parts
}

/// Split off a top-level `by { ... }` proof block (if present), returning `(prefix, suffix)`.
fn split_by_proof_block(tokens: &[Tok]) -> (&[Tok], &[Tok]) {
    let mut i = 0;
    let mut prev_is_dot = false;
    while i < tokens.len() {
        match tokens[i].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    prev_is_dot = false;
                    continue;
                }
            }
            TokKind::Ident if !prev_is_dot && tokens[i].text == "by" => {
                if let Some(next_idx) = next_non_trivia(tokens, i + 1)
                    && tokens[next_idx].kind == TokKind::LBrace
                {
                    // Keep any immediately preceding whitespace attached to the suffix so
                    // formatting around `by {` is preserved verbatim.
                    let mut split_at = i;
                    while split_at > 0 && tokens[split_at - 1].kind == TokKind::Ws {
                        split_at -= 1;
                    }
                    return (&tokens[..split_at], &tokens[split_at..]);
                }
            }
            _ => {}
        }
        if !tokens[i].is_trivia() {
            prev_is_dot = tokens[i].kind == TokKind::Dot;
        }
        i += 1;
    }
    (tokens, &[])
}

/// Desugar a Pythonic contract expression (`requires`, `ensures`, `invariant`, `decreases`, `assert`)
/// into Dafny 4.11 syntax, leaving any raw Dafny constructs and `by { ... }` proof blocks untouched.
pub fn desugar_contract(raw: &str, ctx: &SpecTypeContext) -> String {
    let tokens = tokenize(raw);
    let (expr_tokens, proof_suffix) = split_by_proof_block(&tokens);

    let pass1 = desugar_syntax(expr_tokens, ctx);
    let final_expr = if ctx.option_paths.is_empty() {
        pass1
    } else {
        let active = HashSet::new();
        let pass2 = rewrite_flow(&pass1, &active, ctx);
        let has_nested_opt = ctx.option_paths.iter().any(|p| p.contains(".value."));
        if has_nested_opt {
            rewrite_flow(&pass2, &active, ctx)
        } else {
            pass2
        }
    };

    let mut result = render_tokens(&final_expr);
    if !proof_suffix.is_empty() {
        result.push_str(&render_tokens(proof_suffix));
    }
    result
}

// -----------------------------------------------------------------------------
// Pass 1: Syntactic Pythonic Desugaring
// -----------------------------------------------------------------------------

fn desugar_syntax(tokens: &[Tok], ctx: &SpecTypeContext) -> Vec<Tok> {
    let mut out: Vec<Tok> = Vec::with_capacity(tokens.len());
    let mut i = 0;
    let mut prev_is_dot = false;
    let mut in_case_pattern = false;

    while i < tokens.len() {
        let tok = &tokens[i];

        if tok.is_trivia() {
            out.push(tok.clone());
            i += 1;
            continue;
        }

        // Delimited groups `( ... )`, `[ ... ]`, `{ ... }`
        if matches!(
            tok.kind,
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace
        ) && let Some(close) = find_matching_delim(tokens, i)
        {
            out.push(tok.clone());
            let inner = desugar_syntax(&tokens[i + 1..close], ctx);
            out.extend(inner);
            out.push(tokens[close].clone());
            prev_is_dot = false;
            i = close + 1;
            continue;
        }

        // `<=>` -> `<==>`
        if tok.is_op("<=>") {
            out.push(Tok::new(TokKind::Op, "<==>"));
            prev_is_dot = false;
            i += 1;
            continue;
        }

        // Python floor division `a // b` -> `PyFloorDiv(a, b)`
        if tok.is_op("//") {
            if let Some((rhs_start, rhs_end)) = find_floor_div_rhs(tokens, i + 1)
                && let Some(lhs_tokens) = pop_floor_div_lhs(&mut out)
            {
                let rhs_tokens = desugar_syntax(&tokens[rhs_start..rhs_end], ctx);
                out.push(Tok::new(TokKind::Ident, "PyFloorDiv"));
                out.push(Tok::new(TokKind::LParen, "("));
                out.extend(lhs_tokens);
                out.push(Tok::new(TokKind::Comma, ","));
                out.push(Tok::new(TokKind::Ws, " "));
                out.extend(rhs_tokens);
                out.push(Tok::new(TokKind::RParen, ")"));
                prev_is_dot = false;
                i = rhs_end;
                continue;
            }
            out.push(tok.clone());
            prev_is_dot = false;
            i += 1;
            continue;
        }

        // `=>` -> `==>` (except inside `case ... =>` or Dafny lambdas like `i requires ... => ...`)
        if tok.is_op("=>") {
            if in_case_pattern || is_dafny_lambda_arrow(tokens, i) {
                out.push(tok.clone());
                in_case_pattern = false;
            } else {
                out.push(Tok::new(TokKind::Op, "==>"));
            }
            prev_is_dot = false;
            i += 1;
            continue;
        }

        if tok.kind == TokKind::Ident && !prev_is_dot {
            match tok.text.as_str() {
                "case" => {
                    in_case_pattern = true;
                    out.push(tok.clone());
                    prev_is_dot = false;
                    i += 1;
                    continue;
                }
                "True" => {
                    out.push(Tok::new(TokKind::Ident, "true"));
                    prev_is_dot = false;
                    i += 1;
                    continue;
                }
                "False" => {
                    out.push(Tok::new(TokKind::Ident, "false"));
                    prev_is_dot = false;
                    i += 1;
                    continue;
                }
                "and" => {
                    out.push(Tok::new(TokKind::Op, "&&"));
                    prev_is_dot = false;
                    i += 1;
                    continue;
                }
                "or" => {
                    out.push(Tok::new(TokKind::Op, "||"));
                    prev_is_dot = false;
                    i += 1;
                    continue;
                }
                "not" => {
                    // `not in` -> `!in`
                    if let Some(next_idx) = next_non_trivia(tokens, i + 1)
                        && tokens[next_idx].is_ident("in")
                    {
                        out.push(Tok::new(TokKind::Op, "!in"));
                        prev_is_dot = false;
                        i = next_idx + 1;
                        continue;
                    }
                    // Unary `not <expr>` -> `!<expr>` (or `!(<expr>)` when needed)
                    let mut op_start = i + 1;
                    while op_start < tokens.len() && tokens[op_start].kind == TokKind::Ws {
                        op_start += 1;
                    }
                    let op_end = find_not_operand_end(tokens, op_start);
                    let mut trimmed_end = op_end;
                    while trimmed_end > op_start && tokens[trimmed_end - 1].is_trivia() {
                        trimmed_end -= 1;
                    }
                    if trimmed_end > op_start {
                        let operand = desugar_syntax(&tokens[op_start..trimmed_end], ctx);
                        out.push(Tok::new(TokKind::Op, "!"));
                        if is_unary_atom(&operand) {
                            out.extend(operand);
                        } else {
                            out.push(Tok::new(TokKind::LParen, "("));
                            out.extend(operand);
                            out.push(Tok::new(TokKind::RParen, ")"));
                        }
                        prev_is_dot = false;
                        i = trimmed_end;
                        continue;
                    }
                }
                "is" => {
                    // `<expr> is None` -> `<expr>.None?`
                    // `<expr> is not None` -> `<expr>.Some?`
                    if let Some(next_idx) = next_non_trivia(tokens, i + 1) {
                        let matched = if tokens[next_idx].is_ident("None") {
                            Some(("None?", next_idx + 1))
                        } else if tokens[next_idx].is_ident("not")
                            && let Some(third_idx) = next_non_trivia(tokens, next_idx + 1)
                            && tokens[third_idx].is_ident("None")
                        {
                            Some(("Some?", third_idx + 1))
                        } else {
                            None
                        };
                        if let Some((disc, resume_i)) = matched {
                            attach_option_discriminator(&mut out, disc);
                            prev_is_dot = false;
                            i = resume_i;
                            continue;
                        }
                    }
                }
                "len" => {
                    if let Some((lparen, close)) = next_call_parens(tokens, i) {
                        let inner_raw = trim_ws_slice(&tokens[lparen + 1..close]);
                        let args = split_top_level_commas(inner_raw);
                        if args.len() == 1 && !args[0].is_empty() {
                            let inner = desugar_syntax(args[0], ctx);
                            out.push(Tok::new(TokKind::Op, "|"));
                            out.extend(inner);
                            out.push(Tok::new(TokKind::Op, "|"));
                            prev_is_dot = false;
                            i = close + 1;
                            continue;
                        }
                    }
                }
                "float" | "Decimal" => {
                    if let Some((lparen, close)) = next_call_parens(tokens, i) {
                        let inner_raw = trim_ws_slice(&tokens[lparen + 1..close]);
                        let args = split_top_level_commas(inner_raw);
                        if args.len() == 1 && !args[0].is_empty() {
                            if tok.text == "Decimal"
                                && args[0].len() == 1
                                && args[0][0].kind == TokKind::Str
                                && let Some(num) = parse_decimal_string_lit(&args[0][0].text)
                            {
                                out.push(Tok::new(TokKind::Number, num));
                                prev_is_dot = false;
                                i = close + 1;
                                continue;
                            }
                            let inner = desugar_syntax(args[0], ctx);
                            out.push(Tok::new(TokKind::LParen, "("));
                            out.push(Tok::new(TokKind::LParen, "("));
                            out.extend(inner);
                            out.push(Tok::new(TokKind::RParen, ")"));
                            out.push(Tok::new(TokKind::Ws, " "));
                            out.push(Tok::new(TokKind::Ident, "as"));
                            out.push(Tok::new(TokKind::Ws, " "));
                            out.push(Tok::new(TokKind::Ident, "real"));
                            out.push(Tok::new(TokKind::RParen, ")"));
                            prev_is_dot = false;
                            i = close + 1;
                            continue;
                        }
                    }
                }
                "implies" => {
                    if let Some((lparen, close)) = next_call_parens(tokens, i) {
                        let inner_raw = &tokens[lparen + 1..close];
                        let args = split_top_level_commas(inner_raw);
                        if args.len() == 2 {
                            let a = desugar_syntax(trim_ws_slice(args[0]), ctx);
                            let b = desugar_syntax(trim_ws_slice(args[1]), ctx);
                            out.push(Tok::new(TokKind::LParen, "("));
                            out.push(Tok::new(TokKind::LParen, "("));
                            out.extend(a);
                            out.push(Tok::new(TokKind::RParen, ")"));
                            out.push(Tok::new(TokKind::Ws, " "));
                            out.push(Tok::new(TokKind::Op, "==>"));
                            out.push(Tok::new(TokKind::Ws, " "));
                            out.push(Tok::new(TokKind::LParen, "("));
                            out.extend(b);
                            out.push(Tok::new(TokKind::RParen, ")"));
                            out.push(Tok::new(TokKind::RParen, ")"));
                            prev_is_dot = false;
                            i = close + 1;
                            continue;
                        }
                    }
                }
                "seq" => {
                    // Dafny `seq(len, i => expr)` / `seq(len, i requires ... => expr)`:
                    // preserve lambda `=>` in the second argument while still desugaring other tokens.
                    if let Some((lparen, close)) = next_call_parens(tokens, i) {
                        let args = split_top_level_commas(&tokens[lparen + 1..close]);
                        if args.len() == 2 {
                            out.push(tok.clone());
                            out.push(tokens[lparen].clone());
                            out.extend(desugar_syntax(args[0], ctx));
                            out.push(Tok::new(TokKind::Comma, ","));
                            out.extend(desugar_seq_lambda_arg(args[1], ctx));
                            out.push(tokens[close].clone());
                            prev_is_dot = false;
                            i = close + 1;
                            continue;
                        }
                    }
                }
                "all" | "any" => {
                    if let Some((lparen, close)) = next_call_parens(tokens, i)
                        && let Some(quant_toks) = try_desugar_generator_quantifier(
                            tok.text == "all",
                            &tokens[lparen + 1..close],
                            ctx,
                        )
                    {
                        out.extend(quant_toks);
                        prev_is_dot = false;
                        i = close + 1;
                        continue;
                    }
                }
                _ => {
                    // Tuple indexing `v[0]` -> `v.0` when `v` is a known tuple variable.
                    if ctx.tuple_vars.contains(&tok.text)
                        && tokens
                            .get(i + 1)
                            .is_some_and(|t| t.kind == TokKind::LBracket)
                        && let Some(close) = find_matching_delim(tokens, i + 1)
                    {
                        let inner = trim_ws_slice(&tokens[i + 2..close]);
                        if inner.len() == 1
                            && inner[0].kind == TokKind::Number
                            && inner[0].text.bytes().all(|b| b.is_ascii_digit())
                        {
                            out.push(tok.clone());
                            out.push(Tok::new(TokKind::Dot, "."));
                            out.push(inner[0].clone());
                            prev_is_dot = false;
                            i = close + 1;
                            continue;
                        }
                    }
                }
            }
        }

        prev_is_dot = tok.kind == TokKind::Dot;
        out.push(tok.clone());
        i += 1;
    }

    out
}

fn is_dafny_lambda_arrow(tokens: &[Tok], arrow_idx: usize) -> bool {
    // Check if `requires` appears at the same nesting level before `arrow_idx`
    // (e.g. `i requires 0 <= i < |xs| => xs[i]`), stopping at commas/semicolons.
    let mut scan = arrow_idx;
    while scan > 0 {
        scan -= 1;
        match tokens[scan].kind {
            TokKind::RParen | TokKind::RBracket | TokKind::RBrace => {
                if let Some(open) = find_matching_open_backward(tokens, scan) {
                    scan = open;
                    continue;
                }
                break;
            }
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace | TokKind::Comma => break,
            TokKind::Other if tokens[scan].text == ";" => break,
            TokKind::Ident if tokens[scan].text == "requires" => return true,
            _ => {}
        }
    }
    false
}

fn desugar_seq_lambda_arg(tokens: &[Tok], ctx: &SpecTypeContext) -> Vec<Tok> {
    // Preserve the top-level lambda `=>` in `seq(len, i [requires ...] => body)` while
    // desugaring the precondition and body normally.
    let mut i = 0;
    while i < tokens.len() {
        match tokens[i].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    continue;
                }
            }
            TokKind::Op if tokens[i].text == "=>" => {
                let mut out = desugar_syntax(&tokens[..i], ctx);
                out.push(tokens[i].clone());
                out.extend(desugar_syntax(&tokens[i + 1..], ctx));
                return out;
            }
            _ => {}
        }
        i += 1;
    }
    desugar_syntax(tokens, ctx)
}

fn next_call_parens(tokens: &[Tok], ident_idx: usize) -> Option<(usize, usize)> {
    let next_idx = next_non_trivia(tokens, ident_idx + 1)?;
    if tokens[next_idx].kind != TokKind::LParen {
        return None;
    }
    let close = find_matching_delim(tokens, next_idx)?;
    Some((next_idx, close))
}

fn parse_decimal_string_lit(lit: &str) -> Option<String> {
    let inner = lit.strip_prefix('"')?.strip_suffix('"')?.trim();
    if inner.is_empty() {
        return None;
    }
    let (sign, rest) = if let Some(r) = inner.strip_prefix('-') {
        ("-", r)
    } else if let Some(r) = inner.strip_prefix('+') {
        ("", r)
    } else {
        ("", inner)
    };
    if rest.is_empty() {
        return None;
    }
    if let Some((whole, frac)) = rest.split_once('.') {
        if !whole.is_empty()
            && !frac.is_empty()
            && whole.bytes().all(|b| b.is_ascii_digit())
            && frac.bytes().all(|b| b.is_ascii_digit())
        {
            return Some(format!("{sign}{whole}.{frac}"));
        }
        None
    } else if rest.bytes().all(|b| b.is_ascii_digit()) {
        Some(format!("{sign}{rest}.0"))
    } else {
        None
    }
}

fn find_not_operand_end(tokens: &[Tok], start: usize) -> usize {
    let mut i = start;
    let mut prev_is_dot = false;
    while i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    prev_is_dot = false;
                    continue;
                }
            }
            TokKind::Comma => break,
            TokKind::Other if tok.text == ";" => break,
            TokKind::Op
                if matches!(
                    tok.text.as_str(),
                    "&&" | "||" | "==>" | "<==>" | "=>" | "<=>" | "::"
                ) =>
            {
                break;
            }
            TokKind::Ident
                if !prev_is_dot
                    && matches!(tok.text.as_str(), "and" | "or" | "for" | "then" | "else") =>
            {
                break;
            }
            _ => {}
        }
        if !tok.is_trivia() {
            prev_is_dot = tok.kind == TokKind::Dot;
        }
        i += 1;
    }
    i
}

/// Returns true if `tokens` is a single unary/postfix atom that does not need extra parens after `!`.
fn is_unary_atom(tokens: &[Tok]) -> bool {
    let t = trim_ws_slice(tokens);
    if t.is_empty() {
        return false;
    }
    let mut i = 0;
    // Allow leading `!` (e.g. `!!x`)
    while i < t.len() && t[i].is_op("!") {
        i += 1;
        while i < t.len() && t[i].kind == TokKind::Ws {
            i += 1;
        }
    }
    if i >= t.len() {
        return false;
    }

    // Atomic base
    match t[i].kind {
        TokKind::Ident
            if !matches!(
                t[i].text.as_str(),
                "forall" | "exists" | "if" | "match" | "var"
            ) =>
        {
            i += 1;
        }
        TokKind::Number | TokKind::Str | TokKind::Char => {
            i += 1;
        }
        TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
            let Some(close) = find_matching_delim(t, i) else {
                return false;
            };
            i = close + 1;
        }
        TokKind::Op if t[i].text == "|" => {
            // Length expression `|...|`
            let mut j = i + 1;
            let mut found = None;
            while j < t.len() {
                if matches!(
                    t[j].kind,
                    TokKind::LParen | TokKind::LBracket | TokKind::LBrace
                ) && let Some(c) = find_matching_delim(t, j)
                {
                    j = c + 1;
                    continue;
                }
                if t[j].is_op("|") {
                    found = Some(j);
                    break;
                }
                j += 1;
            }
            let Some(close) = found else {
                return false;
            };
            i = close + 1;
        }
        _ => return false,
    }

    // Zero or more postfix suffixes: `.ident`, `.0`, `(...)`, `[...]`
    while i < t.len() {
        if t[i].kind == TokKind::Dot {
            i += 1;
            if i < t.len() && matches!(t[i].kind, TokKind::Ident | TokKind::Number) {
                i += 1;
                continue;
            }
            return false;
        }
        if matches!(t[i].kind, TokKind::LParen | TokKind::LBracket)
            && let Some(close) = find_matching_delim(t, i)
        {
            i = close + 1;
            continue;
        }
        return false;
    }

    true
}

fn is_lower_prec_boundary_before_is(tok: &Tok) -> bool {
    matches!(
        tok.kind,
        TokKind::LParen | TokKind::LBracket | TokKind::LBrace | TokKind::Comma
    ) || (tok.kind == TokKind::Other && tok.text == ";")
        || (tok.kind == TokKind::Op
            && matches!(
                tok.text.as_str(),
                "&&" | "||"
                    | "==>"
                    | "<==>"
                    | "=>"
                    | "<=>"
                    | "::"
                    | "=="
                    | "!="
                    | "<"
                    | "<="
                    | ">"
                    | ">="
                    | "!"
                    | "|"
                    | "!in"
            ))
        || (tok.kind == TokKind::Ident
            && matches!(tok.text.as_str(), "if" | "then" | "else" | "in" | "return"))
}

fn is_non_value_keyword(ident: &str) -> bool {
    matches!(
        ident,
        "and"
            | "or"
            | "not"
            | "in"
            | "is"
            | "if"
            | "then"
            | "else"
            | "match"
            | "case"
            | "forall"
            | "exists"
            | "requires"
            | "ensures"
            | "invariant"
            | "decreases"
            | "True"
            | "False"
            | "None"
            | "true"
            | "false"
            | "by"
            | "return"
            | "assert"
            | "var"
    )
}

fn is_arith_value_end(tok: &Tok) -> bool {
    match tok.kind {
        TokKind::Number | TokKind::RParen | TokKind::RBracket => true,
        TokKind::Op => tok.text == "|",
        TokKind::Ident => !is_non_value_keyword(&tok.text),
        _ => false,
    }
}

fn is_floor_div_position(prev_tokens: &[Tok], input: &str, after_slashes: usize) -> bool {
    // Must be preceded on the same line by an arithmetic value-ending token.
    let mut prev_val = false;
    for tok in prev_tokens.iter().rev() {
        match tok.kind {
            TokKind::Ws => {
                if tok.text.contains('\n') {
                    return false;
                }
            }
            TokKind::Comment => return false,
            _ => {
                prev_val = is_arith_value_end(tok);
                break;
            }
        }
    }
    if !prev_val {
        return false;
    }

    // Must be followed on the same line by an arithmetic operand start.
    let bytes = input.as_bytes();
    let mut j = after_slashes;
    while j < bytes.len() && matches!(bytes[j], b' ' | b'\t') {
        j += 1;
    }
    if j >= bytes.len() || matches!(bytes[j], b'\n' | b'\r') {
        return false;
    }
    let b = bytes[j];
    if b.is_ascii_digit() || matches!(b, b'(' | b'|' | b'-' | b'+') {
        return true;
    }
    if is_ident_start(b) {
        let start = j;
        j += 1;
        while j < bytes.len() && is_ident_cont(bytes[j]) {
            j += 1;
        }
        let ident = &input[start..j];
        return !is_non_value_keyword(ident);
    }
    false
}

fn find_matching_pipe_backward(tokens: &[Tok], close_idx: usize) -> Option<usize> {
    if close_idx == 0 || !tokens[close_idx].is_op("|") {
        return None;
    }
    let mut idx = close_idx - 1;
    loop {
        match tokens[idx].kind {
            TokKind::RParen | TokKind::RBracket | TokKind::RBrace => {
                idx = find_matching_open_backward(tokens, idx)?;
            }
            TokKind::Op if tokens[idx].text == "|" => return Some(idx),
            _ => {}
        }
        if idx == 0 {
            return None;
        }
        idx -= 1;
    }
}

fn find_matching_pipe_forward(tokens: &[Tok], open_idx: usize) -> Option<usize> {
    if !tokens.get(open_idx).is_some_and(|t| t.is_op("|")) {
        return None;
    }
    let mut idx = open_idx + 1;
    while idx < tokens.len() {
        match tokens[idx].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                idx = find_matching_delim(tokens, idx)? + 1;
                continue;
            }
            TokKind::Op if tokens[idx].text == "|" => return Some(idx),
            _ => {}
        }
        idx += 1;
    }
    None
}

fn find_prev_arith_factor_start(tokens: &[Tok], end_exclusive: usize) -> Option<usize> {
    let mut cursor = end_exclusive;
    while cursor > 0 && tokens[cursor - 1].kind == TokKind::Ws {
        cursor -= 1;
    }
    if cursor == 0 {
        return None;
    }
    // Walk backward over a single postfix atom chain (e.g. `self.xs[0]`, `f(x)`, `(a + b)`, `|xs|`).
    loop {
        if cursor == 0 {
            return None;
        }
        let last_idx = cursor - 1;
        match tokens[last_idx].kind {
            TokKind::RParen | TokKind::RBracket => {
                let open = find_matching_open_backward(tokens, last_idx)?;
                cursor = open;
                if cursor > 0
                    && matches!(
                        tokens[cursor - 1].kind,
                        TokKind::Ident | TokKind::RParen | TokKind::RBracket
                    )
                {
                    continue;
                }
                break;
            }
            TokKind::Op if tokens[last_idx].text == "|" => {
                let open = find_matching_pipe_backward(tokens, last_idx)?;
                cursor = open;
                break;
            }
            TokKind::Ident | TokKind::Number => {
                cursor = last_idx;
                if cursor >= 2 && tokens[cursor - 1].kind == TokKind::Dot {
                    cursor -= 1;
                    continue;
                }
                break;
            }
            _ => return None,
        }
    }
    // Include leading unary `-` / `+` when not preceded by a value-ending token.
    while let Some(prev_i) = prev_non_trivia(tokens, cursor) {
        if tokens[prev_i].is_op("-") || tokens[prev_i].is_op("+") {
            let is_unary = match prev_non_trivia(tokens, prev_i) {
                None => true,
                Some(before_sign) => !is_arith_value_end(&tokens[before_sign]),
            };
            if is_unary {
                cursor = prev_i;
                continue;
            }
        }
        break;
    }
    Some(cursor)
}

fn pop_floor_div_lhs(out: &mut Vec<Tok>) -> Option<Vec<Tok>> {
    let orig_len = out.len();
    let mut end = orig_len;
    while end > 0 && out[end - 1].kind == TokKind::Ws {
        end -= 1;
    }
    let mut start = find_prev_arith_factor_start(out, end)?;
    // Python `//` has the same left-associative precedence as `*`, `/`, `%`.
    while let Some(prev_op) = prev_non_trivia(out, start) {
        if (out[prev_op].is_op("*") || out[prev_op].is_op("/") || out[prev_op].is_op("%"))
            && let Some(prev_start) = find_prev_arith_factor_start(out, prev_op)
        {
            start = prev_start;
            continue;
        }
        break;
    }
    out.truncate(end);
    let lhs = out.split_off(start);
    Some(trim_ws_slice(&lhs).to_vec())
}

fn find_floor_div_rhs(tokens: &[Tok], start_after_op: usize) -> Option<(usize, usize)> {
    let mut i = start_after_op;
    while i < tokens.len() && tokens[i].kind == TokKind::Ws {
        i += 1;
    }
    if i >= tokens.len() {
        return None;
    }
    let rhs_start = i;
    // Optional leading unary `-` / `+`
    while i < tokens.len() && (tokens[i].is_op("-") || tokens[i].is_op("+")) {
        i += 1;
        while i < tokens.len() && tokens[i].kind == TokKind::Ws {
            i += 1;
        }
    }
    if i >= tokens.len() {
        return None;
    }
    // Atomic base
    match tokens[i].kind {
        TokKind::LParen => {
            i = find_matching_delim(tokens, i)? + 1;
        }
        TokKind::Op if tokens[i].text == "|" => {
            i = find_matching_pipe_forward(tokens, i)? + 1;
        }
        TokKind::Ident | TokKind::Number => {
            i += 1;
        }
        _ => return None,
    }
    // Zero or more postfix suffixes: `.ident`, `.0`, `(...)`, `[...]`
    loop {
        if i >= tokens.len() {
            break;
        }
        match tokens[i].kind {
            TokKind::Dot => {
                if let Some(next_i) = next_non_trivia(tokens, i + 1)
                    && matches!(tokens[next_i].kind, TokKind::Ident | TokKind::Number)
                {
                    i = next_i + 1;
                    continue;
                }
                break;
            }
            TokKind::LParen | TokKind::LBracket => {
                let Some(close) = find_matching_delim(tokens, i) else {
                    break;
                };
                i = close + 1;
            }
            _ => break,
        }
    }
    Some((rhs_start, i))
}

fn find_matching_open_backward(tokens: &[Tok], close_idx: usize) -> Option<usize> {
    let (close_k, open_k) = match tokens.get(close_idx)?.kind {
        TokKind::RParen => (TokKind::RParen, TokKind::LParen),
        TokKind::RBracket => (TokKind::RBracket, TokKind::LBracket),
        TokKind::RBrace => (TokKind::RBrace, TokKind::LBrace),
        _ => return None,
    };
    let mut depth = 0usize;
    let mut idx = close_idx;
    loop {
        if tokens[idx].kind == close_k {
            depth += 1;
        } else if tokens[idx].kind == open_k {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
        if idx == 0 {
            return None;
        }
        idx -= 1;
    }
}

/// Attach `.None?` or `.Some?` to the expression at the end of `out`, avoiding extra parens
/// for simple identifiers, dotted paths, calls, subscripts, and parenthesized expressions.
fn attach_option_discriminator(out: &mut Vec<Tok>, disc: &str) {
    while out.last().is_some_and(|t| t.kind == TokKind::Ws) {
        out.pop();
    }
    if out.is_empty() {
        out.push(Tok::new(TokKind::Dot, "."));
        out.push(Tok::pythonic_disc(disc));
        return;
    }

    // Walk backward across a postfix chain (e.g. `self.foo`, `xs[i].bar`, `f(x)`, `(expr)`).
    let mut cursor = out.len();
    let mut valid_postfix = true;
    loop {
        if cursor == 0 {
            valid_postfix = false;
            break;
        }
        let last_idx = cursor - 1;
        match out[last_idx].kind {
            TokKind::RParen | TokKind::RBracket => {
                let Some(open) = find_matching_open_backward(out, last_idx) else {
                    valid_postfix = false;
                    break;
                };
                cursor = open;
                // If preceded by an identifier/dot/closing-delim without space, continue chain.
                if cursor > 0
                    && matches!(
                        out[cursor - 1].kind,
                        TokKind::Ident | TokKind::RParen | TokKind::RBracket
                    )
                {
                    continue;
                }
                break;
            }
            TokKind::Ident | TokKind::Number => {
                cursor = last_idx;
                if cursor >= 2 && out[cursor - 1].kind == TokKind::Dot {
                    cursor -= 1;
                    continue;
                }
                break;
            }
            _ => {
                valid_postfix = false;
                break;
            }
        }
    }

    let clean_postfix = valid_postfix
        && match prev_non_trivia(out, cursor) {
            None => true,
            Some(prev_i) => is_lower_prec_boundary_before_is(&out[prev_i]),
        };

    if clean_postfix {
        out.push(Tok::new(TokKind::Dot, "."));
        out.push(Tok::pythonic_disc(disc));
        return;
    }

    // Otherwise wrap the LHS operand back to the nearest lower-precedence boundary.
    let mut expr_start = out.len();
    let mut scan = out.len();
    while scan > 0 {
        scan -= 1;
        match out[scan].kind {
            TokKind::RParen | TokKind::RBracket | TokKind::RBrace => {
                if let Some(open) = find_matching_open_backward(out, scan) {
                    scan = open;
                    expr_start = scan;
                    continue;
                }
            }
            _ if is_lower_prec_boundary_before_is(&out[scan]) => {
                break;
            }
            _ => {
                expr_start = scan;
            }
        }
    }
    while expr_start < out.len() && out[expr_start].kind == TokKind::Ws {
        expr_start += 1;
    }
    out.insert(expr_start, Tok::new(TokKind::LParen, "("));
    out.push(Tok::new(TokKind::RParen, ")"));
    out.push(Tok::new(TokKind::Dot, "."));
    out.push(Tok::pythonic_disc(disc));
}

fn try_desugar_generator_quantifier(
    is_forall: bool,
    inner: &[Tok],
    ctx: &SpecTypeContext,
) -> Option<Vec<Tok>> {
    // Find first top-level `for`
    let mut for_pos = None;
    let mut i = 0;
    let mut prev_is_dot = false;
    while i < inner.len() {
        match inner[i].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                let close = find_matching_delim(inner, i)?;
                i = close + 1;
                prev_is_dot = false;
                continue;
            }
            TokKind::Ident if !prev_is_dot && inner[i].text == "for" => {
                for_pos = Some(i);
                break;
            }
            _ => {}
        }
        if !inner[i].is_trivia() {
            prev_is_dot = inner[i].kind == TokKind::Dot;
        }
        i += 1;
    }
    let for_pos = for_pos?;
    let body_raw = trim_ws_slice(&inner[..for_pos]);
    if body_raw.is_empty() {
        return None;
    }

    // Parse bound variable(s) between `for` and `in`.
    let mut in_pos = None;
    let mut j = for_pos + 1;
    let mut bound_vars: Vec<String> = Vec::new();
    while j < inner.len() {
        if inner[j].is_ident("in") {
            in_pos = Some(j);
            break;
        }
        if inner[j].kind == TokKind::Ident {
            bound_vars.push(inner[j].text.clone());
        } else if !matches!(inner[j].kind, TokKind::Ws | TokKind::Comma) {
            return None;
        }
        j += 1;
    }
    let in_pos = in_pos?;
    if bound_vars.is_empty() {
        return None;
    }

    // Check for optional trailing top-level filter `if <cond>` (without a matching `else`).
    let after_in = trim_ws_slice(&inner[in_pos + 1..]);
    let (iter_raw, filter_raw) = split_generator_filter(after_in);
    if iter_raw.is_empty() {
        return None;
    }

    let var_text = bound_vars.join(", ");
    let child_ctx = ctx.without_bound_vars(&bound_vars);

    // Build domain string: `range(n)`, `range(a, b)`, or `<var> in <iter>`.
    let domain_str = if bound_vars.len() == 1
        && iter_raw.first().is_some_and(|t| t.is_ident("range"))
        && let Some((lparen, close)) = next_call_parens(iter_raw, 0)
        && close + 1 == iter_raw.len()
    {
        let range_args = split_top_level_commas(&iter_raw[lparen + 1..close]);
        if range_args.len() == 1 {
            let n = render_tokens(&desugar_syntax(trim_ws_slice(range_args[0]), ctx));
            format!("0 <= {var_text} < {n}")
        } else if range_args.len() == 2 {
            let a = render_tokens(&desugar_syntax(trim_ws_slice(range_args[0]), ctx));
            let b = render_tokens(&desugar_syntax(trim_ws_slice(range_args[1]), ctx));
            format!("{a} <= {var_text} < {b}")
        } else {
            return None;
        }
    } else {
        let iter_s = render_tokens(&desugar_syntax(iter_raw, ctx));
        format!("{var_text} in {iter_s}")
    };

    let body_s = render_tokens(&desugar_syntax(body_raw, &child_ctx));
    let full_domain = if let Some(f_raw) = filter_raw {
        let f_s = render_tokens(&desugar_syntax(f_raw, &child_ctx));
        format!("{domain_str} && ({f_s})")
    } else {
        domain_str
    };

    let quant_str = if is_forall {
        format!("(forall {var_text} :: {full_domain} ==> ({body_s}))")
    } else {
        format!("(exists {var_text} :: {full_domain} && ({body_s}))")
    };
    Some(tokenize(&quant_str))
}

fn split_generator_filter(tokens: &[Tok]) -> (&[Tok], Option<&[Tok]>) {
    let mut i = 0;
    let mut prev_is_dot = false;
    while i < tokens.len() {
        match tokens[i].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    prev_is_dot = false;
                    continue;
                }
            }
            TokKind::Ident if !prev_is_dot && tokens[i].text == "if" => {
                // Only treat as generator filter if there is no matching top-level `else`
                // (so ternary `a if c else b` as iter expression isn't split).
                let has_else = has_top_level_ident(&tokens[i + 1..], "else");
                if !has_else {
                    return (
                        trim_ws_slice(&tokens[..i]),
                        Some(trim_ws_slice(&tokens[i + 1..])),
                    );
                }
            }
            _ => {}
        }
        if !tokens[i].is_trivia() {
            prev_is_dot = tokens[i].kind == TokKind::Dot;
        }
        i += 1;
    }
    (tokens, None)
}

fn has_top_level_ident(tokens: &[Tok], target: &str) -> bool {
    let mut i = 0;
    let mut prev_is_dot = false;
    while i < tokens.len() {
        match tokens[i].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    prev_is_dot = false;
                    continue;
                }
            }
            TokKind::Ident if !prev_is_dot && tokens[i].text == target => return true,
            _ => {}
        }
        if !tokens[i].is_trivia() {
            prev_is_dot = tokens[i].kind == TokKind::Dot;
        }
        i += 1;
    }
    false
}

// -----------------------------------------------------------------------------
// Pass 2: Flow-Sensitive Option `.value` Unwrapping
// -----------------------------------------------------------------------------

fn find_top_level_op(tokens: &[Tok], op: &str) -> Option<usize> {
    let mut i = 0;
    let mut prev_is_dot = false;
    let mut if_cond_depth = 0usize;
    while i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    prev_is_dot = false;
                    continue;
                }
            }
            TokKind::Ident if !prev_is_dot && matches!(tok.text.as_str(), "forall" | "exists") => {
                // Quantifiers bind to the end of the enclosing delimiter scope.
                break;
            }
            TokKind::Ident if !prev_is_dot && tok.text == "if" => {
                if_cond_depth += 1;
            }
            TokKind::Ident if !prev_is_dot && tok.text == "then" => {
                if_cond_depth = if_cond_depth.saturating_sub(1);
            }
            TokKind::Op if if_cond_depth == 0 && tok.text == op => {
                return Some(i);
            }
            _ => {}
        }
        if !tok.is_trivia() {
            prev_is_dot = tok.kind == TokKind::Dot;
        }
        i += 1;
    }
    None
}

fn split_all_top_level_op<'a>(tokens: &'a [Tok], op: &str) -> Vec<&'a [Tok]> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut i = 0;
    let mut prev_is_dot = false;
    let mut if_cond_depth = 0usize;
    while i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                if let Some(close) = find_matching_delim(tokens, i) {
                    i = close + 1;
                    prev_is_dot = false;
                    continue;
                }
            }
            TokKind::Ident if !prev_is_dot && matches!(tok.text.as_str(), "forall" | "exists") => {
                break;
            }
            TokKind::Ident if !prev_is_dot && tok.text == "if" => {
                if_cond_depth += 1;
            }
            TokKind::Ident if !prev_is_dot && tok.text == "then" => {
                if_cond_depth = if_cond_depth.saturating_sub(1);
            }
            TokKind::Op if if_cond_depth == 0 && tok.text == op => {
                parts.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        if !tok.is_trivia() {
            prev_is_dot = tok.kind == TokKind::Dot;
        }
        i += 1;
    }
    parts.push(&tokens[start..]);
    parts
}

/// Extract all paths in `ctx.option_paths` guaranteed to be `Some` when `tokens` holds.
fn extract_guaranteed_some(tokens: &[Tok], ctx: &SpecTypeContext) -> HashSet<String> {
    let mut out = HashSet::new();
    collect_guaranteed_some(tokens, ctx, &mut out);
    out
}

fn collect_guaranteed_some(tokens: &[Tok], ctx: &SpecTypeContext, out: &mut HashSet<String>) {
    let t = trim_ws_slice(tokens);
    if t.is_empty() {
        return;
    }
    // Strip outer balanced parens `(inner)`
    if t[0].kind == TokKind::LParen
        && let Some(close) = find_matching_delim(t, 0)
        && close + 1 == t.len()
    {
        collect_guaranteed_some(&t[1..close], ctx, out);
        return;
    }
    // Never extract from `<==>`, `==>`, or `||` at top level.
    if find_top_level_op(t, "<==>").is_some()
        || find_top_level_op(t, "==>").is_some()
        || find_top_level_op(t, "||").is_some()
    {
        return;
    }
    // Conjunction `a && b && ...`: union of all conjuncts.
    let conj = split_all_top_level_op(t, "&&");
    if conj.len() > 1 {
        for c in conj {
            collect_guaranteed_some(c, ctx, out);
        }
        return;
    }

    // `!p.None?` or `!(p.None?)`
    if t[0].is_op("!") {
        let rest = trim_ws_slice(&t[1..]);
        let unwrapped = if rest.first().is_some_and(|x| x.kind == TokKind::LParen)
            && let Some(close) = find_matching_delim(rest, 0)
            && close + 1 == rest.len()
        {
            trim_ws_slice(&rest[1..close])
        } else {
            rest
        };
        if let Some(path) = match_path_with_suffix(unwrapped, "None?")
            && ctx.option_paths.contains(&path)
        {
            out.insert(path);
        }
        return;
    }

    // `p.Some?`
    if let Some(path) = match_path_with_suffix(t, "Some?")
        && ctx.option_paths.contains(&path)
    {
        out.insert(path);
    }
}

/// Match a pure dotted path ending in `.<suffix>` (e.g., `self.foo.Some?` -> `Some("self.foo")`)
/// that originated from Pythonic `is not None` / `is None` syntax.
fn match_path_with_suffix(tokens: &[Tok], suffix: &str) -> Option<String> {
    if tokens.len() < 3 {
        return None;
    }
    let last = tokens.last()?;
    if !last.is_ident(suffix) || !last.from_pythonic_is {
        return None;
    }
    if tokens[tokens.len() - 2].kind != TokKind::Dot {
        return None;
    }
    let prefix = &tokens[..tokens.len() - 2];
    let mut path = String::new();
    for (idx, tok) in prefix.iter().enumerate() {
        if idx % 2 == 0 {
            if tok.kind != TokKind::Ident {
                return None;
            }
            path.push_str(&tok.text);
        } else {
            if tok.kind != TokKind::Dot {
                return None;
            }
            path.push('.');
        }
    }
    if path.is_empty() || prefix.len().is_multiple_of(2) {
        return None;
    }
    Some(path)
}

fn rewrite_flow(tokens: &[Tok], active: &HashSet<String>, ctx: &SpecTypeContext) -> Vec<Tok> {
    // 1. `<==>` (lowest precedence)
    let iff_parts = split_all_top_level_op(tokens, "<==>");
    if iff_parts.len() > 1 {
        let mut out = Vec::with_capacity(tokens.len());
        for (idx, part) in iff_parts.iter().enumerate() {
            if idx > 0 {
                out.push(Tok::new(TokKind::Op, "<==>"));
            }
            out.extend(rewrite_flow(part, active, ctx));
        }
        return out;
    }

    // 2. `==>` (right-associative: split at first top-level `==>`)
    if let Some(imp_pos) = find_top_level_op(tokens, "==>") {
        let lhs = rewrite_flow(&tokens[..imp_pos], active, ctx);
        let mut rhs_active = active.clone();
        rhs_active.extend(extract_guaranteed_some(&lhs, ctx));
        let rhs = rewrite_flow(&tokens[imp_pos + 1..], &rhs_active, ctx);
        let mut out = Vec::with_capacity(tokens.len() + 4);
        out.extend(lhs);
        out.push(tokens[imp_pos].clone());
        out.extend(rhs);
        return out;
    }

    // 3. `||`
    let or_parts = split_all_top_level_op(tokens, "||");
    if or_parts.len() > 1 {
        let mut out = Vec::with_capacity(tokens.len());
        for (idx, part) in or_parts.iter().enumerate() {
            if idx > 0 {
                out.push(Tok::new(TokKind::Op, "||"));
            }
            out.extend(rewrite_flow(part, active, ctx));
        }
        return out;
    }

    // 4. `&&` (left-to-right flow)
    let and_parts = split_all_top_level_op(tokens, "&&");
    if and_parts.len() > 1 {
        let mut out = Vec::with_capacity(tokens.len() + 4);
        let mut cur_active = active.clone();
        for (idx, part) in and_parts.iter().enumerate() {
            if idx > 0 {
                out.push(Tok::new(TokKind::Op, "&&"));
            }
            let rewritten = rewrite_flow(part, &cur_active, ctx);
            cur_active.extend(extract_guaranteed_some(&rewritten, ctx));
            out.extend(rewritten);
        }
        return out;
    }

    // 5. Leaf expression (may contain quantifiers, `if ... then ... else ...`, `match`, parens, etc.)
    rewrite_leaf(tokens, active, ctx)
}

fn find_top_level_if_then_else(tokens: &[Tok], if_idx: usize) -> Option<(usize, usize)> {
    let mut i = if_idx + 1;
    let mut depth = 0usize;
    let mut then_pos = None;
    let mut prev_is_dot = false;
    while i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                let close = find_matching_delim(tokens, i)?;
                i = close + 1;
                prev_is_dot = false;
                continue;
            }
            TokKind::Ident if !prev_is_dot => match tok.text.as_str() {
                "if" => depth += 1,
                "then" if depth == 0 && then_pos.is_none() => then_pos = Some(i),
                "else" => {
                    if depth == 0 {
                        return Some((then_pos?, i));
                    }
                    depth -= 1;
                }
                _ => {}
            },
            _ => {}
        }
        if !tok.is_trivia() {
            prev_is_dot = tok.kind == TokKind::Dot;
        }
        i += 1;
    }
    None
}

fn rewrite_leaf(tokens: &[Tok], active: &HashSet<String>, ctx: &SpecTypeContext) -> Vec<Tok> {
    let mut out: Vec<Tok> = Vec::with_capacity(tokens.len());
    let mut i = 0;
    let mut prev_is_dot = false;
    let mut in_case_pattern = false;
    let mut current_active = active.clone();

    while i < tokens.len() {
        let tok = &tokens[i];

        if tok.is_trivia() {
            out.push(tok.clone());
            i += 1;
            continue;
        }

        // Quantifier `forall <vars> :: <body>` / `exists <vars> :: <body>`
        if tok.kind == TokKind::Ident
            && !prev_is_dot
            && matches!(tok.text.as_str(), "forall" | "exists")
            && let Some(sep_pos) = find_quantifier_sep(tokens, i + 1)
        {
            let bound = extract_quantifier_bound_vars(&tokens[i + 1..sep_pos]);
            let child_active = remove_bound_from_active(&current_active, &bound);
            let child_ctx = ctx.without_bound_vars(&bound);
            out.extend_from_slice(&tokens[i..=sep_pos]);
            out.extend(rewrite_flow(
                &tokens[sep_pos + 1..],
                &child_active,
                &child_ctx,
            ));
            return out;
        }

        // `if <cond> then <then_br> else <else_br>`
        if tok.kind == TokKind::Ident
            && !prev_is_dot
            && tok.text == "if"
            && let Some((then_pos, else_pos)) = find_top_level_if_then_else(tokens, i)
        {
            let cond_out = rewrite_flow(&tokens[i + 1..then_pos], &current_active, ctx);
            let mut then_active = current_active.clone();
            then_active.extend(extract_guaranteed_some(&cond_out, ctx));
            let then_out = rewrite_flow(&tokens[then_pos + 1..else_pos], &then_active, ctx);
            let else_out = rewrite_flow(&tokens[else_pos + 1..], &current_active, ctx);
            out.push(tok.clone());
            out.extend(cond_out);
            out.push(tokens[then_pos].clone());
            out.extend(then_out);
            out.push(tokens[else_pos].clone());
            out.extend(else_out);
            return out;
        }

        // Track `case <pat> =>` inside `match` so pattern binders are not unwrapped and shadow outer vars.
        if tok.kind == TokKind::Ident && !prev_is_dot && tok.text == "case" {
            in_case_pattern = true;
            current_active = active.clone();
            out.push(tok.clone());
            prev_is_dot = false;
            i += 1;
            continue;
        }
        if in_case_pattern {
            if tok.is_op("=>") {
                in_case_pattern = false;
                out.push(tok.clone());
                prev_is_dot = false;
                i += 1;
                continue;
            }
            if tok.kind == TokKind::LParen
                && let Some(close) = find_matching_delim(tokens, i)
            {
                let bound: Vec<String> = tokens[i + 1..close]
                    .iter()
                    .filter(|t| t.kind == TokKind::Ident)
                    .map(|t| t.text.clone())
                    .collect();
                current_active = remove_bound_from_active(&current_active, &bound);
                out.extend_from_slice(&tokens[i..=close]);
                prev_is_dot = false;
                i = close + 1;
                continue;
            }
            out.push(tok.clone());
            prev_is_dot = tok.kind == TokKind::Dot;
            i += 1;
            continue;
        }

        // Preserve bare option paths inside `Some(p)`, `StrOrNone(p)`, `IsEmptyOrNone(p)`.
        if tok.kind == TokKind::Ident
            && !prev_is_dot
            && matches!(tok.text.as_str(), "Some" | "StrOrNone" | "IsEmptyOrNone")
            && let Some((lparen, close)) = next_call_parens(tokens, i)
        {
            let inner = trim_ws_slice(&tokens[lparen + 1..close]);
            let is_bare_active_path =
                extract_dotted_path(inner).is_some_and(|p| current_active.contains(&p));
            out.extend_from_slice(&tokens[i..=lparen]);
            if is_bare_active_path {
                out.extend_from_slice(&tokens[lparen + 1..close]);
            } else {
                out.extend(rewrite_flow(
                    &tokens[lparen + 1..close],
                    &current_active,
                    ctx,
                ));
            }
            out.push(tokens[close].clone());
            prev_is_dot = false;
            i = close + 1;
            continue;
        }

        // Recurse into `( ... )`, `[ ... ]`, `{ ... }`
        if matches!(
            tok.kind,
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace
        ) && let Some(close) = find_matching_delim(tokens, i)
        {
            out.push(tok.clone());
            out.extend(rewrite_flow(&tokens[i + 1..close], &current_active, ctx));
            out.push(tokens[close].clone());
            prev_is_dot = false;
            i = close + 1;
            continue;
        }

        // Check for active option path match starting at `i` (longest dotted path first).
        if !current_active.is_empty()
            && tok.kind == TokKind::Ident
            && !prev_is_dot
            && let Some(end_idx) = match_longest_active_path(tokens, i, &current_active)
        {
            let excluded = is_option_path_excluded(tokens, i, end_idx);
            out.extend_from_slice(&tokens[i..end_idx]);
            if !excluded {
                out.push(Tok::new(TokKind::Dot, "."));
                out.push(Tok::new(TokKind::Ident, "value"));
            }
            prev_is_dot = false;
            i = end_idx;
            continue;
        }

        prev_is_dot = tok.kind == TokKind::Dot;
        out.push(tok.clone());
        i += 1;
    }

    out
}

fn find_quantifier_sep(tokens: &[Tok], start: usize) -> Option<usize> {
    let mut i = start;
    while i < tokens.len() {
        match tokens[i].kind {
            TokKind::LParen | TokKind::LBracket | TokKind::LBrace => {
                let close = find_matching_delim(tokens, i)?;
                i = close + 1;
                continue;
            }
            TokKind::Op if tokens[i].text == "::" => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

fn extract_quantifier_bound_vars(header: &[Tok]) -> Vec<String> {
    // Handle `x`, `a, b`, `x: int, y: int` (skipping type annotations after `:`).
    let mut vars = Vec::new();
    let mut after_colon = false;
    let mut i = 0;
    while i < header.len() {
        let tok = &header[i];
        match tok.kind {
            TokKind::Other if tok.text == ":" => {
                after_colon = true;
            }
            TokKind::Comma => {
                after_colon = false;
            }
            TokKind::Ident if !after_colon => {
                vars.push(tok.text.clone());
            }
            _ => {}
        }
        i += 1;
    }
    vars
}

fn remove_bound_from_active(active: &HashSet<String>, bound: &[String]) -> HashSet<String> {
    if bound.is_empty() || active.is_empty() {
        return active.clone();
    }
    let mut next = active.clone();
    next.retain(|p| {
        let root = p.split('.').next().unwrap_or(p);
        !bound.iter().any(|b| b == root)
    });
    next
}

fn extract_dotted_path(tokens: &[Tok]) -> Option<String> {
    if tokens.is_empty() || tokens.len().is_multiple_of(2) {
        return None;
    }
    let mut path = String::new();
    for (idx, tok) in tokens.iter().enumerate() {
        if idx % 2 == 0 {
            if tok.kind != TokKind::Ident {
                return None;
            }
            path.push_str(&tok.text);
        } else {
            if tok.kind != TokKind::Dot {
                return None;
            }
            path.push('.');
        }
    }
    Some(path)
}

/// Match the longest dotted identifier path starting at `start` that is in `active`.
/// Returns the exclusive end token index of the matched path.
fn match_longest_active_path(
    tokens: &[Tok],
    start: usize,
    active: &HashSet<String>,
) -> Option<usize> {
    if tokens.get(start)?.kind != TokKind::Ident {
        return None;
    }
    let mut path = tokens[start].text.clone();
    let mut best_end = if active.contains(&path) {
        Some(start + 1)
    } else {
        None
    };
    let mut cursor = start + 1;
    while cursor + 1 < tokens.len()
        && tokens[cursor].kind == TokKind::Dot
        && tokens[cursor + 1].kind == TokKind::Ident
    {
        path.push('.');
        path.push_str(&tokens[cursor + 1].text);
        cursor += 2;
        if active.contains(&path) {
            best_end = Some(cursor);
        }
    }
    best_end
}

/// Returns true if the option path spanning `tokens[start..end]` should NOT be rewritten to `.value`.
fn is_option_path_excluded(tokens: &[Tok], start: usize, end: usize) -> bool {
    // 1. Followed by `.Some?`, `.None?`, `.value`, or `(` (call).
    if let Some(next_i) = next_non_trivia(tokens, end) {
        if tokens[next_i].kind == TokKind::Dot
            && let Some(attr_i) = next_non_trivia(tokens, next_i + 1)
            && tokens[attr_i].kind == TokKind::Ident
            && matches!(tokens[attr_i].text.as_str(), "Some?" | "None?" | "value")
        {
            return true;
        }
        if tokens[next_i].kind == TokKind::LParen {
            return true;
        }
        // 2. Followed by `== None` / `!= None` / `== Some(...)` / `!= Some(...)`.
        if (tokens[next_i].is_op("==") || tokens[next_i].is_op("!="))
            && let Some(rhs_i) = next_non_trivia(tokens, next_i + 1)
            && tokens[rhs_i].kind == TokKind::Ident
            && matches!(tokens[rhs_i].text.as_str(), "None" | "Some")
        {
            return true;
        }
    }

    // 3. Preceded by `None ==` / `None !=` / `Some(...) ==` / `Some(...) !=`.
    if let Some(prev_op) = prev_non_trivia(tokens, start)
        && (tokens[prev_op].is_op("==") || tokens[prev_op].is_op("!="))
        && let Some(lhs_end) = prev_non_trivia(tokens, prev_op)
    {
        if tokens[lhs_end].is_ident("None") {
            return true;
        }
        if tokens[lhs_end].kind == TokKind::RParen
            && let Some(open) = find_matching_open_backward(tokens, lhs_end)
            && let Some(ctor_i) = prev_non_trivia(tokens, open)
            && tokens[ctor_i].is_ident("Some")
        {
            return true;
        }
    }

    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_ctx() -> SpecTypeContext {
        SpecTypeContext::default()
    }

    fn ctx_with_options(paths: &[&str]) -> SpecTypeContext {
        SpecTypeContext {
            option_paths: paths.iter().map(|s| (*s).to_string()).collect(),
            tuple_vars: HashSet::new(),
        }
    }

    fn ctx_with_tuples(vars: &[&str]) -> SpecTypeContext {
        SpecTypeContext {
            option_paths: HashSet::new(),
            tuple_vars: vars.iter().map(|s| (*s).to_string()).collect(),
        }
    }

    #[test]
    fn desugars_boolean_keywords_and_operators() {
        let ctx = empty_ctx();
        assert_eq!(
            desugar_contract("x > 0 and y > 0 or z == 0", &ctx),
            "x > 0 && y > 0 || z == 0"
        );
        assert_eq!(desugar_contract("k not in seen", &ctx), "k !in seen");
        assert_eq!(desugar_contract("result == True", &ctx), "result == true");
        assert_eq!(desugar_contract("result == False", &ctx), "result == false");
        assert_eq!(desugar_contract("not active", &ctx), "!active");
        assert_eq!(desugar_contract("not self.active", &ctx), "!self.active");
        assert_eq!(desugar_contract("not a == b", &ctx), "!(a == b)");
        assert_eq!(desugar_contract("not a == b and c", &ctx), "!(a == b) && c");
        assert_eq!(desugar_contract("not (a == b)", &ctx), "!(a == b)");
        assert_eq!(desugar_contract("not (a) == (b)", &ctx), "!((a) == (b))");
        // Word boundaries preserved
        assert_eq!(
            desugar_contract("order_id == android and nothing == TrueValue", &ctx),
            "order_id == android && nothing == TrueValue"
        );
    }

    #[test]
    fn desugars_implication_and_iff_without_breaking_match_case() {
        let ctx = empty_ctx();
        assert_eq!(
            desugar_contract("x > 0 => result > 0", &ctx),
            "x > 0 ==> result > 0"
        );
        assert_eq!(desugar_contract("a <=> b", &ctx), "a <==> b");
        assert_eq!(
            desugar_contract("implies(x > 0, result >= x)", &ctx),
            "((x > 0) ==> (result >= x))"
        );
        // Existing raw Dafny match/case => must NOT be rewritten to ==>
        let raw_match = "forall a, b :: 0 <= a < b < |remaining| ==> (match remaining[a].expiration_date case None => DATE_MAX case Some(v) => v) <= (match remaining[b].expiration_date case None => DATE_MAX case Some(v) => v)";
        assert_eq!(desugar_contract(raw_match, &ctx), raw_match);
    }

    #[test]
    fn desugars_is_none_is_not_none_len_float_decimal_and_tuples() {
        let ctx = empty_ctx();
        assert_eq!(desugar_contract("x is None", &ctx), "x.None?");
        assert_eq!(desugar_contract("x is not None", &ctx), "x.Some?");
        assert_eq!(
            desugar_contract("self.due is not None", &ctx),
            "self.due.Some?"
        );
        assert_eq!(
            desugar_contract("xs[i].due is None", &ctx),
            "xs[i].due.None?"
        );
        assert_eq!(desugar_contract("len(xs) > 0", &ctx), "|xs| > 0");
        assert_eq!(
            desugar_contract("float(n) * 0.8", &ctx),
            "((n) as real) * 0.8"
        );
        assert_eq!(
            desugar_contract("Decimal(amount) >= 0.0", &ctx),
            "((amount) as real) >= 0.0"
        );
        assert_eq!(desugar_contract("Decimal(\"0.8\")", &ctx), "0.8");

        let tctx = ctx_with_tuples(&["result", "pair"]);
        assert_eq!(
            desugar_contract("0 <= result[0] <= 10 and result[1] == \"ok\"", &tctx),
            "0 <= result.0 <= 10 && result.1 == \"ok\""
        );
        // Non-tuple var indexing stays untouched; already-Dafny `.0[k]` stays untouched
        assert_eq!(
            desugar_contract("xs[0] == pair[1] and result.0[0] == 1", &tctx),
            "xs[0] == pair.1 && result.0[0] == 1"
        );
    }

    #[test]
    fn desugars_all_and_any_generators() {
        let ctx = empty_ctx();
        assert_eq!(
            desugar_contract("all(xs[i] > 0 for i in range(len(xs)))", &ctx),
            "(forall i :: 0 <= i < |xs| ==> (xs[i] > 0))"
        );
        assert_eq!(
            desugar_contract("all(xs[i] <= xs[i + 1] for i in range(1, len(xs)))", &ctx),
            "(forall i :: 1 <= i < |xs| ==> (xs[i] <= xs[i + 1]))"
        );
        assert_eq!(
            desugar_contract("any(x > 10 and x < 20 for x in items)", &ctx),
            "(exists x :: x in items && (x > 10 && x < 20))"
        );
        assert_eq!(
            desugar_contract("all(x >= 0 for x in items if x != 5)", &ctx),
            "(forall x :: x in items && (x != 5) ==> (x >= 0))"
        );
    }

    #[test]
    fn flow_sensitive_option_unwrap_works_and_preserves_raw_dafny() {
        let ctx = ctx_with_options(&["x", "a", "b", "self.due", "p"]);

        assert_eq!(
            desugar_contract("x is not None and x >= now", &ctx),
            "x.Some? && x.value >= now"
        );
        assert_eq!(
            desugar_contract("x is not None => x + 1 > 0", &ctx),
            "x.Some? ==> x.value + 1 > 0"
        );
        assert_eq!(
            desugar_contract("a is not None and b is not None => a + b > 0", &ctx),
            "a.Some? && b.Some? ==> a.value + b.value > 0"
        );
        assert_eq!(
            desugar_contract(
                "self.due is not None and self.due < now => len(p) > 0",
                &ctx
            ),
            "self.due.Some? && self.due.value < now ==> |p| > 0"
        );
        assert_eq!(
            desugar_contract("p is not None => len(p) > 0", &ctx),
            "p.Some? ==> |p.value| > 0"
        );
        assert_eq!(
            desugar_contract("implies(p is not None, p.field == 1)", &ctx),
            "((p.Some?) ==> (p.value.field == 1))"
        );
        // Never touch .Some?, .None?, .value, == None, == Some(...), Some(p)
        assert_eq!(
            desugar_contract(
                "x.Some? && x.value > 0 ==> x.Some? && !x.None? && x != None && x == Some(x.value) && Some(x) != None",
                &ctx
            ),
            "x.Some? && x.value > 0 ==> x.Some? && !x.None? && x != None && x == Some(x.value) && Some(x) != None"
        );
        // Raw Dafny `.Some?` must NOT trigger auto-unwrapping on option-to-option comparisons
        assert_eq!(
            desugar_contract("x.Some? && result.target == x", &ctx),
            "x.Some? && result.target == x"
        );
        // Dafny `seq(n, i requires ... => ...)` lambda arrows must stay `=>`
        assert_eq!(
            desugar_contract(
                "seq(|lines|, i requires 0 <= i < |lines| => lines[i].updated_at)",
                &ctx
            ),
            "seq(|lines|, i requires 0 <= i < |lines| => lines[i].updated_at)"
        );
        // Quantifier variable shadowing
        assert_eq!(
            desugar_contract("x is not None => all(x > 0 for x in xs)", &ctx),
            "x.Some? ==> (forall x :: x in xs ==> (x > 0))"
        );
        // Outer option used inside quantifier
        assert_eq!(
            desugar_contract(
                "x is not None => all(xs[i] <= x for i in range(len(xs)))",
                &ctx
            ),
            "x.Some? ==> (forall i :: 0 <= i < |xs| ==> (xs[i] <= x.value))"
        );
    }

    #[test]
    fn preserves_strings_comments_and_by_proof_blocks() {
        let ctx = ctx_with_options(&["x"]);
        assert_eq!(
            desugar_contract(
                r#"result == "and or not True False is None => len(x)" // and or True"#,
                &ctx
            ),
            r#"result == "and or not True False is None => len(x)" // and or True"#
        );
        let assert_with_by = "x is not None and x > 0 by {\n  assert x.Some?;\n  var y := True;\n  // keep raw and or =>\n}";
        assert_eq!(
            desugar_contract(assert_with_by, &ctx),
            "x.Some? && x.value > 0 by {\n  assert x.Some?;\n  var y := True;\n  // keep raw and or =>\n}"
        );
    }

    #[test]
    fn handles_nested_options_if_expr_and_raw_dafny_constructs() {
        let ctx = ctx_with_options(&["p", "p.value.sub", "x"]);
        assert_eq!(
            desugar_contract("p is not None and p.sub is not None => p.sub > 0", &ctx),
            "p.Some? && p.value.sub.Some? ==> p.value.sub.value > 0"
        );
        assert_eq!(
            desugar_contract("not x is None and x > 0", &ctx),
            "!x.None? && x.value > 0"
        );
        assert_eq!(
            desugar_contract("if x is not None then x + 1 else 0", &ctx),
            "if x.Some? then x.value + 1 else 0"
        );
        assert_eq!(
            desugar_contract(
                "x is not None => Some(x) != None and result == Some(x + 1) and None != x and Some(5) == x",
                &ctx
            ),
            "x.Some? ==> Some(x) != None && result == Some(x.value + 1) && None != x && Some(5) == x"
        );
        let raw_dafny = "forall i :: 0 <= i < |s| ==> 'A' <= s[i] <= 'Z' && s[0..i] == s[..i]";
        assert_eq!(desugar_contract(raw_dafny, &ctx), raw_dafny);
    }

    #[test]
    fn desugars_floor_div_without_truncating_as_comment() {
        let ctx = ctx_with_options(&["x"]);
        assert_eq!(
            desugar_contract("result == x // 2", &empty_ctx()),
            "result == PyFloorDiv(x, 2)"
        );
        assert_eq!(
            desugar_contract("result == (a + b) // (c + 1)", &empty_ctx()),
            "result == PyFloorDiv((a + b), (c + 1))"
        );
        assert_eq!(
            desugar_contract("result == a + x // 2", &empty_ctx()),
            "result == a + PyFloorDiv(x, 2)"
        );
        assert_eq!(
            desugar_contract("result == a - x // 2", &empty_ctx()),
            "result == a - PyFloorDiv(x, 2)"
        );
        assert_eq!(
            desugar_contract("result == -x // 2", &empty_ctx()),
            "result == PyFloorDiv(-x, 2)"
        );
        assert_eq!(
            desugar_contract("result == x // -2", &empty_ctx()),
            "result == PyFloorDiv(x, -2)"
        );
        assert_eq!(
            desugar_contract(
                "result == len(xs) // 2 and result == x // len(ys)",
                &empty_ctx()
            ),
            "result == PyFloorDiv(|xs|, 2) && result == PyFloorDiv(x, |ys|)"
        );
        assert_eq!(
            desugar_contract("result == x // 2 // 3", &empty_ctx()),
            "result == PyFloorDiv(PyFloorDiv(x, 2), 3)"
        );
        assert_eq!(
            desugar_contract("result == a * b // c", &empty_ctx()),
            "result == PyFloorDiv(a * b, c)"
        );
        assert_eq!(
            desugar_contract("x is not None and result == x // 2", &ctx),
            "x.Some? && result == PyFloorDiv(x.value, 2)"
        );
        // Pure comment lines stay untouched.
        assert_eq!(
            desugar_contract("// header comment", &empty_ctx()),
            "// header comment"
        );
    }
}
