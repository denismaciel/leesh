//! Compile ordered alternatives to a forward-only instruction stream. Repeated
//! atoms can backtrack. Captures must occur exactly once on every successful path.
use super::*;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Flags {
    ignore_case: bool,
    dot_all: bool,
    multiline: bool,
}

impl Flags {
    pub(super) fn parse(
        pm: &ParsedModule,
        node: &py::Expr,
        env: &LocalEnv,
    ) -> Result<Self, VerifyError> {
        if let py::Expr::BinOp(op) = node
            && op.op == py::Operator::BitOr
        {
            let a = Self::parse(pm, &op.left, env)?;
            let b = Self::parse(pm, &op.right, env)?;
            return Ok(Self {
                ignore_case: a.ignore_case || b.ignore_case,
                dot_all: a.dot_all || b.dot_all,
                multiline: a.multiline || b.multiline,
            });
        }
        let ignore_case = imported(pm, node, env, "IGNORECASE")? || imported(pm, node, env, "I")?;
        let dot_all = imported(pm, node, env, "DOTALL")? || imported(pm, node, env, "S")?;
        let multiline = imported(pm, node, env, "MULTILINE")? || imported(pm, node, env, "M")?;
        if !ignore_case && !dot_all && !multiline {
            return Err(VerifyError::new("unsupported re.compile flag"));
        }
        Ok(Self {
            ignore_case,
            dot_all,
            multiline,
        })
    }
}

// CPython's Unicode IGNORECASE equivalence classes for ASCII letters. Classes
// containing non-ASCII literals require additional tables, so reject those.
fn fold(ranges: &mut Vec<Range>) -> Option<()> {
    for index in 0..ranges.len() {
        let (lo, hi) = ranges[index];
        if hi >= 128 {
            return None;
        }
        for (start, delta) in [(65, 32), (97, -32)] {
            let a = lo.max(start);
            let b = hi.min(start + 25);
            if a <= b {
                ranges.push((a + delta, b + delta));
            }
            for (offset, special) in [(8, 0x130), (8, 0x131), (10, 0x212a), (18, 0x17f)] {
                if (a..=b).contains(&(start + offset)) {
                    ranges.push((special, special));
                }
            }
        }
    }
    Some(())
}

fn call(name: &str, args: Vec<Expr>) -> Expr {
    Expr::Call {
        callee: name.into(),
        args,
    }
}

fn skip(name: &str, count: usize) -> Expr {
    call(name, vec![Expr::IntLit(count as i64)])
}

struct Compiler<'a> {
    input: Input<'a>,
    flags: Flags,
    code: Vec<Expr>,
    captures: i64,
    root_alternatives: bool,
}

impl Compiler<'_> {
    // Return whether every path must consume a character. This excludes empty
    // matches from repeated operations, whose Python cursor rules differ.
    fn alternatives(&mut self, depth: usize) -> Option<bool> {
        if depth > 64 {
            return None;
        }
        let mut consumes = true;
        let mut exits = Vec::new();
        loop {
            let start = self.code.len();
            let mut required = false;
            while !matches!(self.input.peek(), None | Some(')' | '|')) {
                required |= self.piece(depth)?;
            }
            consumes &= required;
            if !eat(&mut self.input, '|') {
                break;
            }
            self.root_alternatives |= depth == 0;
            self.code
                .insert(start, skip("Py'ReFork", self.code.len() - start + 1));
            exits.push(self.code.len());
            self.code.push(skip("Py'ReJump", 0));
        }
        for i in exits {
            self.code[i] = skip("Py'ReJump", self.code.len() - i - 1);
        }
        Some(consumes)
    }

    fn piece(&mut self, depth: usize) -> Option<bool> {
        let input = &mut self.input;
        if eat(input, '(') {
            if !eat(input, '?') {
                if depth != 0 {
                    return None;
                }
                self.code.push(call("Py'ReMark", vec![Expr::BoolLit(true)]));
                let required = self.alternatives(depth + 1)?;
                if !eat(&mut self.input, ')') {
                    return None;
                }
                self.code
                    .push(call("Py'ReMark", vec![Expr::BoolLit(false)]));
                self.captures += 1;
                return Some(required);
            }
            if matches!(input.peek(), Some('=' | '!')) {
                let positive = input.next()? == '=';
                if !eat(input, '[') {
                    return None;
                }
                let (negate, mut ranges) = class(input)?;
                if !eat(input, ')') {
                    return None;
                }
                if self.flags.ignore_case {
                    fold(&mut ranges)?;
                }
                let pat = Pattern {
                    prefix: String::new(),
                    ranges,
                    negate,
                    repeat: (1, 1),
                    suffix: String::new(),
                };
                self.code.push(call(
                    "Py'RePeek",
                    vec![pat.lower(), Expr::BoolLit(positive)],
                ));
                return Some(false);
            }
            if !eat(input, ':') {
                return None;
            }
            let start = self.code.len();
            let required = self.alternatives(depth + 1)?;
            if !eat(&mut self.input, ')') {
                return None;
            }
            if eat(&mut self.input, '?') {
                self.code
                    .insert(start, skip("Py'ReFork", self.code.len() - start));
                return Some(false);
            }
            return Some(required);
        }
        // A literal run is one instruction. Keep the last character separate
        // if a quantifier applies to it, as in "ab+".
        let mut literal = String::new();
        while let Some(&c) = input.peek() {
            if r"\.^$*+?{}()|[".contains(c)
                || matches!(input.clone().nth(1), Some('+' | '*' | '?' | '{'))
            {
                break;
            }
            literal.push(input.next()?);
        }
        if !literal.is_empty() {
            if self.flags.ignore_case {
                if !literal.is_ascii() {
                    return None;
                }
                literal.make_ascii_lowercase();
            }
            self.code.push(call(
                "Py'ReLiteral",
                vec![Expr::StrLit(literal), Expr::BoolLit(self.flags.ignore_case)],
            ));
            return Some(true);
        }
        let anchor = match input.peek()? {
            '^' => Some(if self.flags.multiline { 5 } else { 0 }),
            '$' => Some(if self.flags.multiline { 6 } else { 1 }),
            '\\' => match input.clone().nth(1)? {
                'A' => Some(0),
                'Z' | 'z' => Some(2),
                'b' => Some(3),
                'B' => Some(4),
                _ => None,
            },
            '*' | '+' | '?' | '{' | '}' => return None,
            _ => None,
        };
        if let Some(kind) = anchor {
            if input.next()? == '\\' {
                input.next()?;
            }
            self.code.push(skip("Py'ReAnchor", kind));
            return Some(false);
        }
        let (negate, mut ranges) = if eat(input, '.') {
            (
                true,
                if self.flags.dot_all {
                    Vec::new()
                } else {
                    vec![(10, 10)]
                },
            )
        } else if eat(input, '[') {
            class(input)?
        } else {
            let n = atom(input)?;
            (false, vec![(n, n)])
        };
        if self.flags.ignore_case {
            fold(&mut ranges)?;
        }
        let quantified = matches!(input.peek(), Some('+' | '*' | '?' | '{'));
        let repeat = repetition(input)?;
        let lazy = quantified && eat(input, '?');
        let pattern = Pattern {
            prefix: String::new(),
            ranges,
            negate,
            repeat,
            suffix: String::new(),
        };
        self.code.push(call(
            "Py'ReAtom",
            vec![pattern.lower(), Expr::BoolLit(lazy)],
        ));
        Some(repeat.0 > 0)
    }
}

pub(super) fn program(source: &str, flags: Flags) -> Option<(Expr, i64, bool)> {
    let mut compiler = Compiler {
        input: source.chars().peekable(),
        flags,
        code: Vec::new(),
        captures: 0,
        root_alternatives: false,
    };
    let consumes = compiler.alternatives(0)?;
    if compiler.input.next().is_some() || (compiler.root_alternatives && compiler.captures > 0) {
        return None;
    }
    Some((Expr::SeqLit(compiler.code), compiler.captures, consumes))
}

pub(super) fn lower(
    source: &str,
    flags: Flags,
    op: Operation,
    text: Expr,
    replacement: Option<String>,
) -> Option<Expr> {
    let (code, captures, consumes) = program(source, flags)?;
    if !consumes && matches!(op, Operation::Sub | Operation::Find | Operation::Split)
        || captures > 0 && op == Operation::Split
        || captures > 1 && op == Operation::Find
    {
        return None;
    }
    if captures == 1 && op == Operation::Find {
        return Some(call("Py'ReCaptured", vec![code, text]));
    }
    Some(match op {
        Operation::Sub => call(
            "Py'ReReplace",
            vec![code, text, Expr::StrLit(replacement?), Expr::IntLit(0)],
        ),
        Operation::Find | Operation::Split => call(
            "Py'ReCollect",
            vec![
                code,
                text,
                Expr::BoolLit(op == Operation::Split),
                Expr::IntLit(0),
                Expr::IntLit(0),
            ],
        ),
        _ => call(
            "Py'ReTest",
            vec![
                code,
                text,
                Expr::BoolLit(op == Operation::Full),
                Expr::BoolLit(op == Operation::Search),
            ],
        ),
    })
}
