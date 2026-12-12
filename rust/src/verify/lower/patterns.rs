//! A closed subset of Python re. Preserve Python syntax and Unicode categories
//! rather than forwarding expressions to a different regular expression engine.
use super::*;

#[path = "regex_sequence.rs"]
mod sequence;
#[path = "regex_values.rs"]
mod values;
use sequence::Flags;
use std::iter::Peekable;
use std::str::Chars;

type Input<'a> = Peekable<Chars<'a>>;
type Range = (i64, i64);

fn eat(input: &mut Input<'_>, c: char) -> bool {
    input.next_if_eq(&c).is_some()
}

fn atom(input: &mut Input<'_>) -> Option<i64> {
    let c = input.next()?;
    if c != '\\' {
        return Some(c as i64);
    }
    let esc = input.next()?;
    Some(match esc {
        's' => -1,
        'S' => -2,
        'd' => -3,
        'D' => -4,
        'w' => -5,
        'W' => -6,
        'n' => 10,
        'r' => 13,
        't' => 9,
        'v' => 11,
        'f' => 12,
        'x' | 'u' | 'U' => {
            let digits = match esc {
                'x' => 2,
                'u' => 4,
                _ => 8,
            };
            let mut n = 0u32;
            for _ in 0..digits {
                n = (n << 4) + input.next()?.to_digit(16)?;
            }
            char::from_u32(n)? as i64
        }
        c if !c.is_ascii_alphanumeric() => c as i64,
        _ => return None,
    })
}

fn class(input: &mut Input<'_>) -> Option<(bool, Vec<Range>)> {
    let negate = eat(input, '^');
    let mut ranges = Vec::new();
    while ranges.is_empty() || !eat(input, ']') {
        let start = atom(input)?;
        if eat(input, '-') {
            if eat(input, ']') {
                ranges.push((start, start));
                ranges.push((45, 45));
                break;
            }
            let end = atom(input)?;
            if start < 0 || end < start {
                return None;
            }
            ranges.push((start, end));
        } else {
            ranges.push((start, start));
        }
    }
    Some((negate, ranges))
}

fn number(input: &mut Input<'_>) -> Option<i64> {
    let mut n = input.next()?.to_digit(10)? as i64;
    while let Some(c) = input.next_if(char::is_ascii_digit) {
        n = n.checked_mul(10)?.checked_add(c.to_digit(10)? as i64)?;
    }
    (n < u32::MAX as i64).then_some(n)
}

fn repetition(input: &mut Input<'_>) -> Option<Range> {
    if eat(input, '+') {
        return Some((1, -1));
    }
    if eat(input, '*') {
        return Some((0, -1));
    }
    if eat(input, '?') {
        return Some((0, 1));
    }
    if !eat(input, '{') {
        return Some((1, 1));
    }
    let lo = number(input)?;
    if eat(input, '}') {
        return Some((lo, lo));
    }
    if !eat(input, ',') {
        return None;
    }
    if eat(input, '}') {
        return Some((lo, -1));
    }
    let hi = number(input)?;
    (hi >= lo && eat(input, '}')).then_some((lo, hi))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Operation {
    Full,
    Start,
    Search,
    Sub,
    Find,
    Split,
}

impl Operation {
    fn name(self) -> &'static str {
        match self {
            Self::Full => "fullmatch",
            Self::Start => "match",
            Self::Search => "search",
            Self::Sub => "sub",
            Self::Find => "findall",
            Self::Split => "split",
        }
    }

    fn helper(self) -> &'static str {
        match self {
            Self::Full => "PyFullMatch",
            Self::Start => "PyReAt",
            Self::Search => "PySearch",
            Self::Sub => "PySub",
            Self::Find => "PyFindAll",
            Self::Split => unreachable!(),
        }
    }
}

struct Pattern {
    prefix: String,
    ranges: Vec<Range>,
    negate: bool,
    repeat: Range,
    suffix: String,
}

impl Pattern {
    fn parse(source: &str, op: Operation) -> Option<Self> {
        let mut input = source.chars().peekable();
        if matches!(op, Operation::Full | Operation::Start) {
            eat(&mut input, '^');
        }
        let mut p = Self {
            prefix: String::new(),
            ranges: Vec::new(),
            negate: false,
            repeat: (0, 0),
            suffix: String::new(),
        };
        while let Some(&next) = input.peek() {
            if next == '$' && op == Operation::Full && input.clone().nth(1).is_none() {
                break;
            }
            if ".^$*+?{}()|".contains(next) {
                return None;
            }
            if eat(&mut input, '[') {
                if !p.ranges.is_empty() {
                    return None;
                }
                (p.negate, p.ranges) = class(&mut input)?;
                p.repeat = repetition(&mut input)?;
            } else {
                let c = atom(&mut input)?;
                let repeat = repetition(&mut input)?;
                if c < 0 || repeat != (1, 1) {
                    if !p.ranges.is_empty() {
                        return None;
                    }
                    p.ranges.push((c, c));
                    p.repeat = repeat;
                } else {
                    let literal = char::from_u32(c as u32)?;
                    if p.ranges.is_empty() {
                        p.prefix.push(literal);
                    } else if op == Operation::Full {
                        p.suffix.push(literal);
                    } else {
                        // Suffixes can require backtracking after a greedy match.
                        return None;
                    }
                }
            }
        }
        if matches!(op, Operation::Sub | Operation::Find) && p.prefix.is_empty() && p.repeat.0 == 0
        {
            return None;
        }
        Some(p)
    }

    fn lower(self) -> Expr {
        let ranges = self
            .ranges
            .into_iter()
            .map(|(a, b)| Expr::TupleLit(vec![Expr::IntLit(a), Expr::IntLit(b)]))
            .collect();
        Expr::Call {
            callee: "PyPattern".into(),
            args: vec![
                Expr::StrLit(self.prefix),
                Expr::SeqLit(ranges),
                Expr::BoolLit(self.negate),
                Expr::IntLit(self.repeat.0),
                Expr::IntLit(self.repeat.1),
            ],
        }
    }
}

fn imported(
    pm: &ParsedModule,
    func: &py::Expr,
    env: &LocalEnv,
    name: &str,
) -> Result<bool, VerifyError> {
    if !pm.imported_call(func, env, "re", name) {
        return Ok(false);
    }
    let binding = match func {
        py::Expr::Name(n) => n,
        py::Expr::Attribute(a) => a.value.as_name_expr().unwrap(),
        _ => return Ok(false),
    };
    pm.require_unique(binding.id.as_str())?;
    Ok(true)
}

fn literal(expr: &py::Expr) -> Option<&str> {
    if let py::Expr::StringLiteral(s) = expr {
        Some(s.value.to_str())
    } else {
        None
    }
}

fn compiled<'a>(
    pm: &'a ParsedModule,
    receiver: &'a py::Expr,
    env: &LocalEnv,
) -> Result<Option<(&'a str, Flags)>, VerifyError> {
    let empty = LocalEnv::default();
    let (expr, scope) = match receiver {
        py::Expr::Name(n)
            if !env.vars.contains_key(n.id.as_str())
                && !env.local_fns.contains_key(n.id.as_str()) =>
        {
            let Some(&idx) = pm.constants.get(n.id.as_str()) else {
                return Ok(None);
            };
            pm.require_unique(n.id.as_str())?;
            let value = match &pm.stmts[idx] {
                py::Stmt::Assign(a) => a.value.as_ref(),
                py::Stmt::AnnAssign(a) => a.value.as_deref().unwrap(),
                _ => return Ok(None),
            };
            (value, &empty)
        }
        py::Expr::Call(_) => (receiver, env),
        _ => return Ok(None),
    };
    let py::Expr::Call(call) = expr else {
        return Ok(None);
    };
    if !imported(pm, &call.func, scope, "compile")? {
        return Ok(None);
    }
    if let Some((arg, rest)) = call.arguments.args.split_first()
        && call.arguments.keywords.is_empty()
        && let Some(source) = literal(arg)
    {
        let flags = match rest {
            [] => Flags::default(),
            [expr] => Flags::parse(pm, expr, scope)?,
            _ => return Err(VerifyError::new("unsupported re.compile arguments")),
        };
        return Ok(Some((source, flags)));
    }
    Err(VerifyError::new(
        "unsupported re.compile flags or nonliteral pattern".to_owned(),
    ))
}

impl Lowerer {
    // Preserve the smaller predicate model in truth tests when possible.
    pub(super) fn regex_test(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
    ) -> Result<Option<Expr>, VerifyError> {
        if self.python_mode
            && let py::Expr::Call(call) = expr
        {
            return Ok(self
                .regex_call(
                    module,
                    call,
                    env,
                    &[Operation::Full, Operation::Start, Operation::Search],
                )?
                .map(|(e, _)| e));
        }
        Ok(None)
    }

    pub(super) fn regex_value(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        if imported(self.loader.get(module), &call.func, env, "escape")? {
            let [arg] = call.arguments.args.as_ref() else {
                return Err(VerifyError::new("re.escape requires one string"));
            };
            let (value, ty) = self.lower_expr(module, arg, env, None)?;
            if ty != Type::Str || !call.arguments.keywords.is_empty() {
                return Err(VerifyError::new("re.escape requires one string"));
            }
            return Ok(Some((
                Expr::Call {
                    callee: "Py'ReEscape".into(),
                    args: vec![value],
                },
                Type::Str,
            )));
        }
        if let Some(result) = self.regex_projection(module, call, env)? {
            return Ok(Some(result));
        }
        if let Some(result) = self.regex_matches(module, call, env, false)? {
            return Ok(Some(result));
        }
        self.regex_call(
            module,
            call,
            env,
            &[Operation::Sub, Operation::Find, Operation::Split],
        )
    }

    fn regex_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        ops: &[Operation],
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let pm = self.loader.get(module);
        let line = pm.line_index.line_of(call.range().start().to_usize());
        for &op in ops {
            let unsupported = || {
                VerifyError::new(format!(
                    "line {line}: unsupported re.{} pattern, flags or arguments",
                    op.name()
                ))
            };
            let ((source, flags), args) = if imported(pm, &call.func, env, op.name())? {
                let (pattern, rest) = call.arguments.args.split_first().ok_or_else(unsupported)?;
                (
                    (literal(pattern).ok_or_else(unsupported)?, Flags::default()),
                    rest,
                )
            } else if let py::Expr::Attribute(a) = call.func.as_ref()
                && a.attr.as_str() == op.name()
                && let Some(pattern) = compiled(pm, &a.value, env)?
            {
                (pattern, call.arguments.args.as_ref())
            } else {
                continue;
            };
            if !call.arguments.keywords.is_empty() {
                return Err(unsupported());
            }
            if args.len() > 1
                && matches!(op, Operation::Full | Operation::Start | Operation::Search)
            {
                return Ok(self
                    .regex_matches(module, call, env, false)?
                    .map(|(hit, _)| (Expr::OptionIsSome(Box::new(hit)), Type::Bool)));
            }
            let (subject, extra, ty) = match (op, args) {
                (Operation::Sub, [replacement, text]) => {
                    let s = literal(replacement)
                        .filter(|s| !s.contains('\\'))
                        .ok_or_else(unsupported)?;
                    (text, Some(s.to_owned()), Type::Str)
                }
                (Operation::Full, [text]) => (text, None, Type::Bool),
                (Operation::Find | Operation::Split, [text]) => {
                    (text, None, Type::Seq(Box::new(Type::Str)))
                }
                (Operation::Start | Operation::Search, [text]) => (text, None, Type::Bool),
                _ => return Err(unsupported()),
            };
            let source = source.to_owned();
            let (value, actual) = self.lower_expr(module, subject, env, Some(&Type::Str))?;
            let text = self.coerce_expr(value, &actual, &Type::Str, line)?;
            let Some(pattern) = (flags == Flags::default() && op != Operation::Split)
                .then(|| Pattern::parse(&source, op))
                .flatten()
            else {
                let expr =
                    sequence::lower(&source, flags, op, text, extra).ok_or_else(unsupported)?;
                return Ok(Some((expr, ty)));
            };
            let extra = if op == Operation::Full {
                Some(pattern.suffix.clone())
            } else {
                extra
            };
            let mut args = vec![pattern.lower(), text];
            args.extend(extra.map(Expr::StrLit));
            return Ok(Some((
                Expr::Call {
                    callee: op.helper().into(),
                    args,
                },
                ty,
            )));
        }
        Ok(None)
    }
}
