//! Translate a closed, pure Finilei instruction set into Python expressions
//! understood by Leesh. The generated source is parsed, never executed by Leesh.
use finilei_ir::{Const, DeclKindMeta, Effect, FuncBodyIr, NativeId, Op, Program, Ty};
use std::io::Read;

type Check<T> = Result<T, String>;

fn quote(s: &str) -> String {
    let mut out = String::from("'");
    for c in s.chars() {
        out.push_str(&format!("\\U{:08x}", c as u32));
    }
    out + "'"
}

mod model;
mod records;
use model::Model;

#[derive(Clone)]
enum LookupResult {
    Dynamic,
    Present(String),
    Absent,
}

#[derive(Clone)]
enum Value {
    Code(String),
    Outcome(Ty, String, Option<finilei_ir::MatchTag>),
    // A branch-local Result cannot be hoisted above its guards. Keep
    // both alternatives until a consumer matches the tag in each arm.
    ResultChoice(String, Box<Value>, Box<Value>),
    Record(usize, String),
    OptionalRecord(usize, String),
    Chars(String),
    Closure(usize, Vec<Value>),
    Native(NativeId),
    List(Vec<Value>),
    IntList(String),
    // A lookup is internal until consumed by the bundled unwrap_or or
    // matched against a statically known integer list and index.
    Lookup {
        source: String,
        index: String,
        known: LookupResult,
    },
}

impl Value {
    fn branch(cond: String, yes: Self, no: Self) -> Check<Self> {
        let outcome = |v: &Self| matches!(v, Self::Outcome(..) | Self::ResultChoice(..));
        if outcome(&yes) && outcome(&no) {
            return Ok(Self::ResultChoice(cond, Box::new(yes), Box::new(no)));
        }
        Ok(Self::Code(format!(
            "({} if {cond} else {})",
            yes.code()?,
            no.code()?
        )))
    }

    fn expression_len(&self) -> usize {
        match self {
            Self::ResultChoice(cond, yes, no) => {
                cond.len() + yes.expression_len() + no.expression_len() + 12
            }
            Self::Code(s)
            | Self::Outcome(_, s, _)
            | Self::IntList(s)
            | Self::Record(_, s)
            | Self::OptionalRecord(_, s)
            | Self::Chars(s) => s.len(),
            _ => 0,
        }
    }

    fn code(self) -> Check<String> {
        match self {
            Self::ResultChoice(cond, yes, no) => {
                Ok(format!("({} if {cond} else {})", yes.code()?, no.code()?))
            }
            Self::Outcome(_, c, _)
            | Self::Code(c)
            | Self::IntList(c)
            | Self::Record(_, c)
            | Self::OptionalRecord(_, c) => Ok(c),
            Self::Chars(s) => Ok(format!("tuple(char for char in {s})")),
            Self::List(items) => {
                let items = items
                    .into_iter()
                    .map(Self::code)
                    .collect::<Check<Vec<_>>>()?;
                Ok(format!("tuple([{}])", items.join(", ")))
            }
            _ => Err("expected value expression".into()),
        }
    }
}

#[derive(Clone)]
struct Frame {
    locals: Vec<Option<Value>>,
    captures: Vec<Value>,
    stack: Vec<Value>,
    options: std::collections::HashMap<String, String>,
    payloads: std::collections::HashMap<String, String>,
    matched: std::collections::HashMap<String, finilei_ir::MatchTag>,
    excluded: std::collections::HashMap<String, Vec<finilei_ir::MatchTag>>,
    function: usize,
}

impl Frame {
    fn pop(&mut self) -> Check<Value> {
        self.stack.pop().ok_or_else(|| "stack underflow".into())
    }
    fn args(&mut self, n: u16) -> Check<Vec<Value>> {
        let i = self
            .stack
            .len()
            .checked_sub(n.into())
            .ok_or("stack underflow")?;
        Ok(self.stack.split_off(i))
    }
}

struct Translator<'a> {
    program: &'a Program,
    fuel: usize,
    bindings: Vec<String>,
    straight_line: bool,
    model: Model,
}

impl Translator<'_> {
    fn native(&mut self, id: NativeId, args: Vec<Value>, depth: usize) -> Check<Value> {
        use Value::*;
        let item = format!("item{depth}");
        let expr = match (id, args.as_slice()) {
            (NativeId::TextSubstring, [Code(text), Code(start), Code(end)]) => {
                // Both indices clamp to [0, len]. A reversed interval is empty.
                format!("({text})[(0 if {start} < 0 else {start}):(0 if {end} < 0 else {end})]")
            }
            (NativeId::TextSplit, [Code(text), Code(sep)]) => {
                format!("(tuple([{text}]) if {sep} == '' else tuple(({text}).split({sep})))")
            }
            (NativeId::TextSplitOnce, [Code(text), Code(sep)]) => {
                let decl = self
                    .program
                    .std_ids
                    .text_split
                    .ok_or("missing TextSplit declaration")?;
                let record = self.model.record(self.program, decl)?;
                let some = self.model.wrapper("Some", "value", &record);
                let none = self.model.wrapper("Nothing", "", "");
                let parts = format!("({text}).partition({sep})");
                let split = format!(
                    "({some}({record}({parts}[0], {parts}[2])) if {sep} != '' and {sep} in {text} else {none}())"
                );
                if !self.straight_line {
                    return Err("split_once requires an eager binding".into());
                }
                let name = format!("temp{}", self.bindings.len());
                self.bindings
                    .push(format!("    {name}: {some} | {none} = {split}\n"));
                return Ok(OptionalRecord(decl, name));
            }
            (NativeId::TextStartsWith, [Code(text), Code(prefix)]) => {
                format!("({text}).startswith({prefix})")
            }
            (NativeId::IntPow, [Code(base), Code(exp)]) if base == "2" => self.model.pow_two(exp),
            (NativeId::TextParseInt, [Code(text)]) => self.model.parse_int(text),
            (NativeId::TextLength, [Code(s)]) => format!("len({s})"),
            (NativeId::TextChars, [Code(s)]) => return Ok(Chars(s.clone())),
            (NativeId::TextJoin, [xs, Code(sep)]) => {
                format!("({sep}).join({})", xs.clone().code()?)
            }
            (NativeId::TextIsAsciiDigits, [Code(s)]) => {
                format!("(len({s}) > 0 and all({item} in '0123456789' for {item} in {s}))")
            }
            (NativeId::TextContains, [Code(s), Code(part)]) => format!("({part} in {s})"),
            (NativeId::TextReplace, [Code(s), Code(a), Code(b)])
                if a.starts_with('\'') && a != "''" =>
            {
                format!("({s}).replace({a}, {b})")
            }
            (NativeId::TextIsWhitespace, [Code(s)]) => {
                let space = whitespace();
                format!("(len({s}) > 0 and all({item} in {space} for {item} in {s}))")
            }
            (NativeId::TextSplitWhitespace, [Code(s)]) => {
                // Finilei excludes four information separators that Python splits.
                let space = whitespace();
                let words =
                    format!("''.join(' ' if {item} in {space} else {item} for {item} in {s})");
                format!("tuple(word{depth} for word{depth} in ({words}).split(' ') if word{depth})")
            }
            (NativeId::Get, [xs, Code(index)]) => {
                // Only prune a match if all operands are integer constants.
                // Dynamic input is retained for the checked bounds helper.
                let known = match xs {
                    IntList(_) => LookupResult::Dynamic,
                    List(items)
                        if !items.is_empty()
                            && items
                                .iter()
                                .all(|v| matches!(v, Code(s) if s.parse::<i64>().is_ok())) =>
                    {
                        if let Ok(i) = index.parse::<i64>() {
                            match usize::try_from(i).ok().and_then(|i| items.get(i)) {
                                Some(Code(s)) => LookupResult::Present(s.clone()),
                                None => LookupResult::Absent,
                                _ => unreachable!(),
                            }
                        } else {
                            LookupResult::Dynamic
                        }
                    }
                    _ => return Err("unsupported native Get".into()),
                };
                let source = xs.clone().code()?;
                if source.len() + index.len() > 100_000 {
                    return Err("expression budget".into());
                }
                return Ok(Lookup {
                    source,
                    index: index.clone(),
                    known,
                });
            }
            (NativeId::Length, [xs]) => format!("len({})", xs.clone().code()?),
            (NativeId::Append, [xs, x]) => {
                format!(
                    "tuple(tuple({}) + tuple([{}]))",
                    xs.clone().code()?,
                    x.clone().code()?
                )
            }
            (NativeId::Concat, [xs, ys]) => {
                format!(
                    "tuple(tuple({}) + tuple({}))",
                    xs.clone().code()?,
                    ys.clone().code()?
                )
            }
            (NativeId::Map | NativeId::Filter, [xs, callback]) => {
                let source = match xs {
                    Chars(s) => s.clone(),
                    other => other.clone().code()?,
                };
                let restore = self.straight_line;
                self.straight_line = false;
                let body = self
                    .apply(callback, vec![Code(item.clone())], depth + 1)?
                    .code()?;
                self.straight_line = restore;
                if id == NativeId::Map {
                    format!("tuple({body} for {item} in {source})")
                } else {
                    format!("tuple({item} for {item} in {source} if {body})")
                }
            }
            (NativeId::Fold, [Chars(text), initial, callback @ Closure(f, captures)])
                if captures.is_empty() =>
            {
                // Fold left over Unicode scalar values. The recursive call
                // consumes a strict prefix, then applies the checked step to
                // the last character. Dafny must prove termination and bounds.
                let func = &self.program.functions[*f].meta;
                let [(_, accumulator), (_, Ty::Str)] = func.parameters.as_slice() else {
                    return Err("unsupported character fold signature".into());
                };
                if !func.type_parameters.is_empty()
                    || accumulator != &func.return_type
                    || !matches!(accumulator, Ty::Int | Ty::Bool | Ty::Str | Ty::Named(..))
                {
                    return Err("unsupported character fold accumulator".into());
                }
                let ty = self.model.ty(self.program, accumulator)?;
                let restore = self.straight_line;
                self.straight_line = false;
                let step = self
                    .apply(
                        callback,
                        vec![Code("state".into()), Code("char".into())],
                        depth + 1,
                    )?
                    .code()?;
                self.straight_line = restore;
                let name = self.model.character_fold(*f, &ty, &step);
                let result = Code(format!("{name}({text}, {})", initial.clone().code()?));
                return records::typed(self.program, accumulator, result);
            }
            (NativeId::Fold, [List(items), init, callback]) => {
                let mut acc = init.clone();
                for val in items {
                    acc = self.apply(callback, vec![acc, val.clone()], depth + 1)?;
                }
                return Ok(acc);
            }
            (NativeId::Fold, [items, Code(initial), callback @ Closure(f, captures)]) => {
                // A left fold from False with acc || p(x) is any(p).
                // Require the precise short-circuit path to Return, and
                // prove p does not inspect the accumulator.
                let FuncBodyIr::Bytecode(chunk) = &self.program.functions[*f].body else {
                    return Err("unsupported native Fold".into());
                };
                let [
                    Op::LocalGet(0),
                    Op::Dup,
                    jump,
                    Op::Pop,
                    body @ ..,
                    Op::Return,
                ] = chunk.ops.as_slice()
                else {
                    return Err("unsupported native Fold".into());
                };
                let (quantifier, offset) = match (initial.as_str(), jump) {
                    ("False", Op::JumpIfTrue(n)) => ("any", *n),
                    ("True", Op::JumpIfFalse(n)) => ("all", *n),
                    _ => return Err("unsupported native Fold".into()),
                };
                if usize::try_from(offset).ok() != Some(body.len() + 1)
                    || body
                        .iter()
                        .any(|op| matches!(op, Op::LocalGet(0) | Op::LocalSet(0)))
                {
                    return Err("unsupported accumulator-dependent Fold".into());
                }
                // Membership avoids a quantifier over a potentially complex
                // conditional list and evaluates the captured value once.
                if quantifier == "any"
                    && let [Op::LocalGet(1), Op::CaptureGet(i), Op::Eq] = body
                    && self.program.functions[*f].meta.effect == Effect::Pure
                    && let Some(needle) = captures.get(*i as usize)
                {
                    return Ok(Code(format!(
                        "({} in {})",
                        needle.clone().code()?,
                        items.clone().code()?
                    )));
                }
                return self.quantify(
                    quantifier,
                    items,
                    callback,
                    vec![Code(initial.clone())],
                    depth,
                );
            }
            _ => return Err(format!("unsupported native {id:?}")),
        };
        Ok(Code(expr))
    }

    fn quantify(
        &mut self,
        quantifier: &str,
        values: &Value,
        predicate: &Value,
        mut args: Vec<Value>,
        depth: usize,
    ) -> Check<Value> {
        let item = format!("item{depth}");
        let source = match values {
            Value::Chars(s) => s.clone(),
            other => other.clone().code()?,
        };
        args.push(Value::Code(item.clone()));
        let restore = self.straight_line;
        self.straight_line = false;
        let test = self.apply(predicate, args, depth + 1)?.code()?;
        self.straight_line = restore;
        Ok(Value::Code(format!(
            "{quantifier}({test} for {item} in {source})"
        )))
    }

    fn apply(&mut self, callback: &Value, args: Vec<Value>, depth: usize) -> Check<Value> {
        match callback {
            Value::Closure(func, captures) => self.call(*func, args, captures.clone(), depth),
            Value::Native(native) if depth <= 48 => self.native(*native, args, depth),
            _ => Err("unknown callback".into()),
        }
    }

    fn call(
        &mut self,
        id: usize,
        args: Vec<Value>,
        captures: Vec<Value>,
        depth: usize,
    ) -> Check<Value> {
        let func = &self.program.functions[id];
        if depth > 48
            || func.meta.effect != Effect::Pure
            || func.meta.parameters.len() != args.len()
        {
            return Err("unsupported depth, effect or arity".into());
        }
        // std.* is reserved and bundled into the pinned 0.6.0 compiler.
        // Never specialize a workspace function by its short name.
        if func.meta.module == "std.list"
            && matches!(func.meta.name.as_str(), "any" | "all")
            && let [items, callback] = args.as_slice()
        {
            return self.quantify(&func.meta.name, items, callback, vec![], depth);
        }
        if let [Value::Lookup { source, index, .. }, Value::Code(fallback)] = args.as_slice()
            && func.meta.module == "std.option"
            && func.meta.name == "unwrap_or"
        {
            return Ok(Value::Code(self.model.get_int(source, index, fallback)));
        }
        if args.iter().any(|arg| matches!(arg, Value::Lookup { .. })) {
            return Err("unsupported consumer of list lookup".into());
        }
        match &func.body {
            FuncBodyIr::Native(n) => self.native(*n, args, depth),
            FuncBodyIr::Bytecode(chunk) => {
                let mut locals = vec![None; chunk.local_count.into()];
                for (i, arg) in args.into_iter().enumerate() {
                    locals[i] = Some(records::typed(
                        self.program,
                        &func.meta.parameters[i].1,
                        arg,
                    )?);
                }
                let value = self.run(
                    chunk,
                    Frame {
                        locals,
                        captures,
                        stack: vec![],
                        options: Default::default(),
                        payloads: Default::default(),
                        matched: Default::default(),
                        excluded: Default::default(),
                        function: id,
                    },
                    0,
                    depth,
                )?;
                records::typed(self.program, &func.meta.return_type, value)
            }
            _ => Err("foreign call".into()),
        }
    }

    fn run(
        &mut self,
        chunk: &finilei_ir::Chunk,
        mut frame: Frame,
        mut pc: usize,
        depth: usize,
    ) -> Check<Value> {
        use Value::Code;
        if depth > 48 {
            return Err("branch depth".into());
        }
        loop {
            self.fuel = self.fuel.checked_sub(1).ok_or("instruction budget")?;
            let op = chunk.ops.get(pc).ok_or("invalid instruction")?;
            pc += 1;
            // Replay the consumer in each branch. LocalSet must see the
            // chosen leaf too, as later arms can reload the same local.
            if matches!(op, Op::LocalSet(_) | Op::JumpIfNoMatch { .. })
                && matches!(frame.stack.last(), Some(Value::ResultChoice(..)))
                && let Value::ResultChoice(cond, yes, no) = frame.pop()?
            {
                let restore = self.straight_line;
                self.straight_line = false;
                let mut positive = frame.clone();
                positive.stack.push(*yes);
                frame.stack.push(*no);
                let a = self.run(chunk, positive, pc - 1, depth + 1)?;
                let b = self.run(chunk, frame, pc - 1, depth + 1)?;
                self.straight_line = restore;
                return Value::branch(cond, a, b);
            }
            let value = match *op {
                Op::LocalGet(i) => frame.locals[i as usize]
                    .clone()
                    .ok_or("uninitialized local")?,
                Op::LocalSet(i) => {
                    let mut value = frame.pop()?;
                    if self.straight_line
                        && let Code(s)
                        | Value::Outcome(_, s, _)
                        | Value::IntList(s)
                        | Value::Record(_, s)
                        | Value::OptionalRecord(_, s) = &mut value
                    {
                        let name = format!("temp{}", self.bindings.len());
                        self.bindings.push(format!("    {name} = {s}\n"));
                        if let Some(wrapper) = frame.payloads.get(s).cloned() {
                            frame.payloads.insert(name.clone(), wrapper);
                        }
                        *s = name;
                    }
                    frame.locals[i as usize] = Some(value);
                    continue;
                }
                Op::Pop => {
                    frame.pop()?;
                    continue;
                }
                Op::Dup => frame.stack.last().ok_or("empty stack")?.clone(),
                Op::Const(i) => Code(match &chunk.consts[i as usize] {
                    Const::Bool(b) => if *b { "True" } else { "False" }.into(),
                    Const::Int(i) => i.clone(),
                    Const::Str(s) => quote(s),
                }),
                Op::NegInt | Op::Not => {
                    let a = frame.pop()?.code()?;
                    if matches!(op, Op::Not) {
                        Code(format!("(not {a})"))
                    } else if let Some(i) = a.parse::<i64>().ok().and_then(i64::checked_neg) {
                        Code(i.to_string())
                    } else {
                        Code(format!("(- {a})"))
                    }
                }
                Op::ModInt => {
                    let divisor = frame.pop()?.code()?;
                    let dividend = frame.pop()?.code()?;
                    // Positive literal moduli are total, even if an enclosing
                    // Finilei expression discards the result.
                    if !divisor.bytes().all(|b| b.is_ascii_digit())
                        || !divisor.bytes().any(|b| b != b'0')
                    {
                        return Err("unsupported non-positive or dynamic modulus".into());
                    }
                    Code(format!("({dividend} % {divisor})"))
                }
                Op::Eq
                | Op::Ne
                | Op::Gt
                | Op::Ge
                | Op::Lt
                | Op::Le
                | Op::AddInt
                | Op::ConcatStr
                | Op::SubInt
                | Op::MulInt => {
                    let b = frame.pop()?.code()?;
                    let a = frame.pop()?.code()?;
                    // Preserve literal induction variables through addition.
                    // Overflow leaves the operation symbolic, never wrapped.
                    if matches!(op, Op::AddInt)
                        && let (Ok(x), Ok(y)) = (a.parse::<i64>(), b.parse::<i64>())
                        && let Some(n) = x.checked_add(y)
                    {
                        frame.stack.push(Code(n.to_string()));
                        continue;
                    }
                    let symbol = match op {
                        Op::Eq => "==",
                        Op::Ne => "!=",
                        Op::Gt => ">",
                        Op::Ge => ">=",
                        Op::Lt => "<",
                        Op::Le => "<=",
                        Op::SubInt => "-",
                        Op::MulInt => "*",
                        _ => "+",
                    };
                    Code(format!("({a} {symbol} {b})"))
                }
                Op::Jump(delta) if delta >= 0 => {
                    pc += delta as usize;
                    continue;
                }
                Op::JumpIfTrue(delta) | Op::JumpIfFalse(delta) if delta >= 0 => {
                    let cond = frame.pop()?.code()?;
                    let dest = pc + delta as usize;
                    let (yes, no) = if matches!(op, Op::JumpIfTrue(_)) {
                        (dest, pc)
                    } else {
                        (pc, dest)
                    };
                    let restore = self.straight_line;
                    self.straight_line = false;
                    let a = self.run(chunk, frame.clone(), yes, depth + 1)?;
                    let b = self.run(chunk, frame, no, depth + 1)?;
                    self.straight_line = restore;
                    return Value::branch(cond, a, b);
                }
                Op::MakeClosure { func, captures } => Value::Closure(func, frame.args(captures)?),
                Op::MakeNativeClosure(native) => Value::Native(native),
                Op::CaptureGet(i) => frame
                    .captures
                    .get(i as usize)
                    .ok_or("missing capture")?
                    .clone(),
                Op::MakeList(n) => {
                    let mut items = frame.args(n)?;
                    // Evaluate eager list arguments once before any branches.
                    if self.straight_line {
                        // A homogeneous list may mix concrete and generic
                        // calls. Borrow a concrete Option signature as a hint
                        // and let the Python lowerer check every assignment.
                        let hint = items
                            .iter()
                            .find_map(|v| match v {
                                Code(s) => frame.options.get(s).map(|t| format!(": {t}")),
                                _ => None,
                            })
                            .unwrap_or_default();
                        // TextReplace requires a visible, nonempty string literal.
                        for value in &mut items {
                            if let Code(s) = value
                                && !s.starts_with('\'')
                                && s.parse::<i64>().is_err()
                            {
                                let name = format!("temp{}", self.bindings.len());
                                self.bindings.push(format!("    {name}{hint} = {s}\n"));
                                *s = name;
                            }
                        }
                    }
                    Value::List(items)
                }
                Op::ListElem(i) | Op::ListRest(i) => {
                    let top = frame.stack.last().ok_or("missing list")?;
                    if let Value::List(items) = top {
                        let i = i as usize;
                        if matches!(op, Op::ListElem(_)) {
                            items.get(i).ok_or("list index")?.clone()
                        } else {
                            Value::List(items.get(i..).ok_or("list slice")?.to_vec())
                        }
                    } else {
                        use finilei_ir::MatchTag::{ListAtLeast, ListExact};
                        let subject = top.clone().code()?;
                        let Some(ListExact(n) | ListAtLeast(n)) = frame.matched.get(&subject)
                        else {
                            return Err("unconfirmed list length".into());
                        };
                        match op {
                            Op::ListElem(_) if i < *n => Code(format!("({subject})[{i}]")),
                            Op::ListRest(_) if i <= *n => Code(format!("({subject})[{i}:]")),
                            _ => return Err("unconfirmed list index".into()),
                        }
                    }
                }
                Op::CallValue(argc) => {
                    let args = frame.args(argc)?;
                    self.apply(&frame.pop()?, args, depth + 1)?
                }
                Op::CallFunc { func, argc } => {
                    let result = self.call(func, frame.args(argc)?, vec![], depth + 1)?;
                    let ty = &self.program.functions[func].meta.return_type;
                    if let Code(s) | Value::OptionalRecord(_, s) = &result
                        && matches!(ty, Ty::Option(t) if !matches!(**t, Ty::Param(_)))
                    {
                        frame
                            .options
                            .insert(s.clone(), self.model.ty(self.program, ty)?);
                    }
                    result
                }
                Op::CallNative { native, argc } => {
                    self.native(native, frame.args(argc)?, depth + 1)?
                }
                Op::MakeRecord {
                    decl,
                    variant,
                    fields,
                } => {
                    let args = frame
                        .args(fields)?
                        .into_iter()
                        .map(Value::code)
                        .collect::<Check<Vec<_>>>()?;
                    match self.program.declarations[decl].kind {
                        DeclKindMeta::Struct { .. } => {
                            if variant != 0
                                || args.len() != records::fields(self.program, decl)?.len()
                            {
                                return Err("invalid struct constructor".into());
                            }
                            let name = self.model.record(self.program, decl)?;
                            Value::Record(decl, format!("{name}({})", args.join(", ")))
                        }
                        DeclKindMeta::Enum { .. } => {
                            Code(self.model.variant(self.program, decl, variant, args)?)
                        }
                    }
                }
                Op::GetField(i) => {
                    let Value::Record(id, subject) = frame.pop()? else {
                        return Err("unresolved struct field access".into());
                    };
                    self.model.record(self.program, id)?;
                    let (field, ty) = records::fields(self.program, id)?
                        .get(i as usize)
                        .ok_or("invalid struct field")?;
                    records::typed(self.program, ty, Code(format!("({subject}).{field}")))?
                }
                Op::PeekField(i) => {
                    let subject = frame.stack.last().ok_or("missing record")?.clone().code()?;
                    let Some(finilei_ir::MatchTag::Variant { decl, variant }) =
                        frame.matched.get(&subject)
                    else {
                        return Err("unchecked field access".into());
                    };
                    let DeclKindMeta::Enum { variants } = &self.program.declarations[*decl].kind
                    else {
                        return Err("expected variant".into());
                    };
                    let (field, ty) = &variants[*variant as usize].fields[i as usize];
                    records::typed(self.program, ty, Code(format!("({subject}).{field}")))?
                }
                // Repacking an unchanged Some payload preserves its concrete
                // type even when the helper itself is generic.
                Op::MakeSome
                    if let Some(Code(v)) = frame.stack.last()
                        && frame.payloads.contains_key(v) =>
                {
                    let original = frame.payloads[v].clone();
                    frame.pop()?;
                    Code(original)
                }
                Op::MakeOk | Op::MakeErr => {
                    let result = &self.program.functions[frame.function].meta.return_type;
                    let code = self
                        .model
                        .wrap(self.program, result, op, frame.pop()?)?
                        .code()?;
                    Value::Outcome(
                        result.clone(),
                        code,
                        Some(if matches!(op, Op::MakeOk) {
                            finilei_ir::MatchTag::Ok
                        } else {
                            finilei_ir::MatchTag::Err
                        }),
                    )
                }
                Op::MakeSome => self.model.wrap(
                    self.program,
                    &self.program.functions[frame.function].meta.return_type,
                    op,
                    frame.pop()?,
                )?,
                Op::MakeNothing => {
                    let name = self.model.wrapper("Nothing", "", "");
                    Code(format!("{name}()"))
                }
                Op::UnpackWrapper
                    if let Some(Value::Lookup {
                        known: LookupResult::Present(v),
                        ..
                    }) = frame.stack.last() =>
                {
                    Code(v.clone())
                }
                Op::UnpackWrapper => {
                    let wrapped = frame.stack.last().ok_or("missing wrapper")?;
                    let value = wrapped.clone().code()?;
                    if let Value::Outcome(Ty::Result(ok, err), _, _) = wrapped {
                        let (field, ty) = match frame.matched.get(&value) {
                            Some(finilei_ir::MatchTag::Ok) => ("value", ok),
                            Some(finilei_ir::MatchTag::Err) => ("error", err),
                            _ => return Err("unconfirmed result payload".into()),
                        };
                        records::typed(self.program, ty, Code(format!("({value}).{field}")))?
                    } else {
                        if !matches!(frame.matched.get(&value), Some(finilei_ir::MatchTag::Some)) {
                            return Err("unconfirmed wrapper payload".into());
                        }
                        let payload = format!("({value}).value");
                        frame.payloads.insert(payload.clone(), value);
                        if let Value::OptionalRecord(id, _) = wrapped {
                            Value::Record(*id, payload)
                        } else {
                            Code(payload)
                        }
                    }
                }
                Op::JumpIfNoMatch { tag, offset } if offset >= 0 => {
                    if let Some(Value::Outcome(_, code, Some(actual))) = frame.stack.last() {
                        if *actual == tag {
                            frame.matched.insert(code.clone(), tag);
                        } else {
                            pc += offset as usize;
                        }
                        continue;
                    }
                    if let Some(Value::Lookup { known: value, .. }) = frame.stack.last() {
                        let present = match value {
                            LookupResult::Dynamic => {
                                return Err("unsupported dynamic list match".into());
                            }
                            LookupResult::Present(_) => true,
                            LookupResult::Absent => false,
                        };
                        let matches = match tag {
                            finilei_ir::MatchTag::Some => present,
                            finilei_ir::MatchTag::Nothing => !present,
                            _ => return Err("expected option match".into()),
                        };
                        if !matches {
                            pc += offset as usize;
                        }
                        continue;
                    }
                    if let Some(Value::List(items)) = frame.stack.last() {
                        use finilei_ir::MatchTag;
                        let matches = match tag {
                            MatchTag::ListExact(n) => items.len() == n as usize,
                            MatchTag::ListAtLeast(n) => items.len() >= n as usize,
                            _ => return Err("expected list match".into()),
                        };
                        if !matches {
                            pc += offset as usize;
                        }
                        continue;
                    }
                    let subject = frame
                        .stack
                        .last()
                        .ok_or("missing match subject")?
                        .clone()
                        .code()?;
                    frame.matched.insert(subject.clone(), tag);
                    let excluded = frame.excluded.entry(subject.clone()).or_default();
                    let condition = match (tag, frame.stack.last()) {
                        (
                            finilei_ir::MatchTag::Ok | finilei_ir::MatchTag::Err,
                            Some(Value::Outcome(Ty::Result(ok, err), _, _)),
                        ) => {
                            let (other, ctor, field, ty) = if tag == finilei_ir::MatchTag::Ok {
                                (finilei_ir::MatchTag::Err, "Ok", "value", ok)
                            } else {
                                (finilei_ir::MatchTag::Ok, "Err", "error", err)
                            };
                            let payload = self.model.ty(self.program, ty)?;
                            let name = self.model.wrapper(ctor, field, &payload);
                            (!excluded.contains(&other))
                                .then(|| format!("isinstance({subject}, {name})"))
                        }
                        _ => self.model.test(self.program, tag, &subject, excluded)?,
                    };
                    let Some(cond) = condition else {
                        continue;
                    };
                    let restore = self.straight_line;
                    self.straight_line = false;
                    let a = self.run(chunk, frame.clone(), pc, depth + 1)?;
                    frame.matched.remove(&subject);
                    frame.excluded.entry(subject).or_default().push(tag);
                    let b = self.run(chunk, frame, pc + offset as usize, depth + 1)?;
                    self.straight_line = restore;
                    return Value::branch(cond, a, b);
                }
                Op::Return if frame.stack.len() == 1 => return frame.pop(),
                _ => return Err(format!("unsupported instruction {op:?}")),
            };
            if value.expression_len() > 100_000 {
                return Err("expression budget".into());
            }
            frame.stack.push(value);
        }
    }
}

fn whitespace() -> String {
    quote(
        "\u{9}\u{a}\u{b}\u{c}\u{d} \u{85}\u{a0}\u{1680}\u{2000}\u{2001}\u{2002}\u{2003}\u{2004}\u{2005}\u{2006}\u{2007}\u{2008}\u{2009}\u{200a}\u{2028}\u{2029}\u{202f}\u{205f}\u{3000}",
    )
}

fn export(p: &Program, id: usize, model: &mut Model) -> Check<String> {
    let f = &p.functions[id].meta;
    if f.name.starts_with("Fini")
        || !f.type_parameters.is_empty()
        || !f.public
        || matches!(
            f.name.as_str(),
            "FiniOk"
                | "FiniErr"
                | "Err"
                | "Ok"
                | "FiniViolation"
                | "len"
                | "tuple"
                | "any"
                | "all"
                | "dataclass"
                | "Enum"
        )
    {
        return Err("unsupported export".into());
    }
    let mut args = vec![];
    let mut params = vec![];
    for (i, (_, ty)) in f.parameters.iter().enumerate() {
        // Finilei accepts both Python list and tuple, and returns a fresh
        // immutable tuple even for an identity function.
        let param = if matches!(ty, Ty::List(_)) {
            format!("tuple(param{i})")
        } else {
            format!("param{i}")
        };
        args.push(Value::Code(param));
        params.push(format!("param{i}: {}", model.ty(p, ty)?));
    }
    let result = model.ty(p, &f.return_type)?;
    let mut translator = Translator {
        program: p,
        fuel: 4096,
        bindings: vec![],
        straight_line: true,
        model: model.clone(),
    };
    let expr = translator.call(id, args, vec![], 0)?.code()?;
    if expr.len() > 100_000 {
        return Err("expression budget".into());
    }
    *model = translator.model;
    if !params.is_empty() {
        params.push("/".into());
    }
    let bindings = translator.bindings.concat();
    Ok(format!(
        "def {}({}) -> {result}:\n{bindings}    return {expr}\n",
        f.name,
        params.join(", ")
    ))
}

fn main() -> Check<()> {
    let path = std::env::args_os().nth(1);
    let p = if let Some(source) = &path {
        finilei_check::compile_path(std::path::Path::new(source))?
    } else {
        let mut text = String::new();
        std::io::stdin()
            .read_to_string(&mut text)
            .map_err(|e| e.to_string())?;
        finilei_check::compile_source(&text)?
    };
    let mut model = Model::default();
    let mut exports = String::new();
    let public = &p.modules[&p.entry];
    // Distinguish an exported type or constructor from a misspelled function
    // when a Python caller consumes a richer interface than this model covers.
    for (name, &(decl, variant)) in &public.variants {
        let mut candidate = model.clone();
        match candidate.constructor(&p, decl, variant, name) {
            Ok(def) if !name.starts_with("Fini") => {
                model = candidate;
                exports.push_str(&def);
            }
            _ => eprintln!("{name}: unsupported variant constructor"),
        }
    }
    for (name, &id) in &public.declarations {
        let mut candidate = model.clone();
        match candidate.struct_constructor(&p, id, name) {
            Ok(def) => {
                model = candidate;
                exports.push_str(&def);
            }
            Err(_) => eprintln!("{name}: unsupported named type constructor"),
        }
    }
    for name in ["Some", "Nothing", "Ok", "Err"] {
        eprintln!("{name}: unsupported wrapper constructor");
    }
    for (name, &id) in &public.functions {
        // Option wrappers are also constructed by Python callers. Retain the
        // complete input model even when the body needs unsupported bytecode.
        let f = &p.functions[id].meta;
        if f.public
            && f.effect == Effect::Pure
            && f.type_parameters.is_empty()
            && f.parameters.iter().any(|(_, t)| matches!(t, Ty::Option(_)))
        {
            let mut input = model.clone();
            if f.parameters.iter().all(|(_, t)| input.ty(&p, t).is_ok()) {
                model = input;
            }
        }
        let mut candidate = model.clone();
        match export(&p, id, &mut candidate) {
            Ok(def) => {
                model = candidate;
                exports.push_str(&def);
            }
            Err(error) => eprintln!("{name}: {error}"),
        }
    }
    if exports.is_empty() && path.is_none() {
        return Err("no supported exports".into());
    }
    print!("{}{exports}", model.render());
    Ok(())
}
