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

fn scalar(t: &Ty) -> Check<&'static str> {
    match t {
        Ty::Int => Ok("int"),
        Ty::Bool => Ok("bool"),
        Ty::Str => Ok("str"),
        _ => Err(format!("unsupported scalar {t:?}")),
    }
}

#[derive(Clone)]
enum Value {
    Code(String),
    Chars(String),
    Closure(usize),
    List(Vec<Value>),
}

impl Value {
    fn code(self) -> Check<String> {
        match self {
            Self::Code(c) => Ok(c),
            _ => Err("expected scalar expression".into()),
        }
    }
}

#[derive(Clone)]
struct Frame {
    locals: Vec<Option<Value>>,
    stack: Vec<Value>,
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
    error: Option<usize>,
}

impl Translator<'_> {
    fn native(&mut self, id: NativeId, args: Vec<Value>, depth: usize) -> Check<Value> {
        use Value::*;
        let item = format!("item{depth}");
        let expr = match (id, args.as_slice()) {
            (NativeId::TextLength, [Code(s)]) => format!("len({s})"),
            (NativeId::TextChars, [Code(s)]) => return Ok(Chars(s.clone())),
            (NativeId::TextJoin, [Code(xs), Code(sep)]) => format!("({sep}).join({xs})"),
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
                format!("[word{depth} for word{depth} in ({words}).split(' ') if word{depth}]")
            }
            (NativeId::Map, [Chars(s), Closure(f)]) => {
                let restore = self.straight_line;
                self.straight_line = false;
                let mapped = self.call(*f, vec![Code(item.clone())], depth + 1)?.code()?;
                self.straight_line = restore;
                format!("[{mapped} for {item} in {s}]")
            }
            (NativeId::Fold, [List(items), init, Closure(f)]) => {
                let mut acc = init.clone();
                for val in items {
                    acc = self.call(*f, vec![acc, val.clone()], depth + 1)?;
                }
                return Ok(acc);
            }
            _ => return Err(format!("unsupported native {id:?}")),
        };
        Ok(Code(expr))
    }

    fn call(&mut self, id: usize, args: Vec<Value>, depth: usize) -> Check<Value> {
        let func = &self.program.functions[id];
        if depth > 48
            || func.meta.effect != Effect::Pure
            || func.meta.parameters.len() != args.len()
        {
            return Err("unsupported depth, effect or arity".into());
        }
        match &func.body {
            FuncBodyIr::Native(n) => self.native(*n, args, depth),
            FuncBodyIr::Bytecode(chunk) => {
                let mut locals = vec![None; chunk.local_count.into()];
                for (i, arg) in args.into_iter().enumerate() {
                    locals[i] = Some(arg);
                }
                self.run(
                    chunk,
                    Frame {
                        locals,
                        stack: vec![],
                    },
                    0,
                    depth,
                )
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
            let value = match *op {
                Op::LocalGet(i) => frame.locals[i as usize]
                    .clone()
                    .ok_or("uninitialized local")?,
                Op::LocalSet(i) => {
                    let mut value = frame.pop()?;
                    if self.straight_line
                        && let Code(s) = &value
                    {
                        let name = format!("temp{}", self.bindings.len());
                        self.bindings.push(format!("    {name} = {s}\n"));
                        value = Code(name);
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
                    Code(format!(
                        "({} {a})",
                        if matches!(op, Op::Not) { "not" } else { "-" }
                    ))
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
                    let a = self.run(chunk, frame.clone(), yes, depth + 1)?.code()?;
                    let b = self.run(chunk, frame, no, depth + 1)?.code()?;
                    self.straight_line = restore;
                    return Ok(Code(format!("({a} if {cond} else {b})")));
                }
                Op::MakeClosure { func, captures: 0 } => Value::Closure(func),
                Op::MakeList(n) => Value::List(frame.args(n)?),
                Op::CallFunc { func, argc } => self.call(func, frame.args(argc)?, depth + 1)?,
                Op::CallNative { native, argc } => {
                    self.native(native, frame.args(argc)?, depth + 1)?
                }
                Op::MakeRecord {
                    decl,
                    variant,
                    fields: 0,
                } if self.error == Some(decl) => {
                    let DeclKindMeta::Enum { variants } = &self.program.declarations[decl].kind
                    else {
                        return Err("expected enum".into());
                    };
                    Code(format!("FiniViolation.{}", variants[variant as usize].name))
                }
                Op::MakeOk | Op::MakeErr => {
                    let ctor = if matches!(op, Op::MakeOk) {
                        "Ok"
                    } else {
                        "Err"
                    };
                    Code(format!("Fini{ctor}({})", frame.pop()?.code()?))
                }
                Op::Return if frame.stack.len() == 1 => return frame.pop(),
                _ => return Err(format!("unsupported instruction {op:?}")),
            };
            if matches!(&value,Code(s)|Value::Chars(s) if s.len()>100_000) {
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

fn export(p: &Program, id: usize, signature: &mut Option<(String, usize)>) -> Check<String> {
    let f = &p.functions[id].meta;
    if !f.type_parameters.is_empty()
        || !f.public
        || matches!(
            f.name.as_str(),
            "FiniOk"
                | "FiniErr"
                | "Err"
                | "Ok"
                | "FiniViolation"
                | "len"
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
        args.push(Value::Code(format!("param{i}")));
        params.push(format!("param{i}: {}", scalar(ty)?));
    }
    let sig = if let Ty::Result(ok, err) = &f.return_type {
        let Ty::Named(decl, types) = err.as_ref() else {
            return Err("expected error enum".into());
        };
        let DeclKindMeta::Enum { variants } = &p.declarations[*decl].kind else {
            return Err("expected enum".into());
        };
        if !types.is_empty() || variants.is_empty() || variants.iter().any(|v| !v.fields.is_empty())
        {
            return Err("expected simple enum".into());
        }
        let pair = (scalar(ok)?.to_string(), *decl);
        if signature.as_ref().is_some_and(|s| s != &pair) {
            return Err("mixed result signatures".into());
        }
        Some(pair)
    } else {
        None
    };
    let mut translator = Translator {
        program: p,
        fuel: 4096,
        bindings: vec![],
        straight_line: true,
        error: sig.as_ref().map(|s| s.1),
    };
    let expr = translator.call(id, args, 0)?.code()?;
    if expr.len() > 100_000 {
        return Err("expression budget".into());
    }
    let result = if sig.is_some() {
        *signature = sig;
        "FiniOk | FiniErr"
    } else {
        scalar(&f.return_type)?
    };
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
    let mut signature = None;
    let mut exports = String::new();
    let public = &p.modules[&p.entry];
    // Distinguish an exported type or constructor from a misspelled function
    // when a Python caller consumes a richer interface than this model covers.
    for name in public.variants.keys() {
        eprintln!("{name}: unsupported variant constructor");
    }
    for name in public.declarations.keys() {
        eprintln!("{name}: unsupported named type constructor");
    }
    for name in ["Some", "Nothing", "Ok", "Err"] {
        eprintln!("{name}: unsupported wrapper constructor");
    }
    for (name, &id) in &public.functions {
        match export(&p, id, &mut signature) {
            Ok(def) => exports.push_str(&def),
            Err(error) => eprintln!("{name}: {error}"),
        }
    }
    if exports.is_empty() && path.is_none() {
        return Err("no supported exports".into());
    }
    if let Some((ok, decl)) = signature {
        let DeclKindMeta::Enum { variants } = &p.declarations[decl].kind else {
            unreachable!()
        };
        println!(
            "from dataclasses import dataclass\nfrom enum import Enum\nclass FiniViolation(Enum):"
        );
        for v in variants {
            println!("    {} = '{}'", v.name, v.name);
        }
        println!(
            "@dataclass(frozen=True)\nclass FiniOk:\n    value: {ok}\n@dataclass(frozen=True)\nclass FiniErr:\n    error: FiniViolation"
        );
    }
    print!("{exports}");
    Ok(())
}
