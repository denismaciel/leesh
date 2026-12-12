//! Struct identity is the checked program's declaration index, never a
//! field shape. The VM lowers updates to GetField and a fresh MakeRecord.
use super::{Check, DeclKindMeta, Program, Ty, Value};

pub fn fields(p: &Program, id: usize) -> Check<&[(String, Ty)]> {
    let decl = p.declarations.get(id).ok_or("unknown record")?;
    let DeclKindMeta::Struct { fields } = &decl.kind else {
        return Err("expected struct".into());
    };
    if decl.opaque || !decl.type_parameters.is_empty() {
        return Err("opaque or generic struct".into());
    }
    Ok(fields)
}

pub fn identifier(name: &str) -> bool {
    const RESERVED: &str = "False None True and as assert async await break class continue def del elif else except finally for from global if import in is lambda nonlocal not or pass raise return try while with yield";
    name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !RESERVED.split_whitespace().any(|kw| kw == name)
}

// Only attach a declaration from a compiler-checked signature, field or
// constructor. A raw expression with no provenance cannot select a field.
pub fn typed(p: &Program, ty: &Ty, value: Value) -> Check<Value> {
    // Retain checked payload types for Result matches. The runtime tags
    // are shared across payloads, but the generated dataclasses are not.
    if matches!(ty, Ty::Result(..)) {
        return match value {
            Value::Code(code) => Ok(Value::Outcome(ty.clone(), code, None)),
            Value::ResultChoice(cond, a, b) => {
                Value::branch(cond, typed(p, ty, *a)?, typed(p, ty, *b)?)
            }
            Value::Outcome(ref original, _, _) if original == ty => Ok(value),
            _ => Err("incompatible Result argument".into()),
        };
    }
    if matches!(ty, Ty::List(inner) if **inner == Ty::Int)
        && let Value::Code(xs) = value
    {
        return Ok(Value::IntList(xs));
    }
    let (wrapped, inner) = match ty {
        Ty::Option(inner) => (true, inner.as_ref()),
        other => (false, other),
    };
    if let Ty::Named(id, args) = inner
        && matches!(p.declarations[*id].kind, DeclKindMeta::Struct { .. })
    {
        fields(p, *id)?;
        let compatible = match &value {
            Value::Code(_) => true,
            Value::Record(other, _) => !wrapped && other == id,
            Value::OptionalRecord(other, _) => wrapped && other == id,
            _ => false,
        };
        if !args.is_empty() || !compatible {
            return Err("incompatible struct argument".into());
        }
        let constructor = if wrapped {
            Value::OptionalRecord
        } else {
            Value::Record
        };
        return Ok(constructor(*id, value.code()?));
    }
    Ok(value)
}
