//! Expand a constructor's sole **{key: parser(data.get(key)) for key in (...)}
//! into the same ordinary keyword ASTs that a handwritten call would use.
use super::*;

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

// Only substitute the single key read in a direct lookup. This grammar
// contains no scopes in which a replacement could capture another name.
fn key_read<'a>(value: &'a mut py::Expr, env: &LocalEnv) -> Option<&'a mut py::Expr> {
    let (source, key) = match value {
        py::Expr::Name(_) => return Some(value),
        py::Expr::Subscript(s) => (name(&s.value)?, s.slice.as_mut()),
        py::Expr::Call(c) if c.arguments.keywords.is_empty() => {
            let py::Expr::Attribute(attr) = c.func.as_ref() else {
                return None;
            };
            let [key] = c.arguments.args.as_mut_slice() else {
                return None;
            };
            if attr.attr.as_str() != "get" {
                return None;
            }
            (name(&attr.value)?, key)
        }
        _ => return None,
    };
    matches!(env.vars.get(source), Some((_, Type::Map(k,_))) if **k == Type::Str).then_some(key)
}

pub(super) fn expand(
    lowerer: &Lowerer,
    module: &str,
    record: &str,
    arguments: &py::Arguments,
    env: &LocalEnv,
) -> Result<py::Arguments, VerifyError> {
    let invalid = || {
        lowerer.err_node(
            module,
            arguments.range(),
            "unsupported constructor keyword comprehension",
        )
    };
    let [kw] = arguments.keywords.as_slice() else {
        return Err(invalid());
    };
    let py::Expr::DictComp(comp) = &kw.value else {
        return Err(invalid());
    };
    let [clause] = comp.generators.as_ref() else {
        return Err(invalid());
    };
    let key = name(&clause.target).ok_or_else(invalid)?;
    if !arguments.args.is_empty()
        || clause.is_async
        || !clause.ifs.is_empty()
        || comp.key.as_deref().and_then(name) != Some(key)
        || env.vars.contains_key(key)
        || env.local_fns.contains_key(key)
    {
        return Err(invalid());
    }
    let keys = match &clause.iter {
        py::Expr::Tuple(t) => t.elts.as_slice(),
        py::Expr::List(l) => l.elts.as_slice(),
        _ => return Err(invalid()),
    };
    if keys.is_empty() {
        return Err(invalid());
    }
    if let py::Expr::Call(c) = comp.value.as_ref()
        && let Some(helper) = name(&c.func)
    {
        if c.arguments.args.len() != 1
            || !c.arguments.keywords.is_empty()
            || helper == key
            || env.vars.contains_key(helper)
            || env.local_fns.contains_key(helper)
        {
            return Err(invalid());
        }
        lowerer.check_helper_name(module, helper, c.func.range())?;
    }
    let meta = &lowerer.dataclass_meta[record];
    let mut expanded = arguments.clone();
    expanded.keywords.clear();
    let mut seen = HashSet::new();
    for literal in keys {
        let py::Expr::StringLiteral(s) = literal else {
            return Err(lowerer.err_node(
                module,
                literal.range(),
                "constructor keys must be literal strings",
            ));
        };
        let field = s.value.to_str();
        if !seen.insert(field) || !meta.fields.iter().any(|f| f.init && f.py_name == field) {
            return Err(lowerer.err_node(
                module,
                literal.range(),
                "duplicate or invalid constructor key",
            ));
        }
        let mut value = (*comp.value).clone();
        let lookup = match &mut value {
            py::Expr::Call(c) if name(&c.func).is_some() => &mut c.arguments.args[0],
            other => other,
        };
        let Some(read) = key_read(lookup, env).filter(|read| name(read) == Some(key)) else {
            return Err(lowerer.err_node(
                module,
                comp.value.range(),
                "expected a direct lookup of the comprehension key",
            ));
        };
        *read = literal.clone();
        expanded.keywords.push(py::Keyword {
            node_index: Default::default(),
            range: kw.range,
            arg: Some(py::Identifier::new(field, literal.range())),
            value,
        });
    }
    Ok(expanded)
}
