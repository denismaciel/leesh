//! Recognize a guarded callback map. This establishes only the parser's
//! shape. Its caller must separately prove that the input is a permitted ordered sequence.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Inputs {
    Lists,
    ListsAndTuples,
}

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

fn list_guard(guard: &py::StmtIf, raw: &str) -> Option<(Inputs, &'static [&'static str])> {
    let [py::Stmt::Raise(failure)] = guard.body.as_slice() else {
        return None;
    };
    // A hidden yield makes this a generator function. A walrus could
    // shadow a builtin throughout the function, even on the success path.
    if !guard.elif_else_clauses.is_empty()
        || failure.exc.is_none()
        || failure.cause.is_some()
        || py::helpers::any_over_body(&guard.body, |e| {
            matches!(
                e,
                py::Expr::Named(_)
                    | py::Expr::Yield(_)
                    | py::Expr::YieldFrom(_)
                    | py::Expr::Await(_)
            )
        })
    {
        return None;
    }
    let py::Expr::UnaryOp(negated) = guard.test.as_ref() else {
        return None;
    };
    let py::Expr::Call(check) = negated.operand.as_ref() else {
        return None;
    };
    let [source, classes] = check.arguments.args.as_slice() else {
        return None;
    };
    if negated.op != py::UnaryOp::Not
        || name(&check.func) != Some("isinstance")
        || !check.arguments.keywords.is_empty()
        || name(source) != Some(raw)
    {
        return None;
    }
    // tuple is also the constructor in the return expression.
    const BASIC: &[&str] = &["isinstance", "list", "tuple"];
    if name(classes) == Some("list") {
        return Some((Inputs::Lists, BASIC));
    }
    let py::Expr::Tuple(types) = classes else {
        return None;
    };
    match types.elts.as_slice() {
        [one] if name(one) == Some("list") => Some((Inputs::Lists, BASIC)),
        [one, two] if name(one) == Some("list") && name(two) == Some("tuple") => {
            Some((Inputs::ListsAndTuples, BASIC))
        }
        [a, b, c, d]
            if name(a) == Some("list")
                && name(b) == Some("tuple")
                && name(c) == Some("set")
                && name(d) == Some("frozenset") =>
        {
            Some((
                Inputs::ListsAndTuples,
                &["isinstance", "list", "tuple", "set", "frozenset"],
            ))
        }
        _ => None,
    }
}

fn tuple_map(ret: &py::StmtReturn, raw: &str, parse: &str) -> bool {
    let Some(py::Expr::Call(ctor)) = ret.value.as_deref() else {
        return false;
    };
    let [py::Expr::Generator(iter)] = ctor.arguments.args.as_slice() else {
        return false;
    };
    let [clause] = iter.generators.as_slice() else {
        return false;
    };
    let Some(item) = name(&clause.target) else {
        return false;
    };
    let py::Expr::Call(apply) = iter.elt.as_ref() else {
        return false;
    };
    name(&ctor.func) == Some("tuple")
        && ctor.arguments.keywords.is_empty()
        && !clause.is_async
        && clause.ifs.is_empty()
        && item != raw
        && item != parse
        && name(&clause.iter) == Some(raw)
        && name(&apply.func) == Some(parse)
        && apply.arguments.keywords.is_empty()
        && matches!(apply.arguments.args.as_slice(), [arg] if name(arg) == Some(item))
}

pub(super) fn recognizes(
    lowerer: &Lowerer,
    owner: &str,
    f: &py::StmtFunctionDef,
) -> Result<Option<Inputs>, VerifyError> {
    let parameters = &f.parameters;
    let [source, callback] = parameters.args.as_slice() else {
        return Ok(None);
    };
    let pm = lowerer.loader.get(owner);
    let start = pm.line_index.line_of(f.name.range().start().to_usize());
    let end = pm.line_index.line_of(f.range().end().to_usize());
    if f.is_async
        || !f.decorator_list.is_empty()
        || !parameters.posonlyargs.is_empty()
        || !parameters.kwonlyargs.is_empty()
        || parameters.vararg.is_some()
        || parameters.kwarg.is_some()
        || source.default.is_some()
        || callback.default.is_some()
        || pm.specs.fn_specs.contains_key(&start)
        || pm
            .specs
            .inline_specs
            .iter()
            .any(|s| (start..=end).contains(&s.line))
    {
        return Ok(None);
    }
    let mut body = f.body.as_slice();
    if body.first().is_some_and(is_docstring_stmt) {
        body = &body[1..];
    }
    let [py::Stmt::If(guard), py::Stmt::Return(ret)] = body else {
        return Ok(None);
    };
    let raw = source.parameter.name.as_str();
    let parse = callback.parameter.name.as_str();
    let Some((inputs, builtins)) = list_guard(guard, raw) else {
        return Ok(None);
    };
    if raw == parse
        || builtins.contains(&raw)
        || builtins.contains(&parse)
        || !tuple_map(ret, raw, parse)
    {
        return Ok(None);
    }
    if let Some(tp) = &f.type_params {
        let [py::TypeParam::TypeVar(t)] = tp.type_params.as_slice() else {
            return Ok(None);
        };
        if t.bound.is_some() || t.default.is_some() || builtins.contains(&t.name.as_str()) {
            return Ok(None);
        }
    }
    pm.require_unique(f.name.as_str())?;
    for builtin in builtins {
        lowerer.check_builtin(owner, builtin, &LocalEnv::default(), start)?;
    }
    Ok(Some(inputs))
}
