//! A composite must return every draw exactly once. Project the parameter
//! back to its draw variables, so no existential values need to be guessed.
use super::records::Part;
use super::*;

pub(super) fn predicates(
    imports: &Imports<'_>,
    target: &str,
    annotation: &py::Expr,
    f: &py::StmtFunctionDef,
) -> Result<Vec<String>, String> {
    let [param] = f.parameters.args.as_slice() else {
        return Err("expected @composite def strategy(draw)".into());
    };
    let draw = param.name().as_str();
    if f.is_async
        || f.type_params.is_some()
        || f.parameters.len() != 1
        || param.default.is_some()
        || imports.contains_key(draw)
    {
        return Err("expected a single unshadowed draw parameter".into());
    }
    let Some((py::Stmt::Return(ret), statements)) = f.body.split_last() else {
        return Err("composite must end in return".into());
    };
    let result = ret.value.as_deref().ok_or("expected a composite result")?;
    let parts = match result {
        py::Expr::Tuple(t) => {
            let py::Expr::Subscript(sub) = annotation else {
                return Err("expected tuple annotation".into());
            };
            let py::Expr::Tuple(types) = sub.slice.as_ref() else {
                return Err("expected fixed tuple annotation".into());
            };
            if ident(&sub.value) != Some("tuple")
                || types.elts.len() != t.elts.len()
                || t.elts.len() < 2
            {
                return Err("composite result does not match tuple annotation".into());
            }
            types
                .elts
                .iter()
                .zip(&t.elts)
                .enumerate()
                .map(|(i, (ty, value))| Part {
                    target: format!("{target}.{i}"),
                    ty,
                    value,
                })
                .collect()
        }
        py::Expr::Call(c) if ident(&c.func) != Some(draw) => records::parts(
            imports,
            target,
            annotation,
            &c.func,
            &c.arguments.args,
            &c.arguments.keywords,
        )?,
        _ => vec![Part {
            target: target.to_owned(),
            ty: annotation,
            value: result,
        }],
    };
    let mut outputs = HashMap::new();
    let mut direct = Vec::new();
    for part in parts {
        if let Some(name) = ident(part.value) {
            if outputs.insert(name, part).is_some() {
                return Err("repeated composite result".into());
            }
        } else {
            direct.push(part);
        }
    }
    let mut previous = HashMap::new();
    let mut out = vec![];
    for stmt in statements {
        let py::Stmt::Assign(a) = stmt else {
            return Err("expected straight-line draw assignments".into());
        };
        let [lhs] = a.targets.as_slice() else {
            return Err("expected one draw target".into());
        };
        let name = ident(lhs).ok_or("expected a draw variable")?;
        if name == draw || imports.contains_key(name) {
            return Err("shadowed composite variable".into());
        }
        let part = outputs
            .remove(name)
            .ok_or("each draw must be returned exactly once")?;
        out.extend(draw_domain(imports, draw, &part, &a.value, &previous)?);
        if ident(part.ty) == Some("int") {
            previous.insert(name, part.target);
        }
    }
    if !outputs.is_empty() {
        return Err("unbound composite result".into());
    }
    for part in direct {
        out.extend(draw_domain(imports, draw, &part, part.value, &previous)?);
    }
    Ok(out)
}

fn draw_domain(
    imports: &Imports<'_>,
    draw: &str,
    part: &Part<'_>,
    expr: &py::Expr,
    previous: &HashMap<&str, String>,
) -> Result<Vec<String>, String> {
    let Some(c) = expr.as_call_expr() else {
        return Err("expected draw(strategy)".into());
    };
    let [arg] = c.arguments.args.as_slice() else {
        return Err("expected one draw argument".into());
    };
    if ident(&c.func) != Some(draw) || !c.arguments.keywords.is_empty() {
        return Err("expected draw(strategy)".into());
    }
    // One dependent endpoint is always satisfiable, unlike arbitrary ranges.
    if ident(part.ty) == Some("int")
        && let Some(s) = arg.as_call_expr()
        && resolve(&s.func, imports).as_deref() == Some("hypothesis.strategies.integers")
        && s.arguments.args.is_empty()
        && let [kw] = s.arguments.keywords.as_slice()
        && let Some(value) = ident(&kw.value).and_then(|name| previous.get(name))
    {
        let op = match kw.arg.as_ref().map(|n| n.as_str()) {
            Some("min_value") => ">=",
            Some("max_value") => "<=",
            _ => return Err("expected min_value or max_value".into()),
        };
        return Ok(vec![format!("{} {op} {value}", part.target)]);
    }
    strategy(imports, &part.target, part.ty, arg, 1)
}
