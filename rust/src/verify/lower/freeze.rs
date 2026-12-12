//! Recover a recursive freeze only when the two complete comprehensions
//! preserve all mapping keys, element order and unchanged scalar leaves.
use super::*;

fn name(e: &py::Expr) -> Option<&str> {
    Some(e.as_name_expr()?.id.as_str())
}

fn unary<'a>(e: &'a py::Expr, f: &str) -> Option<&'a py::Expr> {
    let c = e.as_call_expr()?;
    let [arg] = c.arguments.args.as_slice() else {
        return None;
    };
    (name(&c.func)? == f && c.arguments.keywords.is_empty()).then_some(arg)
}

fn single(clauses: &[py::Comprehension]) -> Option<&py::Comprehension> {
    let [clause] = clauses else { return None };
    (!clause.is_async && clause.ifs.is_empty()).then_some(clause)
}

fn branch<'a>(s: &'a py::Stmt, input: &str) -> Option<(&'a py::Expr, &'a py::Expr)> {
    let py::Stmt::If(i) = s else { return None };
    let [py::Stmt::Return(r)] = i.body.as_ref() else {
        return None;
    };
    let c = i.test.as_call_expr()?;
    let [arg, types] = c.arguments.args.as_slice() else {
        return None;
    };
    if name(&c.func)? != "isinstance"
        || !i.elif_else_clauses.is_empty()
        || !c.arguments.keywords.is_empty()
        || name(arg)? != input
    {
        return None;
    }
    Some((types, r.value.as_deref()?))
}

// Return the original input and the recursive function being applied.
pub(super) fn mapping(e: &py::Expr) -> Option<(&py::Expr, &str)> {
    let py::Expr::DictComp(comp) = unary(e, "frozendict")? else {
        return None;
    };
    let g = single(&comp.generators)?;
    let [k, v] = g.target.as_tuple_expr()?.elts.as_slice() else {
        return None;
    };
    let it = g.iter.as_call_expr()?;
    let attr = it.func.as_attribute_expr()?;
    let recur = name(&comp.value.as_call_expr()?.func)?;
    if attr.attr.as_str() != "items"
        || !it.arguments.args.is_empty()
        || !it.arguments.keywords.is_empty()
        || name(k)? == name(v)?
        || [name(k)?, name(v)?].contains(&recur)
        || name(comp.key.as_deref()?)? != name(k)?
        || name(unary(&comp.value, recur)?)? != name(v)?
    {
        return None;
    }
    Some((&attr.value, recur))
}

pub(super) fn recognizes(pm: &ParsedModule, f: &py::StmtFunctionDef) -> Option<()> {
    let p = &f.parameters;
    let [parameter] = p.args.as_slice() else {
        return None;
    };
    let arg = parameter.parameter.name.as_str();
    let recur = f.name.as_str();
    if f.is_async
        || !f.decorator_list.is_empty()
        || f.type_params.is_some()
        || !p.posonlyargs.is_empty()
        || !p.kwonlyargs.is_empty()
        || p.vararg.is_some()
        || p.kwarg.is_some()
        || parameter.default.is_some()
        || arg == recur
        || name(parameter.parameter.annotation.as_deref()?)? != "object"
        || name(f.returns.as_deref()?)? != "object"
    {
        return None;
    }
    pm.require_unique(recur).ok()?;
    let start = pm.line_index.line_of(f.name.range().start().to_usize());
    let end = pm.line_index.line_of(f.range().end().to_usize());
    if pm.specs.fn_specs.get(&start).is_some_and(|s| {
        s.assume_pure || !s.requires.is_empty() || !s.ensures.is_empty() || !s.decreases.is_empty()
    }) || pm
        .specs
        .inline_specs
        .iter()
        .any(|s| (start..=end).contains(&s.line))
    {
        return None;
    }
    let mut body = f.body.as_slice();
    if body.first().is_some_and(is_docstring_stmt) {
        body = &body[1..];
    }
    let [dict, seq, py::Stmt::Return(leaf)] = body else {
        return None;
    };
    let (mapping_type, dict_result) = branch(dict, arg)?;
    let alias = name(mapping_type)?;
    pm.require_unique(alias).ok()?;
    let import = pm.imports.get(alias)?;
    if !matches!(import.module.as_str(), "collections.abc" | "typing")
        || import.name != "Mapping"
        || alias == arg
        || alias == recur
    {
        return None;
    }
    for id in ["object", "list", "tuple", "isinstance", "frozendict"] {
        pm.require_unique(id).ok()?;
        if [alias, arg, recur].contains(&id)
            || pm.classes.contains_key(id)
            || pm.constants.contains_key(id)
            || pm.functions.contains_key(id)
            || pm.imports.contains_key(id)
            || pm.module_imports.contains_key(id)
            || pm.type_aliases.contains_key(id)
        {
            return None;
        }
    }
    let (source, callback) = mapping(dict_result)?;
    let (classes, seq_result) = branch(seq, arg)?;
    let [a, b] = classes.as_tuple_expr()?.elts.as_slice() else {
        return None;
    };
    let py::Expr::Generator(g) = unary(seq_result, "tuple")? else {
        return None;
    };
    let clause = single(&g.generators)?;
    let item = name(&clause.target)?;
    (name(source)? == arg
        && callback == recur
        && name(a)? == "list"
        && name(b)? == "tuple"
        && name(&clause.iter)? == arg
        && item != recur
        && name(unary(&g.elt, recur)?)? == item
        && name(leaf.value.as_deref()?)? == arg)
        .then_some(())
}

pub(super) fn apply(value: Expr) -> Expr {
    Expr::Call {
        callee: "Py'Freeze".into(),
        args: vec![value],
    }
}
