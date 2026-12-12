//! Validate a collection of unique keys and freeze per-key child sequences.
//! Recognize the whole loop, including the output write and both freezes.
use super::*;
use py::comparable::ComparableExpr;

fn name(expr: &py::Expr) -> Option<&str> {
    Some(expr.as_name_expr()?.id.as_str())
}

fn unary<'a>(expr: &'a py::Expr, function: &str) -> Option<&'a py::Expr> {
    let c = expr.as_call_expr()?;
    let [arg] = c.arguments.args.as_ref() else {
        return None;
    };
    (name(&c.func)? == function && c.arguments.keywords.is_empty()).then_some(arg)
}

fn assignment(stmt: &py::StmtAssign) -> Option<(&py::Expr, &py::Expr)> {
    let [target] = stmt.targets.as_slice() else {
        return None;
    };
    Some((target, &stmt.value))
}

fn guard<'a>(branch: &'a py::StmtIf, key: Option<&str>) -> Option<&'a py::ExprCompare> {
    let [py::Stmt::Raise(raise)] = branch.body.as_ref() else {
        return None;
    };
    let c = raise.exc.as_deref()?.as_call_expr()?;
    if !branch.elif_else_clauses.is_empty()
        || raise.cause.is_some()
        || name(&c.func)? != "ValueError"
        || !c.arguments.keywords.is_empty()
    {
        return None;
    }
    match c.arguments.args.as_ref() {
        [] | [py::Expr::StringLiteral(_)] => (),
        [py::Expr::FString(s)]
            if key.is_some()
                && s.value.iter().all(|part| match part {
                    py::FStringPartRef::Literal(_) => true,
                    py::FStringPartRef::FString(f) => f.elements.iter().all(|e| match e {
                        py::InterpolatedStringElement::Literal(_) => true,
                        py::InterpolatedStringElement::Interpolation(i) => {
                            i.format_spec.is_none() && name(&i.expression) == key
                        }
                    }),
                }) => {}
        _ => return None,
    }
    branch.test.as_compare_expr()
}

fn duplicate<'a>(branch: &'a py::StmtIf, key: Option<&str>) -> Option<&'a py::Expr> {
    let test = guard(branch, key)?;
    let [left, right] = test.operands.as_ref() else {
        return None;
    };
    let source = unary(left, "len")?;
    let copy = unary(unary(right, "len")?, "set")?;
    (test.ops.as_ref() == [py::CmpOp::NotEq]
        && ComparableExpr::from(source) == ComparableExpr::from(copy))
    .then_some(source)
}

fn freeze<'a>(stmt: &'a py::StmtExpr, field: &str, factory: &str) -> Option<&'a py::Expr> {
    let c = stmt.value.as_call_expr()?;
    let attr = c.func.as_attribute_expr()?;
    let [receiver, py::Expr::StringLiteral(key), rhs] = c.arguments.args.as_ref() else {
        return None;
    };
    if name(&attr.value)? != "object"
        || attr.attr.as_str() != "__setattr__"
        || !c.arguments.keywords.is_empty()
        || name(receiver)? != "self"
        || key.value.to_str() != field
    {
        return None;
    }
    unary(rhs, factory)
}

fn collection<'a>(
    ctx: &GuardContext<'_>,
    annotation: &'a py::Expr,
    kind: &str,
) -> Option<&'a py::Expr> {
    let sub = annotation.as_subscript_expr()?;
    let id = name(&sub.value)?;
    ctx.module.require_unique(id).ok()?;
    let import = ctx.module.imports.get(id)?;
    (matches!(import.module.as_str(), "collections.abc" | "typing") && import.name == kind)
        .then_some(&sub.slice)
}

fn annotation<'a>(ctx: &'a GuardContext<'_>, field: &str) -> Option<&'a py::Expr> {
    let py::Stmt::ClassDef(class) = &ctx.module.stmts[ctx.meta.class_stmt_idx] else {
        return None;
    };
    let mut anns = class.body.iter().filter_map(|s| match s {
        py::Stmt::AnnAssign(a) if name(&a.target) == Some(field) => Some(a.annotation.as_ref()),
        _ => None,
    });
    let ann = anns.next()?;
    anns.next().is_none().then_some(ann)
}

fn strings(ctx: &GuardContext<'_>, ann: &py::Expr) -> bool {
    if collection(ctx, ann, "Sequence").and_then(name) == Some("str") {
        return true;
    }
    matches!(ann, py::Expr::Subscript(s) if name(&s.value) == Some("tuple")
        && matches!(s.slice.as_ref(), py::Expr::Tuple(t) if matches!(t.elts.as_slice(), [item, py::Expr::EllipsisLiteral(_)] if name(item) == Some("str"))))
}

pub(super) fn steps(ctx: &GuardContext<'_>, hook: &py::StmtFunctionDef) -> Option<Vec<Step>> {
    let [
        py::Stmt::If(first),
        py::Stmt::Assign(keys),
        py::Stmt::AnnAssign(acc),
        py::Stmt::For(items),
        py::Stmt::Expr(freeze_inputs),
        py::Stmt::Expr(freeze_mapping),
    ] = hook.body.as_ref()
    else {
        return None;
    };
    let [
        py::Stmt::If(missing),
        py::Stmt::Assign(convert),
        py::Stmt::If(repeated),
        py::Stmt::Assign(write),
    ] = items.body.as_ref()
    else {
        return None;
    };
    let builtins = [
        "str",
        "dict",
        "tuple",
        "set",
        "len",
        "object",
        "frozendict",
        "ValueError",
    ];
    if !plain_method(hook)
        || items.is_async
        || !items.orelse.is_empty()
        || !builtins.iter().all(|n| ctx.unshadowed(n))
    {
        return None;
    }
    let input = duplicate(first, None)?;
    let field = ctx.data_field(input)?;
    let (keys, init) = assignment(keys)?;
    let set = name(keys)?;
    if ComparableExpr::from(unary(init, "set")?) != ComparableExpr::from(input)
        || !matches!(&field.ty, Type::Seq(t) if **t == Type::Str)
        || !strings(ctx, annotation(ctx, &field.py_name)?)
        || ComparableExpr::from(freeze(freeze_inputs, &field.py_name, "tuple")?)
            != ComparableExpr::from(input)
    {
        return None;
    }

    let mapping = items.iter.as_call_expr()?;
    let method = mapping.func.as_attribute_expr()?;
    let children = ctx.data_field(&method.value)?;
    if method.attr.as_str() != "items"
        || !mapping.arguments.args.is_empty()
        || !mapping.arguments.keywords.is_empty()
        || !matches!(&children.ty, Type::Map(k, v) if **k == Type::Str && **v == field.ty)
    {
        return None;
    }
    let ann = collection(ctx, annotation(ctx, &children.py_name)?, "Mapping")?.as_tuple_expr()?;
    let [k, v] = ann.elts.as_slice() else {
        return None;
    };
    if name(k)? != "str" || !strings(ctx, v) {
        return None;
    }

    let out = name(&acc.target)?;
    let expected = ruff_python_parser::parse_expression("dict[str, tuple[str, ...]]")
        .ok()?
        .into_syntax();
    if !matches!(acc.value.as_deref(), Some(py::Expr::Dict(d)) if d.items.is_empty())
        || ComparableExpr::from(acc.annotation.as_ref())
            != ComparableExpr::from(expected.body.as_ref())
        || name(freeze(freeze_mapping, &children.py_name, "frozendict")?)? != out
    {
        return None;
    }
    let [key, values] = items.target.as_tuple_expr()?.elts.as_slice() else {
        return None;
    };
    let key = name(key)?;
    let values = name(values)?;
    let test = guard(missing, Some(key))?;
    let [lhs, rhs] = test.operands.as_ref() else {
        return None;
    };
    if test.ops.as_ref() != [py::CmpOp::NotIn] || name(lhs)? != key || name(rhs)? != set {
        return None;
    }
    let (tuple, source) = assignment(convert)?;
    let tuple = name(tuple)?;
    let (target, value) = assignment(write)?;
    let target = target.as_subscript_expr()?;
    let mut reserved = HashSet::from(builtins);
    reserved.insert("self");
    if ![set, out, key, values, tuple]
        .into_iter()
        .all(|id| reserved.insert(id))
        || name(unary(source, "tuple")?)? != values
        || name(duplicate(repeated, Some(key))?)? != tuple
        || name(&target.value)? != out
        || name(&target.slice)? != key
        || name(value)? != tuple
    {
        return None;
    }

    // Each original key is written exactly once. Tuple and frozendict
    // preserve these values in the immutable sequence/map representation.
    let xs = format!("{}.{}", ctx.record, field.name);
    let map = format!("{}.{}", ctx.record, children.name);
    Some(vec![
        Step::Check(format!(
            "forall i, j :: 0 <= i < j < |{xs}| ==> {xs}[i] != {xs}[j]"
        )),
        Step::Check(format!("forall k :: k in {map} ==> k in {xs}")),
        Step::Check(format!(
            "forall k, i, j :: k in {map} && 0 <= i < j < |{map}[k]| ==> {map}[k][i] != {map}[k][j]"
        )),
    ])
}
