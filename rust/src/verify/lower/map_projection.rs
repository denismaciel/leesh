//! Normalize a guarded, order-independent map construction before selecting
//! function vs method lowering. Mutation safety is checked on the original AST.
use super::*;

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

fn project(original: &[py::Stmt], pair: &[py::Stmt]) -> Option<py::Expr> {
    let [py::Stmt::AnnAssign(init), py::Stmt::If(branch)] = pair else {
        return None;
    };
    let dest = name(&init.target)?;
    let empty = init.value.as_ref()?;
    if !matches!(empty.as_ref(),py::Expr::Dict(m) if m.items.is_empty())
        || !branch.elif_else_clauses.is_empty()
    {
        return None;
    }
    let [py::Stmt::For(scan)] = branch.body.as_slice() else {
        return None;
    };
    let py::Expr::Tuple(pair) = scan.target.as_ref() else {
        return None;
    };
    let [key, val] = pair.elts.as_slice() else {
        return None;
    };
    let (k, v) = (name(key)?, name(val)?);
    let [py::Stmt::Assign(write)] = scan.body.as_slice() else {
        return None;
    };
    let [py::Expr::Subscript(slot)] = write.targets.as_slice() else {
        return None;
    };
    let py::Expr::Call(iter) = scan.iter.as_ref() else {
        return None;
    };
    let py::Expr::Attribute(view) = iter.func.as_ref() else {
        return None;
    };
    if k == v
        || [k, v]
            .iter()
            .any(|id| matches!(*id, "_" | "self" | "cls") || *id == dest)
        || scan.is_async
        || !scan.orelse.is_empty()
        || view.attr.as_str() != "items"
        || !iter.arguments.args.is_empty()
        || !iter.arguments.keywords.is_empty()
        || name(&slot.value) != Some(dest)
        || name(&slot.slice) != Some(k)
    {
        return None;
    }
    // A comprehension has its own scope. Neither leaked loop variables nor
    // references to partially accumulated entries are representable here.
    if py::helpers::any_over_body(original, |expr| {
        let r = expr.range();
        let in_loop = scan.range.contains_range(r);
        if branch.range.contains_range(r)
            && (name(expr) == Some(dest) && r != slot.value.range()
                || matches!(
                    expr,
                    py::Expr::Named(_)
                        | py::Expr::Yield(_)
                        | py::Expr::YieldFrom(_)
                        | py::Expr::Lambda(_)
                ))
        {
            return true;
        }
        name(expr).is_some_and(|id| {
            (id == k || id == v) && (!in_loop || scan.iter.range().contains_range(r))
        })
    }) {
        return None;
    }
    let comp = py::Expr::DictComp(py::ExprDictComp {
        node_index: Default::default(),
        range: scan.range,
        key: Some(slot.slice.clone()),
        value: write.value.clone(),
        generators: vec![py::Comprehension {
            range: scan.range,
            node_index: Default::default(),
            is_async: false,
            target: (*scan.target).clone(),
            iter: (*scan.iter).clone(),
            ifs: vec![],
        }]
        .into(),
    });
    Some(py::Expr::If(py::ExprIf {
        node_index: Default::default(),
        range: branch.range,
        test: branch.test.clone(),
        body: Box::new(comp),
        orelse: empty.clone(),
    }))
}

pub(super) fn normalize(original: &[py::Stmt], body: &mut py::Suite) {
    for stmt in &mut *body {
        if let py::Stmt::Match(m) = stmt {
            for case in &mut m.cases {
                normalize(original, &mut case.body);
            }
        }
    }
    for i in (0..body.len().saturating_sub(1)).rev() {
        if let Some(value) = project(original, &body[i..=i + 1])
            && let py::Stmt::AnnAssign(init) = &mut body[i]
        {
            init.value = Some(Box::new(value));
            body.remove(i + 1);
        }
    }
}
