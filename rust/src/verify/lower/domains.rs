//! Caller obligations for pure helpers. Never restrict a selected root.
//! Only unconditional operations on parameters can be moved to the interface.
use super::*;

pub(super) fn infer(decl: &mut FunctionDecl) {
    let Some(FnBody::Expr(body)) = &decl.body else {
        return;
    };
    let mut conditions = Vec::new();
    let mut expr = body;
    // Keep each assertion in the body too. The generated precondition must be
    // discharged at every call and cannot silently turn into a root assumption.
    while let Expr::Let { var, val, body } = expr {
        let Expr::Assert {
            expr: check,
            body: tail,
            ..
        } = body.as_ref()
        else {
            break;
        };
        if check != var || !simple(val) {
            break;
        }
        conditions.push(format_expr_for_spec(val));
        expr = tail;
    }
    let param_type = |name: &str| decl.params.iter().find(|p| p.name == name).map(|p| &p.ty);
    match expr {
        Expr::FloorDiv { right, .. }
        | Expr::BinOp {
            op: BinOp::Div,
            right,
            ..
        } => {
            let denominator = match right.as_ref() {
                Expr::IntToReal(e) => e.as_ref(),
                e => e,
            };
            if let Expr::Var(n) = denominator
                && matches!(param_type(n), Some(Type::Int | Type::Real))
            {
                conditions.push(format!("{n} != 0"));
            }
        }
        Expr::Index { target, index }
            if let Expr::Var(xs) = target.as_ref()
                && simple(index) =>
        {
            let i = format_expr_for_spec(index);
            match param_type(xs) {
                Some(Type::Seq(_)) => conditions.push(format!("0 <= ({i}) < |{xs}|")),
                Some(Type::Map(..)) => conditions.push(format!("({i}) in {xs}")),
                _ => (),
            }
        }
        _ => (),
    }
    for condition in conditions {
        if !decl.requires.contains(&condition) {
            decl.requires.push(condition);
            decl.requires_locs.push(decl.loc.clone());
        }
    }
}

fn simple(e: &Expr) -> bool {
    match e {
        Expr::Var(_) | Expr::BoolLit(_) | Expr::IntLit(_) => true,
        Expr::OptionIsSome(v)
        | Expr::OptionIsNone(v)
        | Expr::Len(v)
        | Expr::UnaryOp { expr: v, .. } => simple(v),
        Expr::BinOp { op, left, right } => *op != BinOp::Div && simple(left) && simple(right),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => simple(cond) && simple(then_br) && simple(else_br),
        _ => false,
    }
}
