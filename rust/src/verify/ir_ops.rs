//! Pure IR traversals: substitution, free variables, union rewriting, and prelude scanning.

use crate::verify::ir::{
    Expr, FnBody, FunctionDecl, MatchPattern, PreludeNeeds, Stmt, TimeDeltaArg, Type,
};
use std::collections::HashSet;

/// Collect all standalone dataclass names referenced in `ty`.
pub fn collect_standalone_dataclasses(ty: &Type, out: &mut HashSet<String>) {
    match ty {
        Type::Dataclass(name) => {
            out.insert(name.clone());
        }
        Type::Option(inner) | Type::Seq(inner) | Type::Set(inner) => {
            collect_standalone_dataclasses(inner, out);
        }
        Type::Map(k, v) | Type::Result(k, v) => {
            collect_standalone_dataclasses(k, out);
            collect_standalone_dataclasses(v, out);
        }
        Type::Callable { params, result, .. } => {
            for param in params {
                collect_standalone_dataclasses(param, out);
            }
            collect_standalone_dataclasses(result, out);
        }
        Type::Tuple(elems) => {
            for e in elems {
                collect_standalone_dataclasses(e, out);
            }
        }
        _ => {}
    }
}

/// Collect all binder variable names occurring inside `expr` (for avoiding quantifier shadowing).
pub fn collect_binder_names(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Exists {
            var, iter, body, ..
        }
        | Expr::Forall {
            var, iter, body, ..
        } => {
            out.insert(var.clone());
            collect_binder_names(iter, out);
            collect_binder_names(body, out);
        }
        Expr::SetComp {
            var,
            iter,
            cond,
            elt,
        } => {
            out.insert(var.clone());
            collect_binder_names(iter, out);
            if let Some(c) = cond {
                collect_binder_names(c, out);
            }
            collect_binder_names(elt, out);
        }
        Expr::MapComp {
            var,
            map,
            cond,
            val,
        } => {
            out.insert(var.clone());
            collect_binder_names(map, out);
            if let Some(c) = cond {
                collect_binder_names(c, out);
            }
            collect_binder_names(val, out);
        }
        Expr::SeqMap { idx_var, len, body } => {
            out.insert(idx_var.clone());
            collect_binder_names(len, out);
            collect_binder_names(body, out);
        }
        Expr::Let { var, val, body } => {
            out.insert(var.clone());
            collect_binder_names(val, out);
            collect_binder_names(body, out);
        }
        Expr::UnaryOp { expr: inner, .. }
        | Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner)
        | Expr::EnumValue { expr: inner, .. }
        | Expr::EnumParse { expr: inner, .. }
        | Expr::UnionVariantTest { target: inner, .. }
        | Expr::UnionUnwrap { target: inner, .. }
        | Expr::FieldAccess { target: inner, .. }
        | Expr::TupleIndex { target: inner, .. }
        | Expr::OptionIsNone(inner)
        | Expr::OptionIsSome(inner)
        | Expr::OptionValue(inner)
        | Expr::StrOrNone(inner)
        | Expr::IsEmptyOrNone(inner)
        | Expr::PyTruthy(inner)
        | Expr::IntToReal(inner)
        | Expr::IntFromReal(inner)
        | Expr::MathCeil(inner)
        | Expr::Strip(inner)
        | Expr::CollapseWhitespace(inner)
        | Expr::StripCasefold(inner)
        | Expr::Casefold(inner)
        | Expr::Lower(inner)
        | Expr::Upper(inner)
        | Expr::DateTimeTimestamp(inner)
        | Expr::TimeDeltaTotalSeconds(inner)
        | Expr::TimeDeltaDays(inner)
        | Expr::Weekday(inner)
        | Expr::DateOf(inner)
        | Expr::FormatDateIso(inner)
        | Expr::UuidHex(inner)
        | Expr::UuidToString(inner)
        | Expr::ParseUuid(inner)
        | Expr::IsAlnum(inner)
        | Expr::IntToString(inner)
        | Expr::RealToString(inner)
        | Expr::MapKeys(inner)
        | Expr::MapKeysSeq(inner)
        | Expr::SetToSeq(inner)
        | Expr::SeqToSet(inner)
        | Expr::SeqReversed(inner)
        | Expr::DedupeSeq(inner)
        | Expr::Len(inner)
        | Expr::Assert { body: inner, .. } => collect_binder_names(inner, out),
        Expr::BinOp { left, right, .. }
        | Expr::FloorDiv { left, right }
        | Expr::PowInt {
            base: left,
            exp: right,
        }
        | Expr::MinInt(left, right)
        | Expr::StrLt(left, right)
        | Expr::UuidLt(left, right)
        | Expr::MaxInt(left, right)
        | Expr::MinReal(left, right)
        | Expr::MaxReal(left, right)
        | Expr::StartsWith {
            s: left,
            prefix: right,
        }
        | Expr::EndsWith {
            s: left,
            suffix: right,
        }
        | Expr::ContainsStr {
            s: left,
            sub: right,
        }
        | Expr::Rstrip {
            s: left,
            chars: right,
        }
        | Expr::Lstrip {
            s: left,
            chars: right,
        }
        | Expr::SplitFirst {
            s: left,
            sep: right,
        }
        | Expr::RsplitFirst {
            s: left,
            sep: right,
        }
        | Expr::Rpartition {
            s: left,
            sep: right,
        }
        | Expr::Uuid5 {
            ns: left,
            name: right,
        }
        | Expr::SlicePrefix { s: left, n: right }
        | Expr::SliceSuffix { s: left, n: right }
        | Expr::JoinStr {
            sep: left,
            xs: right,
        }
        | Expr::MapGet {
            map: left,
            key: right,
        }
        | Expr::Index {
            target: left,
            index: right,
        }
        | Expr::OptionOrElse {
            opt: left,
            fallback: right,
            ..
        }
        | Expr::DateTimeCombine {
            date: left,
            time: right,
        } => {
            collect_binder_names(left, out);
            collect_binder_names(right, out);
        }
        Expr::ReplaceStr { s, old, new_s } => {
            collect_binder_names(s, out);
            collect_binder_names(old, out);
            collect_binder_names(new_s, out);
        }
        Expr::SliceRange { s, lo, hi } => {
            collect_binder_names(s, out);
            collect_binder_names(lo, out);
            collect_binder_names(hi, out);
        }
        Expr::MapUpdate { map, key, val } => {
            collect_binder_names(map, out);
            collect_binder_names(key, out);
            collect_binder_names(val, out);
        }
        Expr::SeqUpdate { seq, index, val } => {
            collect_binder_names(seq, out);
            collect_binder_names(index, out);
            collect_binder_names(val, out);
        }
        Expr::DatatypeUpdate { target, updates } => {
            collect_binder_names(target, out);
            for (_, v) in updates {
                collect_binder_names(v, out);
            }
        }
        Expr::Slice { target, start, end } => {
            collect_binder_names(target, out);
            if let Some(s) = start {
                collect_binder_names(s, out);
            }
            if let Some(e) = end {
                collect_binder_names(e, out);
            }
        }
        Expr::MapLit(pairs) => {
            for (k, v) in pairs {
                collect_binder_names(k, out);
                collect_binder_names(v, out);
            }
        }
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            for a in [
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            ]
            .into_iter()
            .flatten()
            {
                collect_binder_names(&a.expr, out);
            }
        }
        Expr::TimeCtor {
            hour,
            minute,
            second,
            microsecond,
        } => {
            for a in [hour, minute, second, microsecond].into_iter().flatten() {
                collect_binder_names(a, out);
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_binder_names(cond, out);
            collect_binder_names(then_br, out);
            collect_binder_names(else_br, out);
        }
        Expr::Match { scrutinee, arms } => {
            collect_binder_names(scrutinee, out);
            for (pat, body) in arms {
                if let MatchPattern::CtorBind(_, v) = pat {
                    out.insert(v.clone());
                }
                collect_binder_names(body, out);
            }
        }
        Expr::Call { args, .. }
        | Expr::DataclassCtor { args, .. }
        | Expr::UnionWrap { args, .. }
        | Expr::TupleLit(args)
        | Expr::SeqLit(args)
        | Expr::SetLit(args) => {
            for a in args {
                collect_binder_names(a, out);
            }
        }
        Expr::MethodCall { target, args, .. } => {
            collect_binder_names(target, out);
            for a in args {
                collect_binder_names(a, out);
            }
        }
        Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::EmptyMap { .. }
        | Expr::NoneLit
        | Expr::DateMax
        | Expr::UuidNamespace(_)
        | Expr::Var(_)
        | Expr::This
        | Expr::EnumLit { .. } => {}
    }
}

/// Collect standalone dataclass names appearing in explicit `Stmt` type annotations.
pub fn collect_standalone_dataclasses_in_stmts(stmts: &[Stmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::VarDecl { ty: Some(t), .. } | Stmt::VarDeclUninit { ty: t, .. } => {
                collect_standalone_dataclasses(t, out);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_standalone_dataclasses_in_stmts(then_body, out);
                collect_standalone_dataclasses_in_stmts(else_body, out);
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    collect_standalone_dataclasses_in_stmts(body, out);
                }
            }
            Stmt::While { body, .. } => {
                collect_standalone_dataclasses_in_stmts(body, out);
            }
            Stmt::Located(_, inner) => {
                collect_standalone_dataclasses_in_stmts(std::slice::from_ref(inner.as_ref()), out);
            }
            _ => {}
        }
    }
}

/// Substitute `Var(var)` with `replacement` throughout `expr` (respecting binders).
pub fn subst_expr(expr: &Expr, var: &str, replacement: &Expr) -> Expr {
    match expr {
        Expr::Var(name) if name == var => replacement.clone(),
        Expr::Var(_)
        | Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::EmptyMap { .. }
        | Expr::NoneLit
        | Expr::DateMax
        | Expr::UuidNamespace(_)
        | Expr::This
        | Expr::EnumLit { .. } => expr.clone(),
        Expr::Some(inner) => Expr::Some(Box::new(subst_expr(inner, var, replacement))),
        Expr::Ok(inner) => Expr::Ok(Box::new(subst_expr(inner, var, replacement))),
        Expr::Err(inner) => Expr::Err(Box::new(subst_expr(inner, var, replacement))),
        Expr::EnumValue { enum_name, expr } => Expr::EnumValue {
            enum_name: enum_name.clone(),
            expr: Box::new(subst_expr(expr, var, replacement)),
        },
        Expr::EnumParse { enum_name, expr } => Expr::EnumParse {
            enum_name: enum_name.clone(),
            expr: Box::new(subst_expr(expr, var, replacement)),
        },
        Expr::DataclassCtor {
            type_name,
            qualified,
            args,
        } => Expr::DataclassCtor {
            type_name: type_name.clone(),
            qualified: *qualified,
            args: args
                .iter()
                .map(|a| subst_expr(a, var, replacement))
                .collect(),
        },
        Expr::UnionWrap {
            union_name,
            ctor_name,
            qualified,
            args,
        } => Expr::UnionWrap {
            union_name: union_name.clone(),
            ctor_name: ctor_name.clone(),
            qualified: *qualified,
            args: args
                .iter()
                .map(|a| subst_expr(a, var, replacement))
                .collect(),
        },
        Expr::UnionVariantTest {
            target,
            union_name,
            ctor_name,
        } => Expr::UnionVariantTest {
            target: Box::new(subst_expr(target, var, replacement)),
            union_name: union_name.clone(),
            ctor_name: ctor_name.clone(),
        },
        Expr::UnionUnwrap {
            target,
            union_name,
            ctor_name,
            field_name,
            is_merged,
        } => Expr::UnionUnwrap {
            target: Box::new(subst_expr(target, var, replacement)),
            union_name: union_name.clone(),
            ctor_name: ctor_name.clone(),
            field_name: field_name.clone(),
            is_merged: *is_merged,
        },
        Expr::FieldAccess { target, field } => Expr::FieldAccess {
            target: Box::new(subst_expr(target, var, replacement)),
            field: field.clone(),
        },
        Expr::MethodCall {
            target,
            method,
            args,
        } => Expr::MethodCall {
            target: Box::new(subst_expr(target, var, replacement)),
            method: method.clone(),
            args: args
                .iter()
                .map(|a| subst_expr(a, var, replacement))
                .collect(),
        },
        Expr::TupleLit(elts) => Expr::TupleLit(
            elts.iter()
                .map(|e| subst_expr(e, var, replacement))
                .collect(),
        ),
        Expr::TupleIndex { target, index } => Expr::TupleIndex {
            target: Box::new(subst_expr(target, var, replacement)),
            index: *index,
        },
        Expr::Index { target, index } => Expr::Index {
            target: Box::new(subst_expr(target, var, replacement)),
            index: Box::new(subst_expr(index, var, replacement)),
        },
        Expr::Slice { target, start, end } => Expr::Slice {
            target: Box::new(subst_expr(target, var, replacement)),
            start: start
                .as_ref()
                .map(|e| Box::new(subst_expr(e, var, replacement))),
            end: end
                .as_ref()
                .map(|e| Box::new(subst_expr(e, var, replacement))),
        },
        Expr::OptionIsNone(inner) => {
            Expr::OptionIsNone(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::OptionIsSome(inner) => {
            Expr::OptionIsSome(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::OptionValue(inner) => {
            Expr::OptionValue(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::OptionOrElse {
            opt,
            fallback,
            empty_str_is_falsy,
        } => Expr::OptionOrElse {
            opt: Box::new(subst_expr(opt, var, replacement)),
            fallback: Box::new(subst_expr(fallback, var, replacement)),
            empty_str_is_falsy: *empty_str_is_falsy,
        },
        Expr::StrOrNone(inner) => Expr::StrOrNone(Box::new(subst_expr(inner, var, replacement))),
        Expr::IsEmptyOrNone(inner) => {
            Expr::IsEmptyOrNone(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::PyTruthy(inner) => Expr::PyTruthy(Box::new(subst_expr(inner, var, replacement))),
        Expr::UnaryOp { op, expr } => Expr::UnaryOp {
            op: *op,
            expr: Box::new(subst_expr(expr, var, replacement)),
        },
        Expr::BinOp { op, left, right } => Expr::BinOp {
            op: *op,
            left: Box::new(subst_expr(left, var, replacement)),
            right: Box::new(subst_expr(right, var, replacement)),
        },
        Expr::IntToReal(inner) => Expr::IntToReal(Box::new(subst_expr(inner, var, replacement))),
        Expr::FloorDiv { left, right } => Expr::FloorDiv {
            left: Box::new(subst_expr(left, var, replacement)),
            right: Box::new(subst_expr(right, var, replacement)),
        },
        Expr::IntFromReal(inner) => {
            Expr::IntFromReal(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::MathCeil(inner) => Expr::MathCeil(Box::new(subst_expr(inner, var, replacement))),
        Expr::MinInt(a, b) => Expr::MinInt(
            Box::new(subst_expr(a, var, replacement)),
            Box::new(subst_expr(b, var, replacement)),
        ),
        Expr::StrLt(a, b) => Expr::StrLt(
            Box::new(subst_expr(a, var, replacement)),
            Box::new(subst_expr(b, var, replacement)),
        ),
        Expr::UuidLt(a, b) => Expr::UuidLt(
            Box::new(subst_expr(a, var, replacement)),
            Box::new(subst_expr(b, var, replacement)),
        ),
        Expr::MaxInt(a, b) => Expr::MaxInt(
            Box::new(subst_expr(a, var, replacement)),
            Box::new(subst_expr(b, var, replacement)),
        ),
        Expr::MinReal(a, b) => Expr::MinReal(
            Box::new(subst_expr(a, var, replacement)),
            Box::new(subst_expr(b, var, replacement)),
        ),
        Expr::MaxReal(a, b) => Expr::MaxReal(
            Box::new(subst_expr(a, var, replacement)),
            Box::new(subst_expr(b, var, replacement)),
        ),
        Expr::SetLit(elts) => Expr::SetLit(
            elts.iter()
                .map(|e| subst_expr(e, var, replacement))
                .collect(),
        ),
        Expr::SeqLit(elts) => Expr::SeqLit(
            elts.iter()
                .map(|e| subst_expr(e, var, replacement))
                .collect(),
        ),
        Expr::MapLit(pairs) => Expr::MapLit(
            pairs
                .iter()
                .map(|(k, v)| {
                    (
                        subst_expr(k, var, replacement),
                        subst_expr(v, var, replacement),
                    )
                })
                .collect(),
        ),
        Expr::MapGet { map, key } => Expr::MapGet {
            map: Box::new(subst_expr(map, var, replacement)),
            key: Box::new(subst_expr(key, var, replacement)),
        },
        Expr::MapUpdate { map, key, val } => Expr::MapUpdate {
            map: Box::new(subst_expr(map, var, replacement)),
            key: Box::new(subst_expr(key, var, replacement)),
            val: Box::new(subst_expr(val, var, replacement)),
        },
        Expr::SeqUpdate { seq, index, val } => Expr::SeqUpdate {
            seq: Box::new(subst_expr(seq, var, replacement)),
            index: Box::new(subst_expr(index, var, replacement)),
            val: Box::new(subst_expr(val, var, replacement)),
        },
        Expr::MapKeys(inner) => Expr::MapKeys(Box::new(subst_expr(inner, var, replacement))),
        Expr::MapComp {
            var: v,
            map,
            cond,
            val,
        } => {
            let map = Box::new(subst_expr(map, var, replacement));
            if v == var {
                Expr::MapComp {
                    var: v.clone(),
                    map,
                    cond: cond.clone(),
                    val: val.clone(),
                }
            } else {
                Expr::MapComp {
                    var: v.clone(),
                    map,
                    cond: cond
                        .as_ref()
                        .map(|c| Box::new(subst_expr(c, var, replacement))),
                    val: Box::new(subst_expr(val, var, replacement)),
                }
            }
        }
        Expr::SetComp {
            var: v,
            iter,
            cond,
            elt,
        } => {
            let iter = Box::new(subst_expr(iter, var, replacement));
            if v == var {
                Expr::SetComp {
                    var: v.clone(),
                    iter,
                    cond: cond.clone(),
                    elt: elt.clone(),
                }
            } else {
                Expr::SetComp {
                    var: v.clone(),
                    iter,
                    cond: cond
                        .as_ref()
                        .map(|c| Box::new(subst_expr(c, var, replacement))),
                    elt: Box::new(subst_expr(elt, var, replacement)),
                }
            }
        }
        Expr::SeqMap { idx_var, len, body } => {
            let len = Box::new(subst_expr(len, var, replacement));
            let body = if idx_var == var {
                body.clone()
            } else {
                Box::new(subst_expr(body, var, replacement))
            };
            Expr::SeqMap {
                idx_var: idx_var.clone(),
                len,
                body,
            }
        }
        Expr::Exists {
            var: v,
            iter,
            is_seq,
            body,
        } => {
            let iter = Box::new(subst_expr(iter, var, replacement));
            let body = if v == var {
                body.clone()
            } else {
                Box::new(subst_expr(body, var, replacement))
            };
            Expr::Exists {
                var: v.clone(),
                iter,
                is_seq: *is_seq,
                body,
            }
        }
        Expr::Forall {
            var: v,
            iter,
            is_seq,
            body,
        } => {
            let iter = Box::new(subst_expr(iter, var, replacement));
            let body = if v == var {
                body.clone()
            } else {
                Box::new(subst_expr(body, var, replacement))
            };
            Expr::Forall {
                var: v.clone(),
                iter,
                is_seq: *is_seq,
                body,
            }
        }
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| subst_expr(a, var, replacement))
                .collect(),
        },
        Expr::StartsWith { s, prefix } => Expr::StartsWith {
            s: Box::new(subst_expr(s, var, replacement)),
            prefix: Box::new(subst_expr(prefix, var, replacement)),
        },
        Expr::EndsWith { s, suffix } => Expr::EndsWith {
            s: Box::new(subst_expr(s, var, replacement)),
            suffix: Box::new(subst_expr(suffix, var, replacement)),
        },
        Expr::ContainsStr { s, sub } => Expr::ContainsStr {
            s: Box::new(subst_expr(s, var, replacement)),
            sub: Box::new(subst_expr(sub, var, replacement)),
        },
        Expr::ReplaceStr { s, old, new_s } => Expr::ReplaceStr {
            s: Box::new(subst_expr(s, var, replacement)),
            old: Box::new(subst_expr(old, var, replacement)),
            new_s: Box::new(subst_expr(new_s, var, replacement)),
        },
        Expr::MapKeysSeq(inner) => Expr::MapKeysSeq(Box::new(subst_expr(inner, var, replacement))),
        Expr::SetToSeq(inner) => Expr::SetToSeq(Box::new(subst_expr(inner, var, replacement))),
        Expr::SeqToSet(inner) => Expr::SeqToSet(Box::new(subst_expr(inner, var, replacement))),
        Expr::SeqReversed(inner) => {
            Expr::SeqReversed(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::DedupeSeq(inner) => Expr::DedupeSeq(Box::new(subst_expr(inner, var, replacement))),
        Expr::TimeCtor {
            hour,
            minute,
            second,
            microsecond,
        } => Expr::TimeCtor {
            hour: hour
                .as_ref()
                .map(|e| Box::new(subst_expr(e, var, replacement))),
            minute: minute
                .as_ref()
                .map(|e| Box::new(subst_expr(e, var, replacement))),
            second: second
                .as_ref()
                .map(|e| Box::new(subst_expr(e, var, replacement))),
            microsecond: microsecond
                .as_ref()
                .map(|e| Box::new(subst_expr(e, var, replacement))),
        },
        Expr::DateTimeCombine { date, time } => Expr::DateTimeCombine {
            date: Box::new(subst_expr(date, var, replacement)),
            time: Box::new(subst_expr(time, var, replacement)),
        },
        Expr::Strip(inner) => Expr::Strip(Box::new(subst_expr(inner, var, replacement))),
        Expr::Rstrip { s, chars } => Expr::Rstrip {
            s: Box::new(subst_expr(s, var, replacement)),
            chars: Box::new(subst_expr(chars, var, replacement)),
        },
        Expr::Lstrip { s, chars } => Expr::Lstrip {
            s: Box::new(subst_expr(s, var, replacement)),
            chars: Box::new(subst_expr(chars, var, replacement)),
        },
        Expr::SplitFirst { s, sep } => Expr::SplitFirst {
            s: Box::new(subst_expr(s, var, replacement)),
            sep: Box::new(subst_expr(sep, var, replacement)),
        },
        Expr::RsplitFirst { s, sep } => Expr::RsplitFirst {
            s: Box::new(subst_expr(s, var, replacement)),
            sep: Box::new(subst_expr(sep, var, replacement)),
        },
        Expr::Rpartition { s, sep } => Expr::Rpartition {
            s: Box::new(subst_expr(s, var, replacement)),
            sep: Box::new(subst_expr(sep, var, replacement)),
        },
        Expr::IsAlnum(inner) => Expr::IsAlnum(Box::new(subst_expr(inner, var, replacement))),
        Expr::CollapseWhitespace(inner) => {
            Expr::CollapseWhitespace(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::SlicePrefix { s, n } => Expr::SlicePrefix {
            s: Box::new(subst_expr(s, var, replacement)),
            n: Box::new(subst_expr(n, var, replacement)),
        },
        Expr::SliceSuffix { s, n } => Expr::SliceSuffix {
            s: Box::new(subst_expr(s, var, replacement)),
            n: Box::new(subst_expr(n, var, replacement)),
        },
        Expr::SliceRange { s, lo, hi } => Expr::SliceRange {
            s: Box::new(subst_expr(s, var, replacement)),
            lo: Box::new(subst_expr(lo, var, replacement)),
            hi: Box::new(subst_expr(hi, var, replacement)),
        },
        Expr::JoinStr { sep, xs } => Expr::JoinStr {
            sep: Box::new(subst_expr(sep, var, replacement)),
            xs: Box::new(subst_expr(xs, var, replacement)),
        },
        Expr::StripCasefold(inner) => {
            Expr::StripCasefold(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::Casefold(inner) => Expr::Casefold(Box::new(subst_expr(inner, var, replacement))),
        Expr::Lower(inner) => Expr::Lower(Box::new(subst_expr(inner, var, replacement))),
        Expr::Upper(inner) => Expr::Upper(Box::new(subst_expr(inner, var, replacement))),
        Expr::PowInt { base, exp } => Expr::PowInt {
            base: Box::new(subst_expr(base, var, replacement)),
            exp: Box::new(subst_expr(exp, var, replacement)),
        },
        Expr::DatatypeUpdate { target, updates } => Expr::DatatypeUpdate {
            target: Box::new(subst_expr(target, var, replacement)),
            updates: updates
                .iter()
                .map(|(f, v)| (f.clone(), subst_expr(v, var, replacement)))
                .collect(),
        },
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            let map_arg = |a: &Option<TimeDeltaArg>| {
                a.as_ref().map(|t| TimeDeltaArg {
                    expr: Box::new(subst_expr(&t.expr, var, replacement)),
                    is_real: t.is_real,
                })
            };
            Expr::TimeDeltaCtor {
                weeks: map_arg(weeks),
                days: map_arg(days),
                hours: map_arg(hours),
                minutes: map_arg(minutes),
                seconds: map_arg(seconds),
                milliseconds: map_arg(milliseconds),
                microseconds: map_arg(microseconds),
            }
        }
        Expr::DateTimeTimestamp(inner) => {
            Expr::DateTimeTimestamp(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::TimeDeltaTotalSeconds(inner) => {
            Expr::TimeDeltaTotalSeconds(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::TimeDeltaDays(inner) => {
            Expr::TimeDeltaDays(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::Weekday(inner) => Expr::Weekday(Box::new(subst_expr(inner, var, replacement))),
        Expr::DateOf(inner) => Expr::DateOf(Box::new(subst_expr(inner, var, replacement))),
        Expr::FormatDateIso(inner) => {
            Expr::FormatDateIso(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::UuidHex(inner) => Expr::UuidHex(Box::new(subst_expr(inner, var, replacement))),
        Expr::UuidToString(inner) => {
            Expr::UuidToString(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::ParseUuid(inner) => Expr::ParseUuid(Box::new(subst_expr(inner, var, replacement))),
        Expr::Uuid5 { ns, name } => Expr::Uuid5 {
            ns: Box::new(subst_expr(ns, var, replacement)),
            name: Box::new(subst_expr(name, var, replacement)),
        },
        Expr::IntToString(inner) => {
            Expr::IntToString(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::RealToString(inner) => {
            Expr::RealToString(Box::new(subst_expr(inner, var, replacement)))
        }
        Expr::Len(inner) => Expr::Len(Box::new(subst_expr(inner, var, replacement))),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Expr::If {
            cond: Box::new(subst_expr(cond, var, replacement)),
            then_br: Box::new(subst_expr(then_br, var, replacement)),
            else_br: Box::new(subst_expr(else_br, var, replacement)),
        },
        Expr::Match { scrutinee, arms } => Expr::Match {
            scrutinee: Box::new(subst_expr(scrutinee, var, replacement)),
            arms: arms
                .iter()
                .map(|(p, b)| {
                    if matches!(p, MatchPattern::CtorBind(_, bound_v) if bound_v == var) {
                        (p.clone(), b.clone())
                    } else {
                        (p.clone(), subst_expr(b, var, replacement))
                    }
                })
                .collect(),
        },
        Expr::Let { var: v, val, body } => {
            let val = Box::new(subst_expr(val, var, replacement));
            let body = if v == var {
                body.clone()
            } else {
                Box::new(subst_expr(body, var, replacement))
            };
            Expr::Let {
                var: v.clone(),
                val,
                body,
            }
        }
        Expr::Assert {
            expr: text,
            body,
            loc,
        } => Expr::Assert {
            expr: text.clone(),
            body: Box::new(subst_expr(body, var, replacement)),
            loc: loc.clone(),
        },
    }
}

/// Replace `Expr::OptionValue(Expr::Var(v))` with `Expr::Var(v)` for narrowed capture variables,
/// and replace `Expr::This` with `Expr::Var(self_var)` if `self_var` is provided.
pub fn rewrite_captures(
    expr: &Expr,
    narrowed_vars: &HashSet<String>,
    self_var: Option<&str>,
) -> Expr {
    match expr {
        Expr::OptionValue(inner) => {
            if let Expr::Var(name) = inner.as_ref()
                && narrowed_vars.contains(name)
            {
                return Expr::Var(name.clone());
            }
            Expr::OptionValue(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::This => {
            if let Some(sv) = self_var {
                Expr::Var(sv.to_string())
            } else {
                Expr::This
            }
        }
        Expr::Var(_)
        | Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::EmptyMap { .. }
        | Expr::NoneLit
        | Expr::DateMax
        | Expr::UuidNamespace(_)
        | Expr::EnumLit { .. } => expr.clone(),
        Expr::Some(inner) => Expr::Some(Box::new(rewrite_captures(inner, narrowed_vars, self_var))),
        Expr::Ok(inner) => Expr::Ok(Box::new(rewrite_captures(inner, narrowed_vars, self_var))),
        Expr::Err(inner) => Expr::Err(Box::new(rewrite_captures(inner, narrowed_vars, self_var))),
        Expr::EnumValue { enum_name, expr } => Expr::EnumValue {
            enum_name: enum_name.clone(),
            expr: Box::new(rewrite_captures(expr, narrowed_vars, self_var)),
        },
        Expr::EnumParse { enum_name, expr } => Expr::EnumParse {
            enum_name: enum_name.clone(),
            expr: Box::new(rewrite_captures(expr, narrowed_vars, self_var)),
        },
        Expr::DataclassCtor {
            type_name,
            qualified,
            args,
        } => Expr::DataclassCtor {
            type_name: type_name.clone(),
            qualified: *qualified,
            args: args
                .iter()
                .map(|a| rewrite_captures(a, narrowed_vars, self_var))
                .collect(),
        },
        Expr::UnionWrap {
            union_name,
            ctor_name,
            qualified,
            args,
        } => Expr::UnionWrap {
            union_name: union_name.clone(),
            ctor_name: ctor_name.clone(),
            qualified: *qualified,
            args: args
                .iter()
                .map(|a| rewrite_captures(a, narrowed_vars, self_var))
                .collect(),
        },
        Expr::UnionVariantTest {
            target,
            union_name,
            ctor_name,
        } => Expr::UnionVariantTest {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            union_name: union_name.clone(),
            ctor_name: ctor_name.clone(),
        },
        Expr::UnionUnwrap {
            target,
            union_name,
            ctor_name,
            field_name,
            is_merged,
        } => Expr::UnionUnwrap {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            union_name: union_name.clone(),
            ctor_name: ctor_name.clone(),
            field_name: field_name.clone(),
            is_merged: *is_merged,
        },
        Expr::FieldAccess { target, field } => Expr::FieldAccess {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            field: field.clone(),
        },
        Expr::MethodCall {
            target,
            method,
            args,
        } => Expr::MethodCall {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            method: method.clone(),
            args: args
                .iter()
                .map(|a| rewrite_captures(a, narrowed_vars, self_var))
                .collect(),
        },
        Expr::TupleLit(elts) => Expr::TupleLit(
            elts.iter()
                .map(|e| rewrite_captures(e, narrowed_vars, self_var))
                .collect(),
        ),
        Expr::TupleIndex { target, index } => Expr::TupleIndex {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            index: *index,
        },
        Expr::Index { target, index } => Expr::Index {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            index: Box::new(rewrite_captures(index, narrowed_vars, self_var)),
        },
        Expr::Slice { target, start, end } => Expr::Slice {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            start: start
                .as_ref()
                .map(|e| Box::new(rewrite_captures(e, narrowed_vars, self_var))),
            end: end
                .as_ref()
                .map(|e| Box::new(rewrite_captures(e, narrowed_vars, self_var))),
        },
        Expr::OptionIsNone(inner) => {
            Expr::OptionIsNone(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::OptionIsSome(inner) => {
            Expr::OptionIsSome(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::OptionOrElse {
            opt,
            fallback,
            empty_str_is_falsy,
        } => Expr::OptionOrElse {
            opt: Box::new(rewrite_captures(opt, narrowed_vars, self_var)),
            fallback: Box::new(rewrite_captures(fallback, narrowed_vars, self_var)),
            empty_str_is_falsy: *empty_str_is_falsy,
        },
        Expr::StrOrNone(inner) => {
            Expr::StrOrNone(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::IsEmptyOrNone(inner) => {
            Expr::IsEmptyOrNone(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::PyTruthy(inner) => {
            Expr::PyTruthy(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::UnaryOp { op, expr } => Expr::UnaryOp {
            op: *op,
            expr: Box::new(rewrite_captures(expr, narrowed_vars, self_var)),
        },
        Expr::BinOp { op, left, right } => Expr::BinOp {
            op: *op,
            left: Box::new(rewrite_captures(left, narrowed_vars, self_var)),
            right: Box::new(rewrite_captures(right, narrowed_vars, self_var)),
        },
        Expr::IntToReal(inner) => {
            Expr::IntToReal(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::FloorDiv { left, right } => Expr::FloorDiv {
            left: Box::new(rewrite_captures(left, narrowed_vars, self_var)),
            right: Box::new(rewrite_captures(right, narrowed_vars, self_var)),
        },
        Expr::IntFromReal(inner) => {
            Expr::IntFromReal(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::MathCeil(inner) => {
            Expr::MathCeil(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::MinInt(a, b) => Expr::MinInt(
            Box::new(rewrite_captures(a, narrowed_vars, self_var)),
            Box::new(rewrite_captures(b, narrowed_vars, self_var)),
        ),
        Expr::StrLt(a, b) => Expr::StrLt(
            Box::new(rewrite_captures(a, narrowed_vars, self_var)),
            Box::new(rewrite_captures(b, narrowed_vars, self_var)),
        ),
        Expr::UuidLt(a, b) => Expr::UuidLt(
            Box::new(rewrite_captures(a, narrowed_vars, self_var)),
            Box::new(rewrite_captures(b, narrowed_vars, self_var)),
        ),
        Expr::MaxInt(a, b) => Expr::MaxInt(
            Box::new(rewrite_captures(a, narrowed_vars, self_var)),
            Box::new(rewrite_captures(b, narrowed_vars, self_var)),
        ),
        Expr::MinReal(a, b) => Expr::MinReal(
            Box::new(rewrite_captures(a, narrowed_vars, self_var)),
            Box::new(rewrite_captures(b, narrowed_vars, self_var)),
        ),
        Expr::MaxReal(a, b) => Expr::MaxReal(
            Box::new(rewrite_captures(a, narrowed_vars, self_var)),
            Box::new(rewrite_captures(b, narrowed_vars, self_var)),
        ),
        Expr::SetLit(elts) => Expr::SetLit(
            elts.iter()
                .map(|e| rewrite_captures(e, narrowed_vars, self_var))
                .collect(),
        ),
        Expr::SeqLit(elts) => Expr::SeqLit(
            elts.iter()
                .map(|e| rewrite_captures(e, narrowed_vars, self_var))
                .collect(),
        ),
        Expr::MapLit(pairs) => Expr::MapLit(
            pairs
                .iter()
                .map(|(k, v)| {
                    (
                        rewrite_captures(k, narrowed_vars, self_var),
                        rewrite_captures(v, narrowed_vars, self_var),
                    )
                })
                .collect(),
        ),
        Expr::MapGet { map, key } => Expr::MapGet {
            map: Box::new(rewrite_captures(map, narrowed_vars, self_var)),
            key: Box::new(rewrite_captures(key, narrowed_vars, self_var)),
        },
        Expr::MapUpdate { map, key, val } => Expr::MapUpdate {
            map: Box::new(rewrite_captures(map, narrowed_vars, self_var)),
            key: Box::new(rewrite_captures(key, narrowed_vars, self_var)),
            val: Box::new(rewrite_captures(val, narrowed_vars, self_var)),
        },
        Expr::SeqUpdate { seq, index, val } => Expr::SeqUpdate {
            seq: Box::new(rewrite_captures(seq, narrowed_vars, self_var)),
            index: Box::new(rewrite_captures(index, narrowed_vars, self_var)),
            val: Box::new(rewrite_captures(val, narrowed_vars, self_var)),
        },
        Expr::MapKeys(inner) => {
            Expr::MapKeys(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::MapComp {
            var,
            map,
            cond,
            val,
        } => Expr::MapComp {
            var: var.clone(),
            map: Box::new(rewrite_captures(map, narrowed_vars, self_var)),
            cond: cond
                .as_ref()
                .map(|c| Box::new(rewrite_captures(c, narrowed_vars, self_var))),
            val: Box::new(rewrite_captures(val, narrowed_vars, self_var)),
        },
        Expr::SetComp {
            var,
            iter,
            cond,
            elt,
        } => Expr::SetComp {
            var: var.clone(),
            iter: Box::new(rewrite_captures(iter, narrowed_vars, self_var)),
            cond: cond
                .as_ref()
                .map(|c| Box::new(rewrite_captures(c, narrowed_vars, self_var))),
            elt: Box::new(rewrite_captures(elt, narrowed_vars, self_var)),
        },
        Expr::SeqMap { idx_var, len, body } => Expr::SeqMap {
            idx_var: idx_var.clone(),
            len: Box::new(rewrite_captures(len, narrowed_vars, self_var)),
            body: Box::new(rewrite_captures(body, narrowed_vars, self_var)),
        },
        Expr::Exists {
            var,
            iter,
            is_seq,
            body,
        } => Expr::Exists {
            var: var.clone(),
            iter: Box::new(rewrite_captures(iter, narrowed_vars, self_var)),
            is_seq: *is_seq,
            body: Box::new(rewrite_captures(body, narrowed_vars, self_var)),
        },
        Expr::Forall {
            var,
            iter,
            is_seq,
            body,
        } => Expr::Forall {
            var: var.clone(),
            iter: Box::new(rewrite_captures(iter, narrowed_vars, self_var)),
            is_seq: *is_seq,
            body: Box::new(rewrite_captures(body, narrowed_vars, self_var)),
        },
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| rewrite_captures(a, narrowed_vars, self_var))
                .collect(),
        },
        Expr::StartsWith { s, prefix } => Expr::StartsWith {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            prefix: Box::new(rewrite_captures(prefix, narrowed_vars, self_var)),
        },
        Expr::EndsWith { s, suffix } => Expr::EndsWith {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            suffix: Box::new(rewrite_captures(suffix, narrowed_vars, self_var)),
        },
        Expr::ContainsStr { s, sub } => Expr::ContainsStr {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            sub: Box::new(rewrite_captures(sub, narrowed_vars, self_var)),
        },
        Expr::ReplaceStr { s, old, new_s } => Expr::ReplaceStr {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            old: Box::new(rewrite_captures(old, narrowed_vars, self_var)),
            new_s: Box::new(rewrite_captures(new_s, narrowed_vars, self_var)),
        },
        Expr::MapKeysSeq(inner) => {
            Expr::MapKeysSeq(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::SetToSeq(inner) => {
            Expr::SetToSeq(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::SeqToSet(inner) => {
            Expr::SeqToSet(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::SeqReversed(inner) => {
            Expr::SeqReversed(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::DedupeSeq(inner) => {
            Expr::DedupeSeq(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::TimeCtor {
            hour,
            minute,
            second,
            microsecond,
        } => Expr::TimeCtor {
            hour: hour
                .as_ref()
                .map(|e| Box::new(rewrite_captures(e, narrowed_vars, self_var))),
            minute: minute
                .as_ref()
                .map(|e| Box::new(rewrite_captures(e, narrowed_vars, self_var))),
            second: second
                .as_ref()
                .map(|e| Box::new(rewrite_captures(e, narrowed_vars, self_var))),
            microsecond: microsecond
                .as_ref()
                .map(|e| Box::new(rewrite_captures(e, narrowed_vars, self_var))),
        },
        Expr::DateTimeCombine { date, time } => Expr::DateTimeCombine {
            date: Box::new(rewrite_captures(date, narrowed_vars, self_var)),
            time: Box::new(rewrite_captures(time, narrowed_vars, self_var)),
        },
        Expr::Strip(inner) => {
            Expr::Strip(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::Rstrip { s, chars } => Expr::Rstrip {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            chars: Box::new(rewrite_captures(chars, narrowed_vars, self_var)),
        },
        Expr::Lstrip { s, chars } => Expr::Lstrip {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            chars: Box::new(rewrite_captures(chars, narrowed_vars, self_var)),
        },
        Expr::SplitFirst { s, sep } => Expr::SplitFirst {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            sep: Box::new(rewrite_captures(sep, narrowed_vars, self_var)),
        },
        Expr::RsplitFirst { s, sep } => Expr::RsplitFirst {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            sep: Box::new(rewrite_captures(sep, narrowed_vars, self_var)),
        },
        Expr::Rpartition { s, sep } => Expr::Rpartition {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            sep: Box::new(rewrite_captures(sep, narrowed_vars, self_var)),
        },
        Expr::IsAlnum(inner) => {
            Expr::IsAlnum(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::CollapseWhitespace(inner) => {
            Expr::CollapseWhitespace(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::SlicePrefix { s, n } => Expr::SlicePrefix {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            n: Box::new(rewrite_captures(n, narrowed_vars, self_var)),
        },
        Expr::SliceSuffix { s, n } => Expr::SliceSuffix {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            n: Box::new(rewrite_captures(n, narrowed_vars, self_var)),
        },
        Expr::SliceRange { s, lo, hi } => Expr::SliceRange {
            s: Box::new(rewrite_captures(s, narrowed_vars, self_var)),
            lo: Box::new(rewrite_captures(lo, narrowed_vars, self_var)),
            hi: Box::new(rewrite_captures(hi, narrowed_vars, self_var)),
        },
        Expr::JoinStr { sep, xs } => Expr::JoinStr {
            sep: Box::new(rewrite_captures(sep, narrowed_vars, self_var)),
            xs: Box::new(rewrite_captures(xs, narrowed_vars, self_var)),
        },
        Expr::StripCasefold(inner) => {
            Expr::StripCasefold(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::Casefold(inner) => {
            Expr::Casefold(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::Lower(inner) => {
            Expr::Lower(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::Upper(inner) => {
            Expr::Upper(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::PowInt { base, exp } => Expr::PowInt {
            base: Box::new(rewrite_captures(base, narrowed_vars, self_var)),
            exp: Box::new(rewrite_captures(exp, narrowed_vars, self_var)),
        },
        Expr::DatatypeUpdate { target, updates } => Expr::DatatypeUpdate {
            target: Box::new(rewrite_captures(target, narrowed_vars, self_var)),
            updates: updates
                .iter()
                .map(|(f, v)| (f.clone(), rewrite_captures(v, narrowed_vars, self_var)))
                .collect(),
        },
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            let map_arg = |a: &Option<TimeDeltaArg>| {
                a.as_ref().map(|t| TimeDeltaArg {
                    expr: Box::new(rewrite_captures(&t.expr, narrowed_vars, self_var)),
                    is_real: t.is_real,
                })
            };
            Expr::TimeDeltaCtor {
                weeks: map_arg(weeks),
                days: map_arg(days),
                hours: map_arg(hours),
                minutes: map_arg(minutes),
                seconds: map_arg(seconds),
                milliseconds: map_arg(milliseconds),
                microseconds: map_arg(microseconds),
            }
        }
        Expr::DateTimeTimestamp(inner) => {
            Expr::DateTimeTimestamp(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::TimeDeltaTotalSeconds(inner) => {
            Expr::TimeDeltaTotalSeconds(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::TimeDeltaDays(inner) => {
            Expr::TimeDeltaDays(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::Weekday(inner) => {
            Expr::Weekday(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::DateOf(inner) => {
            Expr::DateOf(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::FormatDateIso(inner) => {
            Expr::FormatDateIso(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::UuidHex(inner) => {
            Expr::UuidHex(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::UuidToString(inner) => {
            Expr::UuidToString(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::ParseUuid(inner) => {
            Expr::ParseUuid(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::Uuid5 { ns, name } => Expr::Uuid5 {
            ns: Box::new(rewrite_captures(ns, narrowed_vars, self_var)),
            name: Box::new(rewrite_captures(name, narrowed_vars, self_var)),
        },
        Expr::IntToString(inner) => {
            Expr::IntToString(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::RealToString(inner) => {
            Expr::RealToString(Box::new(rewrite_captures(inner, narrowed_vars, self_var)))
        }
        Expr::Len(inner) => Expr::Len(Box::new(rewrite_captures(inner, narrowed_vars, self_var))),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Expr::If {
            cond: Box::new(rewrite_captures(cond, narrowed_vars, self_var)),
            then_br: Box::new(rewrite_captures(then_br, narrowed_vars, self_var)),
            else_br: Box::new(rewrite_captures(else_br, narrowed_vars, self_var)),
        },
        Expr::Match { scrutinee, arms } => Expr::Match {
            scrutinee: Box::new(rewrite_captures(scrutinee, narrowed_vars, self_var)),
            arms: arms
                .iter()
                .map(|(p, b)| (p.clone(), rewrite_captures(b, narrowed_vars, self_var)))
                .collect(),
        },
        Expr::Let { var, val, body } => Expr::Let {
            var: var.clone(),
            val: Box::new(rewrite_captures(val, narrowed_vars, self_var)),
            body: Box::new(rewrite_captures(body, narrowed_vars, self_var)),
        },
        Expr::Assert {
            expr: text,
            body,
            loc,
        } => Expr::Assert {
            expr: text.clone(),
            body: Box::new(rewrite_captures(body, narrowed_vars, self_var)),
            loc: loc.clone(),
        },
    }
}

/// Collect free `Expr::Var` names (in deterministic first-seen order) and whether `Expr::This` is used.
pub fn collect_free_vars(
    expr: &Expr,
    bound: &HashSet<String>,
    out_vars: &mut Vec<String>,
    uses_this: &mut bool,
) {
    match expr {
        Expr::Var(name) => {
            if !bound.contains(name) && !out_vars.contains(name) {
                out_vars.push(name.clone());
            }
        }
        Expr::This => {
            *uses_this = true;
        }
        Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::EmptyMap { .. }
        | Expr::NoneLit
        | Expr::DateMax
        | Expr::UuidNamespace(_)
        | Expr::EnumLit { .. } => {}
        Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner)
        | Expr::EnumValue { expr: inner, .. }
        | Expr::EnumParse { expr: inner, .. }
        | Expr::UnionVariantTest { target: inner, .. }
        | Expr::UnionUnwrap { target: inner, .. }
        | Expr::FieldAccess { target: inner, .. }
        | Expr::TupleIndex { target: inner, .. }
        | Expr::OptionIsNone(inner)
        | Expr::OptionIsSome(inner)
        | Expr::OptionValue(inner)
        | Expr::StrOrNone(inner)
        | Expr::IsEmptyOrNone(inner)
        | Expr::PyTruthy(inner)
        | Expr::UnaryOp { expr: inner, .. }
        | Expr::IntToReal(inner)
        | Expr::IntFromReal(inner)
        | Expr::MathCeil(inner)
        | Expr::StripCasefold(inner)
        | Expr::Casefold(inner)
        | Expr::Lower(inner)
        | Expr::Upper(inner)
        | Expr::DateTimeTimestamp(inner)
        | Expr::TimeDeltaTotalSeconds(inner)
        | Expr::TimeDeltaDays(inner)
        | Expr::Strip(inner)
        | Expr::CollapseWhitespace(inner)
        | Expr::Weekday(inner)
        | Expr::DateOf(inner)
        | Expr::FormatDateIso(inner)
        | Expr::UuidHex(inner)
        | Expr::UuidToString(inner)
        | Expr::ParseUuid(inner)
        | Expr::IsAlnum(inner)
        | Expr::IntToString(inner)
        | Expr::RealToString(inner)
        | Expr::MapKeys(inner)
        | Expr::MapKeysSeq(inner)
        | Expr::SetToSeq(inner)
        | Expr::SeqToSet(inner)
        | Expr::SeqReversed(inner)
        | Expr::DedupeSeq(inner)
        | Expr::Len(inner) => collect_free_vars(inner, bound, out_vars, uses_this),
        Expr::OptionOrElse { opt, fallback, .. } => {
            collect_free_vars(opt, bound, out_vars, uses_this);
            collect_free_vars(fallback, bound, out_vars, uses_this);
        }
        Expr::BinOp { left, right, .. }
        | Expr::FloorDiv { left, right }
        | Expr::PowInt {
            base: left,
            exp: right,
        }
        | Expr::MinInt(left, right)
        | Expr::StrLt(left, right)
        | Expr::UuidLt(left, right)
        | Expr::MaxInt(left, right)
        | Expr::MinReal(left, right)
        | Expr::MaxReal(left, right)
        | Expr::StartsWith {
            s: left,
            prefix: right,
        }
        | Expr::EndsWith {
            s: left,
            suffix: right,
        }
        | Expr::ContainsStr {
            s: left,
            sub: right,
        }
        | Expr::Rstrip {
            s: left,
            chars: right,
        }
        | Expr::Lstrip {
            s: left,
            chars: right,
        }
        | Expr::SplitFirst {
            s: left,
            sep: right,
        }
        | Expr::RsplitFirst {
            s: left,
            sep: right,
        }
        | Expr::Rpartition {
            s: left,
            sep: right,
        }
        | Expr::Uuid5 {
            ns: left,
            name: right,
        }
        | Expr::DateTimeCombine {
            date: left,
            time: right,
        }
        | Expr::SlicePrefix { s: left, n: right }
        | Expr::SliceSuffix { s: left, n: right }
        | Expr::JoinStr {
            sep: left,
            xs: right,
        }
        | Expr::MapGet {
            map: left,
            key: right,
        }
        | Expr::Index {
            target: left,
            index: right,
        } => {
            collect_free_vars(left, bound, out_vars, uses_this);
            collect_free_vars(right, bound, out_vars, uses_this);
        }
        Expr::ReplaceStr { s, old, new_s } => {
            collect_free_vars(s, bound, out_vars, uses_this);
            collect_free_vars(old, bound, out_vars, uses_this);
            collect_free_vars(new_s, bound, out_vars, uses_this);
        }
        Expr::SliceRange { s, lo, hi } => {
            collect_free_vars(s, bound, out_vars, uses_this);
            collect_free_vars(lo, bound, out_vars, uses_this);
            collect_free_vars(hi, bound, out_vars, uses_this);
        }
        Expr::TimeCtor {
            hour,
            minute,
            second,
            microsecond,
        } => {
            for a in [hour, minute, second, microsecond].into_iter().flatten() {
                collect_free_vars(a, bound, out_vars, uses_this);
            }
        }
        Expr::MapUpdate { map, key, val } => {
            collect_free_vars(map, bound, out_vars, uses_this);
            collect_free_vars(key, bound, out_vars, uses_this);
            collect_free_vars(val, bound, out_vars, uses_this);
        }
        Expr::SeqUpdate { seq, index, val } => {
            collect_free_vars(seq, bound, out_vars, uses_this);
            collect_free_vars(index, bound, out_vars, uses_this);
            collect_free_vars(val, bound, out_vars, uses_this);
        }
        Expr::DatatypeUpdate { target, updates } => {
            collect_free_vars(target, bound, out_vars, uses_this);
            for (_, v) in updates {
                collect_free_vars(v, bound, out_vars, uses_this);
            }
        }
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            for arg in [
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            ]
            .into_iter()
            .flatten()
            {
                collect_free_vars(&arg.expr, bound, out_vars, uses_this);
            }
        }
        Expr::MapLit(pairs) => {
            for (k, v) in pairs {
                collect_free_vars(k, bound, out_vars, uses_this);
                collect_free_vars(v, bound, out_vars, uses_this);
            }
        }
        Expr::MapComp {
            var,
            map,
            cond,
            val,
        } => {
            collect_free_vars(map, bound, out_vars, uses_this);
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            if let Some(c) = cond {
                collect_free_vars(c, &inner_bound, out_vars, uses_this);
            }
            collect_free_vars(val, &inner_bound, out_vars, uses_this);
        }
        Expr::Slice { target, start, end } => {
            collect_free_vars(target, bound, out_vars, uses_this);
            if let Some(s) = start {
                collect_free_vars(s, bound, out_vars, uses_this);
            }
            if let Some(e) = end {
                collect_free_vars(e, bound, out_vars, uses_this);
            }
        }
        Expr::MethodCall { target, args, .. } => {
            collect_free_vars(target, bound, out_vars, uses_this);
            for a in args {
                collect_free_vars(a, bound, out_vars, uses_this);
            }
        }
        Expr::SetLit(elts)
        | Expr::SeqLit(elts)
        | Expr::TupleLit(elts)
        | Expr::Call { args: elts, .. }
        | Expr::DataclassCtor { args: elts, .. }
        | Expr::UnionWrap { args: elts, .. } => {
            for e in elts {
                collect_free_vars(e, bound, out_vars, uses_this);
            }
        }
        Expr::SetComp {
            var,
            iter,
            cond,
            elt,
        } => {
            collect_free_vars(iter, bound, out_vars, uses_this);
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            if let Some(c) = cond {
                collect_free_vars(c, &inner_bound, out_vars, uses_this);
            }
            collect_free_vars(elt, &inner_bound, out_vars, uses_this);
        }
        Expr::SeqMap { idx_var, len, body } => {
            collect_free_vars(len, bound, out_vars, uses_this);
            let mut inner_bound = bound.clone();
            inner_bound.insert(idx_var.clone());
            collect_free_vars(body, &inner_bound, out_vars, uses_this);
        }
        Expr::Exists {
            var, iter, body, ..
        }
        | Expr::Forall {
            var, iter, body, ..
        } => {
            collect_free_vars(iter, bound, out_vars, uses_this);
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            collect_free_vars(body, &inner_bound, out_vars, uses_this);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_free_vars(cond, bound, out_vars, uses_this);
            collect_free_vars(then_br, bound, out_vars, uses_this);
            collect_free_vars(else_br, bound, out_vars, uses_this);
        }
        Expr::Match { scrutinee, arms } => {
            collect_free_vars(scrutinee, bound, out_vars, uses_this);
            for (pat, body) in arms {
                if let MatchPattern::CtorBind(_, v) = pat {
                    let mut inner_bound = bound.clone();
                    inner_bound.insert(v.clone());
                    collect_free_vars(body, &inner_bound, out_vars, uses_this);
                } else {
                    collect_free_vars(body, bound, out_vars, uses_this);
                }
            }
        }
        Expr::Let { var, val, body } => {
            collect_free_vars(val, bound, out_vars, uses_this);
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            collect_free_vars(body, &inner_bound, out_vars, uses_this);
        }
        Expr::Assert { body, .. } => {
            collect_free_vars(body, bound, out_vars, uses_this);
        }
    }
}

/// Rewrite union constructors, `UnionUnwrap`s, and constructor qualification in a `FunctionDecl`.
pub fn rewrite_union_fn(
    f: &mut FunctionDecl,
    merged_variants: &HashSet<(String, String)>,
    ambiguous: &HashSet<String>,
    type_names: &HashSet<String>,
) {
    for p in &mut f.params {
        if let Some(def) = &mut p.default {
            rewrite_union_expr(def, merged_variants, ambiguous, type_names);
        }
    }
    if let Some(body) = &mut f.body {
        match body {
            FnBody::Expr(e) => rewrite_union_expr(e, merged_variants, ambiguous, type_names),
            FnBody::Stmts(stmts) => {
                rewrite_union_stmts(stmts, merged_variants, ambiguous, type_names)
            }
        }
    }
}

pub fn rewrite_union_stmts(
    stmts: &mut [Stmt],
    merged_variants: &HashSet<(String, String)>,
    ambiguous: &HashSet<String>,
    type_names: &HashSet<String>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::VarDecl { val, .. }
            | Stmt::TupleUnpackDecl { val, .. }
            | Stmt::Assign { val, .. } => {
                rewrite_union_expr(val, merged_variants, ambiguous, type_names);
            }
            Stmt::MethodCallAssign { receiver, args, .. }
            | Stmt::MethodCallUnpack { receiver, args, .. }
            | Stmt::ReturnMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver {
                    rewrite_union_expr(r, merged_variants, ambiguous, type_names);
                }
                for a in args {
                    rewrite_union_expr(a, merged_variants, ambiguous, type_names);
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                rewrite_union_expr(cond, merged_variants, ambiguous, type_names);
                rewrite_union_stmts(then_body, merged_variants, ambiguous, type_names);
                rewrite_union_stmts(else_body, merged_variants, ambiguous, type_names);
            }
            Stmt::Match { scrutinee, arms } => {
                rewrite_union_expr(scrutinee, merged_variants, ambiguous, type_names);
                for (_, body) in arms {
                    rewrite_union_stmts(body, merged_variants, ambiguous, type_names);
                }
            }
            Stmt::While { cond, body, .. } => {
                rewrite_union_expr(cond, merged_variants, ambiguous, type_names);
                rewrite_union_stmts(body, merged_variants, ambiguous, type_names);
            }
            Stmt::Return(e) => {
                rewrite_union_expr(e, merged_variants, ambiguous, type_names);
            }
            Stmt::Located(_, inner) => {
                rewrite_union_stmts(
                    std::slice::from_mut(inner.as_mut()),
                    merged_variants,
                    ambiguous,
                    type_names,
                );
            }
            Stmt::VarDeclUninit { .. } | Stmt::Assert(_) | Stmt::Break => {}
        }
    }
}

pub(super) fn object_or_union_field(union_name: &str, ctor_name: &str) -> String {
    match ctor_name.strip_prefix("PyRecord'") {
        Some(name) if union_name == "PyObject" => format!("py_record'{name}"),
        _ => crate::verify::ir::to_snake_case_ident(ctor_name),
    }
}

pub fn rewrite_union_expr(
    expr: &mut Expr,
    merged_variants: &HashSet<(String, String)>,
    ambiguous: &HashSet<String>,
    type_names: &HashSet<String>,
) {
    match expr {
        Expr::UnionWrap {
            union_name,
            ctor_name,
            qualified,
            args,
        } => {
            for a in args.iter_mut() {
                rewrite_union_expr(a, merged_variants, ambiguous, type_names);
            }
            if merged_variants.contains(&(union_name.clone(), ctor_name.clone())) {
                // Merged variants already have the union representation. Only a
                // literal constructor contributes field arguments. A local, projection,
                // or checked constructor already denotes the whole variant.
                if let [value] = args.as_mut_slice() {
                    if let Expr::DataclassCtor {
                        type_name,
                        args: inner_args,
                        ..
                    } = value
                        && type_name == ctor_name
                    {
                        *args = std::mem::take(inner_args);
                    } else {
                        *expr = args.remove(0);
                        return;
                    }
                }
                *qualified = ambiguous.contains(ctor_name) || type_names.contains(ctor_name);
            } else {
                *qualified = true;
            }
        }
        Expr::UnionUnwrap {
            target,
            union_name,
            ctor_name,
            field_name,
            is_merged,
        } => {
            rewrite_union_expr(target, merged_variants, ambiguous, type_names);
            if merged_variants.contains(&(union_name.clone(), ctor_name.clone())) {
                *is_merged = true;
            } else {
                *is_merged = false;
                if field_name.is_empty() {
                    *field_name = object_or_union_field(union_name, ctor_name);
                }
            }
        }
        Expr::DataclassCtor {
            type_name,
            qualified,
            args,
        } => {
            for a in args.iter_mut() {
                rewrite_union_expr(a, merged_variants, ambiguous, type_names);
            }
            *qualified = ambiguous.contains(type_name);
        }
        Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner)
        | Expr::EnumValue { expr: inner, .. }
        | Expr::EnumParse { expr: inner, .. }
        | Expr::UnionVariantTest { target: inner, .. }
        | Expr::FieldAccess { target: inner, .. }
        | Expr::TupleIndex { target: inner, .. }
        | Expr::OptionIsNone(inner)
        | Expr::OptionIsSome(inner)
        | Expr::OptionValue(inner)
        | Expr::StrOrNone(inner)
        | Expr::IsEmptyOrNone(inner)
        | Expr::PyTruthy(inner)
        | Expr::UnaryOp { expr: inner, .. }
        | Expr::IntToReal(inner)
        | Expr::IntFromReal(inner)
        | Expr::MathCeil(inner)
        | Expr::StripCasefold(inner)
        | Expr::Casefold(inner)
        | Expr::Lower(inner)
        | Expr::Upper(inner)
        | Expr::DateTimeTimestamp(inner)
        | Expr::TimeDeltaTotalSeconds(inner)
        | Expr::TimeDeltaDays(inner)
        | Expr::Strip(inner)
        | Expr::CollapseWhitespace(inner)
        | Expr::Weekday(inner)
        | Expr::DateOf(inner)
        | Expr::FormatDateIso(inner)
        | Expr::UuidHex(inner)
        | Expr::UuidToString(inner)
        | Expr::ParseUuid(inner)
        | Expr::IsAlnum(inner)
        | Expr::IntToString(inner)
        | Expr::RealToString(inner)
        | Expr::MapKeys(inner)
        | Expr::MapKeysSeq(inner)
        | Expr::SetToSeq(inner)
        | Expr::SeqToSet(inner)
        | Expr::SeqReversed(inner)
        | Expr::DedupeSeq(inner)
        | Expr::Len(inner) => rewrite_union_expr(inner, merged_variants, ambiguous, type_names),
        Expr::OptionOrElse { opt, fallback, .. } => {
            rewrite_union_expr(opt, merged_variants, ambiguous, type_names);
            rewrite_union_expr(fallback, merged_variants, ambiguous, type_names);
        }
        Expr::BinOp { left, right, .. }
        | Expr::FloorDiv { left, right }
        | Expr::PowInt {
            base: left,
            exp: right,
        }
        | Expr::MinInt(left, right)
        | Expr::StrLt(left, right)
        | Expr::UuidLt(left, right)
        | Expr::MaxInt(left, right)
        | Expr::MinReal(left, right)
        | Expr::MaxReal(left, right)
        | Expr::StartsWith {
            s: left,
            prefix: right,
        }
        | Expr::EndsWith {
            s: left,
            suffix: right,
        }
        | Expr::ContainsStr {
            s: left,
            sub: right,
        }
        | Expr::Rstrip {
            s: left,
            chars: right,
        }
        | Expr::Lstrip {
            s: left,
            chars: right,
        }
        | Expr::SplitFirst {
            s: left,
            sep: right,
        }
        | Expr::RsplitFirst {
            s: left,
            sep: right,
        }
        | Expr::Rpartition {
            s: left,
            sep: right,
        }
        | Expr::Uuid5 {
            ns: left,
            name: right,
        }
        | Expr::DateTimeCombine {
            date: left,
            time: right,
        }
        | Expr::SlicePrefix { s: left, n: right }
        | Expr::SliceSuffix { s: left, n: right }
        | Expr::JoinStr {
            sep: left,
            xs: right,
        }
        | Expr::MapGet {
            map: left,
            key: right,
        }
        | Expr::Index {
            target: left,
            index: right,
        } => {
            rewrite_union_expr(left, merged_variants, ambiguous, type_names);
            rewrite_union_expr(right, merged_variants, ambiguous, type_names);
        }
        Expr::ReplaceStr { s, old, new_s } => {
            rewrite_union_expr(s, merged_variants, ambiguous, type_names);
            rewrite_union_expr(old, merged_variants, ambiguous, type_names);
            rewrite_union_expr(new_s, merged_variants, ambiguous, type_names);
        }
        Expr::SliceRange { s, lo, hi } => {
            rewrite_union_expr(s, merged_variants, ambiguous, type_names);
            rewrite_union_expr(lo, merged_variants, ambiguous, type_names);
            rewrite_union_expr(hi, merged_variants, ambiguous, type_names);
        }
        Expr::TimeCtor {
            hour,
            minute,
            second,
            microsecond,
        } => {
            for a in [hour, minute, second, microsecond].into_iter().flatten() {
                rewrite_union_expr(a, merged_variants, ambiguous, type_names);
            }
        }
        Expr::MapUpdate { map, key, val } => {
            rewrite_union_expr(map, merged_variants, ambiguous, type_names);
            rewrite_union_expr(key, merged_variants, ambiguous, type_names);
            rewrite_union_expr(val, merged_variants, ambiguous, type_names);
        }
        Expr::SeqUpdate { seq, index, val } => {
            rewrite_union_expr(seq, merged_variants, ambiguous, type_names);
            rewrite_union_expr(index, merged_variants, ambiguous, type_names);
            rewrite_union_expr(val, merged_variants, ambiguous, type_names);
        }
        Expr::DatatypeUpdate { target, updates } => {
            rewrite_union_expr(target, merged_variants, ambiguous, type_names);
            for (_, v) in updates.iter_mut() {
                rewrite_union_expr(v, merged_variants, ambiguous, type_names);
            }
        }
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            for arg in [
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            ]
            .into_iter()
            .flatten()
            {
                rewrite_union_expr(&mut arg.expr, merged_variants, ambiguous, type_names);
            }
        }
        Expr::MapLit(pairs) => {
            for (k, v) in pairs {
                rewrite_union_expr(k, merged_variants, ambiguous, type_names);
                rewrite_union_expr(v, merged_variants, ambiguous, type_names);
            }
        }
        Expr::MapComp { map, cond, val, .. } => {
            rewrite_union_expr(map, merged_variants, ambiguous, type_names);
            if let Some(c) = cond {
                rewrite_union_expr(c, merged_variants, ambiguous, type_names);
            }
            rewrite_union_expr(val, merged_variants, ambiguous, type_names);
        }
        Expr::Slice { target, start, end } => {
            rewrite_union_expr(target, merged_variants, ambiguous, type_names);
            if let Some(s) = start {
                rewrite_union_expr(s, merged_variants, ambiguous, type_names);
            }
            if let Some(e) = end {
                rewrite_union_expr(e, merged_variants, ambiguous, type_names);
            }
        }
        Expr::MethodCall { target, args, .. } => {
            rewrite_union_expr(target, merged_variants, ambiguous, type_names);
            for a in args {
                rewrite_union_expr(a, merged_variants, ambiguous, type_names);
            }
        }
        Expr::SetLit(elts)
        | Expr::SeqLit(elts)
        | Expr::TupleLit(elts)
        | Expr::Call { args: elts, .. } => {
            for e in elts {
                rewrite_union_expr(e, merged_variants, ambiguous, type_names);
            }
        }
        Expr::SetComp {
            iter, cond, elt, ..
        } => {
            rewrite_union_expr(iter, merged_variants, ambiguous, type_names);
            if let Some(c) = cond {
                rewrite_union_expr(c, merged_variants, ambiguous, type_names);
            }
            rewrite_union_expr(elt, merged_variants, ambiguous, type_names);
        }
        Expr::SeqMap { len, body, .. } => {
            rewrite_union_expr(len, merged_variants, ambiguous, type_names);
            rewrite_union_expr(body, merged_variants, ambiguous, type_names);
        }
        Expr::Exists { iter, body, .. } | Expr::Forall { iter, body, .. } => {
            rewrite_union_expr(iter, merged_variants, ambiguous, type_names);
            rewrite_union_expr(body, merged_variants, ambiguous, type_names);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            rewrite_union_expr(cond, merged_variants, ambiguous, type_names);
            rewrite_union_expr(then_br, merged_variants, ambiguous, type_names);
            rewrite_union_expr(else_br, merged_variants, ambiguous, type_names);
        }
        Expr::Match { scrutinee, arms } => {
            rewrite_union_expr(scrutinee, merged_variants, ambiguous, type_names);
            for (_, body) in arms {
                rewrite_union_expr(body, merged_variants, ambiguous, type_names);
            }
        }
        Expr::Let { val, body, .. } => {
            rewrite_union_expr(val, merged_variants, ambiguous, type_names);
            rewrite_union_expr(body, merged_variants, ambiguous, type_names);
        }
        Expr::Assert { body, .. } => {
            rewrite_union_expr(body, merged_variants, ambiguous, type_names);
        }
        Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::EmptyMap { .. }
        | Expr::NoneLit
        | Expr::DateMax
        | Expr::UuidNamespace(_)
        | Expr::Var(_)
        | Expr::This
        | Expr::EnumLit { .. } => {}
    }
}

pub fn scan_fn_prelude(f: &FunctionDecl, p: &mut PreludeNeeds) {
    for param in &f.params {
        p.record_type(&param.ty);
        if let Some(def) = &param.default {
            scan_expr_prelude(def, p);
        }
    }
    p.record_type(&f.ret_ty);
    for s in f
        .requires
        .iter()
        .chain(f.ensures.iter())
        .chain(f.decreases.iter())
    {
        scan_spec_text_prelude(s, p);
    }
    if let Some(body) = &f.body {
        match body {
            FnBody::Expr(e) => scan_expr_prelude(e, p),
            FnBody::Stmts(stmts) => scan_stmts_prelude(stmts, p),
        }
    }
}

pub fn scan_spec_text_prelude(spec: &str, p: &mut PreludeNeeds) {
    if spec.contains("Option<") || spec.contains("Some(") {
        p.option = true;
    }
    if spec.contains("Result<") || spec.contains("Ok(") || spec.contains("Err(") {
        p.result = true;
    }
    if spec.contains("Unit") {
        p.unit = true;
    }
    if spec.contains("DateTime") {
        p.datetime = true;
    }
    if spec.contains("TimeDelta") {
        p.timedelta = true;
    }
    if spec.contains("DateOf(") {
        p.date_of = true;
        p.date = true;
        p.datetime = true;
    }
    if spec.contains("Weekday(") {
        p.weekday = true;
        p.date = true;
    }
    if spec.contains("FormatDateIso(") {
        p.format_date_iso = true;
        p.date = true;
    }
    if spec.contains("DATE_MAX") {
        p.date_max = true;
        p.date = true;
    }
    if spec.contains("UuidHex(") {
        p.uuid_hex = true;
        p.uuid = true;
    }
    if spec.contains("UuidToString(") {
        p.uuid_to_str = true;
        p.uuid = true;
    }
    if spec.contains("ParseUuid(") {
        p.parse_uuid = true;
        p.uuid = true;
        p.option = true;
    }
    if spec.contains("Uuid5(") {
        p.uuid5 = true;
        p.uuid = true;
    }
    if spec.contains("IntToString(") {
        p.int_to_str = true;
    }
    if spec.contains("RealToString(") {
        p.real_to_str = true;
    }
    if spec.contains("StartsWith(") {
        p.starts_with = true;
    }
    if spec.contains("EndsWith(") {
        p.ends_with = true;
    }
    if spec.contains("ContainsStr(") {
        p.contains_str = true;
    }
    if spec.contains("ReplaceStr(") {
        p.replace_str = true;
    }
    if spec.contains("MapKeysSeq(") {
        p.map_keys_seq = true;
    }
    if spec.contains("SetToSeq(") {
        p.set_to_seq = true;
    }
    if spec.contains("SeqToSet(") {
        p.seq_to_set = true;
    }
    if spec.contains("SeqReversed(") {
        p.seq_reversed = true;
    }
    if spec.contains("StrLt(") {
        p.str_lt = true;
    }
    if spec.contains("UuidLt(") {
        p.uuid_lt = true;
        p.uuid = true;
    }
    if spec.contains("DedupeSeq(") {
        p.dedupe_seq = true;
    }
    if spec.contains("Strip(") {
        p.strip = true;
    }
    if spec.contains("Rstrip(") || spec.contains("RstripIdempotent") {
        p.rstrip = true;
    }
    if spec.contains("Lstrip(") || spec.contains("LstripIdempotent") {
        p.lstrip = true;
    }
    if spec.contains("SplitFirst(") {
        p.split_first = true;
    }
    if spec.contains("RsplitFirst(") {
        p.rsplit_first = true;
        p.contains_str = true;
    }
    if spec.contains("Rpartition(") {
        p.rpartition = true;
        p.contains_str = true;
    }
    if spec.contains("IsAlnum(") {
        p.isalnum = true;
    }
    if spec.contains("UUID_NAMESPACE_URL") {
        p.uuid_ns_url = true;
        p.uuid = true;
    }
    if spec.contains("UUID_NAMESPACE_DNS") {
        p.uuid_ns_dns = true;
        p.uuid = true;
    }
    if spec.contains("UUID_NAMESPACE_OID") {
        p.uuid_ns_oid = true;
        p.uuid = true;
    }
    if spec.contains("UUID_NAMESPACE_X500") {
        p.uuid_ns_x500 = true;
        p.uuid = true;
    }
    if spec.contains("CollapseWhitespace(") {
        p.collapse_whitespace = true;
    }
    if spec.contains("SlicePrefix(") {
        p.slice_prefix = true;
    }
    if spec.contains("SliceSuffix(") {
        p.slice_suffix = true;
    }
    if spec.contains("SliceRange(") {
        p.slice_range = true;
    }
    if spec.contains("JoinStr(") {
        p.join_str = true;
    }
    if spec.contains("StripCasefold(") {
        p.strip_casefold = true;
    }
    if spec.contains("Casefold(") || spec.contains("CasefoldIdempotent") {
        p.casefold = true;
    }
    if spec.contains("Lower(") || spec.contains("LowerIdempotent") {
        p.lower_str = true;
    }
    if spec.contains("Upper(") || spec.contains("UpperIdempotent") {
        p.upper_str = true;
    }
    if spec.contains("StrOrNone(") {
        p.str_or_none = true;
        p.option = true;
    }
    if spec.contains("IsEmptyOrNone(") {
        p.is_empty_or_none = true;
        p.option = true;
    }
    if spec.contains("PyTruthy(") {
        p.py_truthy = true;
    }
    if spec.contains("MinInt(") {
        p.min_int = true;
    }
    if spec.contains("MaxInt(") {
        p.max_int = true;
    }
    if spec.contains("MinReal(") {
        p.min_real = true;
    }
    if spec.contains("MaxReal(") {
        p.max_real = true;
    }
    if spec.contains("PyFloorDiv(") {
        p.py_floor_div = true;
    }
    if spec.contains("PyIntFromReal(") {
        p.py_int_from_real = true;
    }
    if spec.contains("MathCeil(") {
        p.math_ceil = true;
    }
    if spec.contains("PowInt(") {
        p.pow_int = true;
    }
}

pub fn scan_stmts_prelude(stmts: &[Stmt], p: &mut PreludeNeeds) {
    for stmt in stmts {
        match stmt {
            Stmt::VarDecl { ty, val, .. } => {
                if let Some(t) = ty {
                    p.record_type(t);
                }
                scan_expr_prelude(val, p);
            }
            Stmt::VarDeclUninit { ty, .. } => {
                p.record_type(ty);
            }
            Stmt::TupleUnpackDecl { val, .. } | Stmt::Assign { val, .. } => {
                scan_expr_prelude(val, p);
            }
            Stmt::MethodCallAssign { receiver, args, .. }
            | Stmt::MethodCallUnpack { receiver, args, .. }
            | Stmt::ReturnMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver {
                    scan_expr_prelude(r, p);
                }
                for a in args {
                    scan_expr_prelude(a, p);
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr_prelude(cond, p);
                scan_stmts_prelude(then_body, p);
                scan_stmts_prelude(else_body, p);
            }
            Stmt::Match { scrutinee, arms } => {
                scan_expr_prelude(scrutinee, p);
                for (_, body) in arms {
                    scan_stmts_prelude(body, p);
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                scan_expr_prelude(cond, p);
                for s in invariants.iter().chain(decreases.iter()) {
                    scan_spec_text_prelude(s, p);
                }
                scan_stmts_prelude(body, p);
            }
            Stmt::Assert(text) => scan_spec_text_prelude(text, p),
            Stmt::Located(_, inner) => scan_stmts_prelude(std::slice::from_ref(inner.as_ref()), p),
            Stmt::Return(e) => scan_expr_prelude(e, p),
            Stmt::Break => {}
        }
    }
}

pub fn scan_expr_prelude(expr: &Expr, p: &mut PreludeNeeds) {
    if let Expr::UnionWrap {
        union_name,
        ctor_name,
        ..
    }
    | Expr::UnionUnwrap {
        union_name,
        ctor_name,
        ..
    }
    | Expr::UnionVariantTest {
        union_name,
        ctor_name,
        ..
    } = expr
        && union_name == "PyObject"
    {
        p.record_opaque("PyObject");
        if let Some(record) = ctor_name.strip_prefix("PyRecord'") {
            p.object_records.insert(record.to_owned());
        }
    }
    if let Expr::Call { callee, .. } = expr {
        match callee.as_str() {
            "Py'Combining" | "Py'Nfd" | "Py'Nfkd" | "Py'Compose" => {
                p.normalization.insert(match callee.as_str() {
                    "Py'Nfd" => "Canonical",
                    "Py'Nfkd" => "Compatibility",
                    "Py'Compose" => "Composition",
                    _ => "Combining",
                });
                p.ascii |= callee != "Py'Combining";
            }
            "PyAscii" => p.ascii = true,
            "Py'CharAt" => p.char_at = true,
            "PyOrd" => p.ord = true,
            "Py'Freeze" => {
                p.freeze_object = true;
                p.record_opaque("PyObject");
            }
            "Py'Utf16Bytes" => p.utf16_bytes = true,
            "Py'ReEscape" => {
                p.patterns.insert("escape");
            }
            "Py'ReTest" | "Py'ReCollect" | "Py'ReReplace" | "Py'ReLookup" | "Py'ReGroup"
            | "Py'ReIter" | "Py'ReCaptured" => {
                if matches!(
                    callee.as_str(),
                    "Py'ReLookup" | "Py'ReGroup" | "Py'ReIter" | "Py'ReCaptured"
                ) {
                    p.option = true;
                    p.patterns.insert("values");
                }
                p.isalnum = true;
                p.unicode_predicates.insert("Decimal");
                p.patterns.insert("class");
                p.patterns.insert("sequence");
            }
            "PyPattern" => {
                p.isalnum = true;
                p.unicode_predicates.insert("Decimal");
                p.patterns.insert("class");
            }
            "PyFullMatch" => {
                p.patterns.insert("full");
            }
            "PySearch" => {
                p.patterns.insert("search");
            }
            "PySub" => {
                p.patterns.insert("sub");
            }
            "PyFindAll" => {
                p.patterns.insert("findall");
            }
            "PyIsDigit" => {
                p.unicode_predicates.insert("Digit");
            }
            "PyIsAlpha" => {
                p.unicode_predicates.insert("Alpha");
            }
            "PyIsNumeric" => {
                p.unicode_predicates.insert("Numeric");
            }
            "PyIsDecimal" => {
                p.unicode_predicates.insert("Decimal");
            }
            "UuidOrd" => {
                p.uuid = true;
                p.uuid_lt = true;
            }
            "Py'SortValues" => p.sort_by = true,
            "PySortInts" => p.sort_ints = true,
            "PyRange" => p.range = true,
            "Py'FlattenSet" => p.flatten_set = true,
            "Py'Sha256Hex" => p.sha256_hex = true,
            "PySlice" => p.slice_seq = true,
            "Py'Find" | "Py'Found" => {
                p.str_search = true;
                p.slice_seq = true;
                p.split_first = true;
                p.rsplit_first = true;
                p.contains_str = true;
            }
            "Py'StrCount" => {
                p.str_count = true;
                p.contains_str = true;
                p.slice_seq = true;
            }
            "Py'Index" | "Py'Count" => p.sequence_search = true,
            "PyUtcDay" => {
                p.utc_day = true;
                p.datetime = true;
                p.date = true;
            }
            "PyLines" => p.split_lines = true,
            "PyEscapeHtml" => {
                p.escape_html = true;
                p.replace_str = true;
            }
            "PyTrim" => p.strip = true,
            "PySplit" | "PyPartition" | "PySplitWords" => {
                p.split_first = true;
                p.split_all = true;
                if callee == "PySplitWords" {
                    p.collapse_whitespace = true;
                    p.split_words = true;
                }
            }
            _ => (),
        }
    }
    match expr {
        Expr::EmptyMap { key, value } => {
            p.record_type(key);
            p.record_type(value);
        }
        Expr::UnitLit => p.unit = true,
        Expr::NoneLit
        | Expr::Some(_)
        | Expr::OptionIsNone(_)
        | Expr::OptionIsSome(_)
        | Expr::OptionValue(_)
        | Expr::OptionOrElse { .. }
        | Expr::EnumParse { .. }
        | Expr::MapGet { .. } => {
            p.option = true;
        }
        Expr::Ok(_) | Expr::Err(_) => {
            p.result = true;
        }
        Expr::StrOrNone(_) => {
            p.option = true;
            p.str_or_none = true;
        }
        Expr::IsEmptyOrNone(_) => {
            p.option = true;
            p.is_empty_or_none = true;
        }
        Expr::PyTruthy(_) => p.py_truthy = true,
        Expr::StartsWith { .. } => p.starts_with = true,
        Expr::EndsWith { .. } => p.ends_with = true,
        Expr::ContainsStr { .. } => p.contains_str = true,
        Expr::ReplaceStr { .. } => p.replace_str = true,
        Expr::MapKeysSeq(_) => p.map_keys_seq = true,
        Expr::SetToSeq(_) => p.set_to_seq = true,
        Expr::SeqToSet(_) => p.seq_to_set = true,
        Expr::SeqReversed(_) => p.seq_reversed = true,
        Expr::StrLt(_, _) => p.str_lt = true,
        Expr::UuidLt(_, _) => {
            p.uuid = true;
            p.uuid_lt = true;
        }
        Expr::DedupeSeq(_) => p.dedupe_seq = true,
        Expr::TimeCtor { microsecond, .. } => {
            p.time = true;
            if microsecond.is_some() {
                p.time_unit_us = true;
            }
        }
        Expr::DateTimeCombine { .. } => {
            p.date = true;
            p.time = true;
            p.datetime = true;
        }
        Expr::Strip(_) => p.strip = true,
        Expr::Rstrip { .. } => p.rstrip = true,
        Expr::Lstrip { .. } => p.lstrip = true,
        Expr::SplitFirst { .. } => p.split_first = true,
        Expr::RsplitFirst { .. } => {
            p.rsplit_first = true;
            p.contains_str = true;
        }
        Expr::Rpartition { .. } => {
            p.rpartition = true;
            p.contains_str = true;
        }
        Expr::IsAlnum(_) => p.isalnum = true,
        Expr::UuidNamespace(name) => {
            p.uuid = true;
            match name.as_str() {
                "UUID_NAMESPACE_URL" => p.uuid_ns_url = true,
                "UUID_NAMESPACE_DNS" => p.uuid_ns_dns = true,
                "UUID_NAMESPACE_OID" => p.uuid_ns_oid = true,
                "UUID_NAMESPACE_X500" => p.uuid_ns_x500 = true,
                _ => {}
            }
        }
        Expr::CollapseWhitespace(_) => p.collapse_whitespace = true,
        Expr::SlicePrefix { .. } => p.slice_prefix = true,
        Expr::SliceSuffix { .. } => p.slice_suffix = true,
        Expr::SliceRange { .. } => p.slice_range = true,
        Expr::JoinStr { .. } => p.join_str = true,
        Expr::StripCasefold(_) => p.strip_casefold = true,
        Expr::Casefold(_) => p.casefold = true,
        Expr::Lower(_) => p.lower_str = true,
        Expr::Upper(_) => p.upper_str = true,
        Expr::PowInt { .. } => p.pow_int = true,
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            p.timedelta = true;
            if milliseconds.is_some() || microseconds.is_some() {
                p.time_unit_us = true;
            }
            if [
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            ]
            .into_iter()
            .flatten()
            .any(|a| a.is_real)
            {
                p.py_int_from_real = true;
            }
        }
        Expr::DateTimeTimestamp(_) => {
            p.datetime = true;
        }
        Expr::TimeDeltaTotalSeconds(_) => {
            p.timedelta = true;
        }
        Expr::TimeDeltaDays(_) => {
            p.py_floor_div = true;
        }
        Expr::Weekday(_) => {
            p.date = true;
            p.weekday = true;
        }
        Expr::DateOf(_) => {
            p.date = true;
            p.datetime = true;
            p.date_of = true;
        }
        Expr::FormatDateIso(_) => {
            p.date = true;
            p.format_date_iso = true;
        }
        Expr::DateMax => {
            p.date = true;
            p.date_max = true;
        }
        Expr::UuidHex(_) => {
            p.uuid = true;
            p.uuid_hex = true;
        }
        Expr::UuidToString(_) => {
            p.uuid = true;
            p.uuid_to_str = true;
        }
        Expr::ParseUuid(_) => {
            p.uuid = true;
            p.option = true;
            p.parse_uuid = true;
        }
        Expr::Uuid5 { .. } => {
            p.uuid = true;
            p.uuid5 = true;
        }
        Expr::IntToString(_) => p.int_to_str = true,
        Expr::RealToString(_) => p.real_to_str = true,
        Expr::MinInt(_, _) => p.min_int = true,
        Expr::MaxInt(_, _) => p.max_int = true,
        Expr::MinReal(_, _) => p.min_real = true,
        Expr::MaxReal(_, _) => p.max_real = true,
        Expr::FloorDiv { .. } => p.py_floor_div = true,
        Expr::IntFromReal(_) => p.py_int_from_real = true,
        Expr::MathCeil(_) => p.math_ceil = true,
        _ => {}
    }
    match expr {
        Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner)
        | Expr::EnumValue { expr: inner, .. }
        | Expr::EnumParse { expr: inner, .. }
        | Expr::UnionVariantTest { target: inner, .. }
        | Expr::UnionUnwrap { target: inner, .. }
        | Expr::FieldAccess { target: inner, .. }
        | Expr::TupleIndex { target: inner, .. }
        | Expr::OptionIsNone(inner)
        | Expr::OptionIsSome(inner)
        | Expr::OptionValue(inner)
        | Expr::StrOrNone(inner)
        | Expr::IsEmptyOrNone(inner)
        | Expr::PyTruthy(inner)
        | Expr::UnaryOp { expr: inner, .. }
        | Expr::IntToReal(inner)
        | Expr::IntFromReal(inner)
        | Expr::MathCeil(inner)
        | Expr::StripCasefold(inner)
        | Expr::Casefold(inner)
        | Expr::Lower(inner)
        | Expr::Upper(inner)
        | Expr::DateTimeTimestamp(inner)
        | Expr::TimeDeltaTotalSeconds(inner)
        | Expr::TimeDeltaDays(inner)
        | Expr::Strip(inner)
        | Expr::CollapseWhitespace(inner)
        | Expr::Weekday(inner)
        | Expr::DateOf(inner)
        | Expr::FormatDateIso(inner)
        | Expr::UuidHex(inner)
        | Expr::UuidToString(inner)
        | Expr::ParseUuid(inner)
        | Expr::IsAlnum(inner)
        | Expr::IntToString(inner)
        | Expr::RealToString(inner)
        | Expr::MapKeys(inner)
        | Expr::MapKeysSeq(inner)
        | Expr::SetToSeq(inner)
        | Expr::SeqToSet(inner)
        | Expr::SeqReversed(inner)
        | Expr::DedupeSeq(inner)
        | Expr::Len(inner) => scan_expr_prelude(inner, p),
        Expr::OptionOrElse { opt, fallback, .. } => {
            scan_expr_prelude(opt, p);
            scan_expr_prelude(fallback, p);
        }
        Expr::BinOp { left, right, .. }
        | Expr::FloorDiv { left, right }
        | Expr::PowInt {
            base: left,
            exp: right,
        }
        | Expr::MinInt(left, right)
        | Expr::StrLt(left, right)
        | Expr::UuidLt(left, right)
        | Expr::MaxInt(left, right)
        | Expr::MinReal(left, right)
        | Expr::MaxReal(left, right)
        | Expr::StartsWith {
            s: left,
            prefix: right,
        }
        | Expr::EndsWith {
            s: left,
            suffix: right,
        }
        | Expr::ContainsStr {
            s: left,
            sub: right,
        }
        | Expr::Rstrip {
            s: left,
            chars: right,
        }
        | Expr::Lstrip {
            s: left,
            chars: right,
        }
        | Expr::SplitFirst {
            s: left,
            sep: right,
        }
        | Expr::RsplitFirst {
            s: left,
            sep: right,
        }
        | Expr::Rpartition {
            s: left,
            sep: right,
        }
        | Expr::Uuid5 {
            ns: left,
            name: right,
        }
        | Expr::DateTimeCombine {
            date: left,
            time: right,
        }
        | Expr::SlicePrefix { s: left, n: right }
        | Expr::SliceSuffix { s: left, n: right }
        | Expr::JoinStr {
            sep: left,
            xs: right,
        }
        | Expr::MapGet {
            map: left,
            key: right,
        }
        | Expr::Index {
            target: left,
            index: right,
        } => {
            scan_expr_prelude(left, p);
            scan_expr_prelude(right, p);
        }
        Expr::ReplaceStr { s, old, new_s } => {
            scan_expr_prelude(s, p);
            scan_expr_prelude(old, p);
            scan_expr_prelude(new_s, p);
        }
        Expr::SliceRange { s, lo, hi } => {
            scan_expr_prelude(s, p);
            scan_expr_prelude(lo, p);
            scan_expr_prelude(hi, p);
        }
        Expr::TimeCtor {
            hour,
            minute,
            second,
            microsecond,
        } => {
            for a in [hour, minute, second, microsecond].into_iter().flatten() {
                scan_expr_prelude(a, p);
            }
        }
        Expr::MapUpdate { map, key, val } => {
            scan_expr_prelude(map, p);
            scan_expr_prelude(key, p);
            scan_expr_prelude(val, p);
        }
        Expr::SeqUpdate { seq, index, val } => {
            scan_expr_prelude(seq, p);
            scan_expr_prelude(index, p);
            scan_expr_prelude(val, p);
        }
        Expr::DatatypeUpdate { target, updates } => {
            scan_expr_prelude(target, p);
            for (_, v) in updates {
                scan_expr_prelude(v, p);
            }
        }
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            for arg in [
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            ]
            .into_iter()
            .flatten()
            {
                scan_expr_prelude(&arg.expr, p);
            }
        }
        Expr::MapLit(pairs) => {
            for (k, v) in pairs {
                scan_expr_prelude(k, p);
                scan_expr_prelude(v, p);
            }
        }
        Expr::MapComp { map, cond, val, .. } => {
            scan_expr_prelude(map, p);
            if let Some(c) = cond {
                scan_expr_prelude(c, p);
            }
            scan_expr_prelude(val, p);
        }
        Expr::Slice { target, start, end } => {
            scan_expr_prelude(target, p);
            if let Some(s) = start {
                scan_expr_prelude(s, p);
            }
            if let Some(e) = end {
                scan_expr_prelude(e, p);
            }
        }
        Expr::MethodCall { target, args, .. } => {
            scan_expr_prelude(target, p);
            for a in args {
                scan_expr_prelude(a, p);
            }
        }
        Expr::SetLit(elts)
        | Expr::SeqLit(elts)
        | Expr::TupleLit(elts)
        | Expr::Call { args: elts, .. }
        | Expr::DataclassCtor { args: elts, .. }
        | Expr::UnionWrap { args: elts, .. } => {
            for e in elts {
                scan_expr_prelude(e, p);
            }
        }
        Expr::SetComp {
            iter, cond, elt, ..
        } => {
            scan_expr_prelude(iter, p);
            if let Some(c) = cond {
                scan_expr_prelude(c, p);
            }
            scan_expr_prelude(elt, p);
        }
        Expr::SeqMap { len, body, .. } => {
            scan_expr_prelude(len, p);
            scan_expr_prelude(body, p);
        }
        Expr::Exists { iter, body, .. } | Expr::Forall { iter, body, .. } => {
            scan_expr_prelude(iter, p);
            scan_expr_prelude(body, p);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            scan_expr_prelude(cond, p);
            scan_expr_prelude(then_br, p);
            scan_expr_prelude(else_br, p);
        }
        Expr::Match { scrutinee, arms } => {
            scan_expr_prelude(scrutinee, p);
            for (_, body) in arms {
                scan_expr_prelude(body, p);
            }
        }
        Expr::Let { val, body, .. } => {
            scan_expr_prelude(val, p);
            scan_expr_prelude(body, p);
        }
        Expr::Assert {
            expr: text, body, ..
        } => {
            scan_spec_text_prelude(text, p);
            scan_expr_prelude(body, p);
        }
        Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::EmptyMap { .. }
        | Expr::NoneLit
        | Expr::DateMax
        | Expr::UuidNamespace(_)
        | Expr::Var(_)
        | Expr::This
        | Expr::EnumLit { .. } => {}
    }
}

pub fn collect_enum_value_uses_fn(f: &FunctionDecl, out: &mut HashSet<String>) {
    for p in &f.params {
        if let Some(def) = &p.default {
            collect_enum_value_uses_expr(def, out);
        }
    }
    if let Some(body) = &f.body {
        match body {
            FnBody::Expr(e) => collect_enum_value_uses_expr(e, out),
            FnBody::Stmts(stmts) => collect_enum_value_uses_stmts(stmts, out),
        }
    }
}

fn collect_enum_value_uses_stmts(stmts: &[Stmt], out: &mut HashSet<String>) {
    for s in stmts {
        match s {
            Stmt::VarDecl { val, .. }
            | Stmt::TupleUnpackDecl { val, .. }
            | Stmt::Assign { val, .. }
            | Stmt::Return(val) => collect_enum_value_uses_expr(val, out),
            Stmt::MethodCallAssign { receiver, args, .. }
            | Stmt::MethodCallUnpack { receiver, args, .. }
            | Stmt::ReturnMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver {
                    collect_enum_value_uses_expr(r, out);
                }
                for a in args {
                    collect_enum_value_uses_expr(a, out);
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_enum_value_uses_expr(cond, out);
                collect_enum_value_uses_stmts(then_body, out);
                collect_enum_value_uses_stmts(else_body, out);
            }
            Stmt::Match { scrutinee, arms } => {
                collect_enum_value_uses_expr(scrutinee, out);
                for (_, body) in arms {
                    collect_enum_value_uses_stmts(body, out);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_enum_value_uses_expr(cond, out);
                collect_enum_value_uses_stmts(body, out);
            }
            Stmt::Located(_, inner) => {
                collect_enum_value_uses_stmts(std::slice::from_ref(inner.as_ref()), out);
            }
            Stmt::VarDeclUninit { .. } | Stmt::Assert(_) | Stmt::Break => {}
        }
    }
}

pub fn collect_enum_value_uses_expr(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::EnumValue {
            enum_name,
            expr: inner,
        } => {
            out.insert(enum_name.clone());
            collect_enum_value_uses_expr(inner, out);
        }
        Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner)
        | Expr::EnumParse { expr: inner, .. }
        | Expr::UnionVariantTest { target: inner, .. }
        | Expr::UnionUnwrap { target: inner, .. }
        | Expr::FieldAccess { target: inner, .. }
        | Expr::TupleIndex { target: inner, .. }
        | Expr::OptionIsNone(inner)
        | Expr::OptionIsSome(inner)
        | Expr::OptionValue(inner)
        | Expr::StrOrNone(inner)
        | Expr::IsEmptyOrNone(inner)
        | Expr::PyTruthy(inner)
        | Expr::UnaryOp { expr: inner, .. }
        | Expr::IntToReal(inner)
        | Expr::IntFromReal(inner)
        | Expr::MathCeil(inner)
        | Expr::StripCasefold(inner)
        | Expr::Casefold(inner)
        | Expr::Lower(inner)
        | Expr::Upper(inner)
        | Expr::DateTimeTimestamp(inner)
        | Expr::TimeDeltaTotalSeconds(inner)
        | Expr::TimeDeltaDays(inner)
        | Expr::Strip(inner)
        | Expr::CollapseWhitespace(inner)
        | Expr::Weekday(inner)
        | Expr::DateOf(inner)
        | Expr::FormatDateIso(inner)
        | Expr::UuidHex(inner)
        | Expr::UuidToString(inner)
        | Expr::ParseUuid(inner)
        | Expr::IsAlnum(inner)
        | Expr::IntToString(inner)
        | Expr::RealToString(inner)
        | Expr::MapKeys(inner)
        | Expr::MapKeysSeq(inner)
        | Expr::SetToSeq(inner)
        | Expr::SeqToSet(inner)
        | Expr::SeqReversed(inner)
        | Expr::DedupeSeq(inner)
        | Expr::Len(inner)
        | Expr::Assert { body: inner, .. } => collect_enum_value_uses_expr(inner, out),
        Expr::OptionOrElse {
            opt: left,
            fallback: right,
            ..
        }
        | Expr::BinOp { left, right, .. }
        | Expr::FloorDiv { left, right }
        | Expr::PowInt {
            base: left,
            exp: right,
        }
        | Expr::MinInt(left, right)
        | Expr::StrLt(left, right)
        | Expr::UuidLt(left, right)
        | Expr::MaxInt(left, right)
        | Expr::MinReal(left, right)
        | Expr::MaxReal(left, right)
        | Expr::StartsWith {
            s: left,
            prefix: right,
        }
        | Expr::EndsWith {
            s: left,
            suffix: right,
        }
        | Expr::ContainsStr {
            s: left,
            sub: right,
        }
        | Expr::Rstrip {
            s: left,
            chars: right,
        }
        | Expr::Lstrip {
            s: left,
            chars: right,
        }
        | Expr::SplitFirst {
            s: left,
            sep: right,
        }
        | Expr::RsplitFirst {
            s: left,
            sep: right,
        }
        | Expr::Rpartition {
            s: left,
            sep: right,
        }
        | Expr::Uuid5 {
            ns: left,
            name: right,
        }
        | Expr::DateTimeCombine {
            date: left,
            time: right,
        } => {
            collect_enum_value_uses_expr(left, out);
            collect_enum_value_uses_expr(right, out);
        }
        Expr::SlicePrefix { s: left, n: right }
        | Expr::SliceSuffix { s: left, n: right }
        | Expr::JoinStr {
            sep: left,
            xs: right,
        }
        | Expr::MapGet {
            map: left,
            key: right,
        }
        | Expr::Index {
            target: left,
            index: right,
        }
        | Expr::SeqMap {
            len: left,
            body: right,
            ..
        }
        | Expr::Exists {
            iter: left,
            body: right,
            ..
        }
        | Expr::Forall {
            iter: left,
            body: right,
            ..
        }
        | Expr::Let {
            val: left,
            body: right,
            ..
        } => {
            collect_enum_value_uses_expr(left, out);
            collect_enum_value_uses_expr(right, out);
        }
        Expr::ReplaceStr { s, old, new_s } => {
            collect_enum_value_uses_expr(s, out);
            collect_enum_value_uses_expr(old, out);
            collect_enum_value_uses_expr(new_s, out);
        }
        Expr::SliceRange { s, lo, hi } => {
            collect_enum_value_uses_expr(s, out);
            collect_enum_value_uses_expr(lo, out);
            collect_enum_value_uses_expr(hi, out);
        }
        Expr::MapUpdate { map, key, val } => {
            collect_enum_value_uses_expr(map, out);
            collect_enum_value_uses_expr(key, out);
            collect_enum_value_uses_expr(val, out);
        }
        Expr::SeqUpdate { seq, index, val } => {
            collect_enum_value_uses_expr(seq, out);
            collect_enum_value_uses_expr(index, out);
            collect_enum_value_uses_expr(val, out);
        }
        Expr::DatatypeUpdate { target, updates } => {
            collect_enum_value_uses_expr(target, out);
            for (_, v) in updates {
                collect_enum_value_uses_expr(v, out);
            }
        }
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            for a in [
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            ]
            .into_iter()
            .flatten()
            {
                collect_enum_value_uses_expr(&a.expr, out);
            }
        }
        Expr::TimeCtor {
            hour,
            minute,
            second,
            microsecond,
        } => {
            for a in [hour, minute, second, microsecond].into_iter().flatten() {
                collect_enum_value_uses_expr(a, out);
            }
        }
        Expr::MapLit(pairs) => {
            for (k, v) in pairs {
                collect_enum_value_uses_expr(k, out);
                collect_enum_value_uses_expr(v, out);
            }
        }
        Expr::MapComp { map, cond, val, .. } => {
            collect_enum_value_uses_expr(map, out);
            if let Some(c) = cond {
                collect_enum_value_uses_expr(c, out);
            }
            collect_enum_value_uses_expr(val, out);
        }
        Expr::SetComp {
            iter, cond, elt, ..
        } => {
            collect_enum_value_uses_expr(iter, out);
            if let Some(c) = cond {
                collect_enum_value_uses_expr(c, out);
            }
            collect_enum_value_uses_expr(elt, out);
        }
        Expr::Slice { target, start, end } => {
            collect_enum_value_uses_expr(target, out);
            if let Some(s) = start {
                collect_enum_value_uses_expr(s, out);
            }
            if let Some(e) = end {
                collect_enum_value_uses_expr(e, out);
            }
        }
        Expr::MethodCall { target, args, .. } => {
            collect_enum_value_uses_expr(target, out);
            for a in args {
                collect_enum_value_uses_expr(a, out);
            }
        }
        Expr::SetLit(elts)
        | Expr::SeqLit(elts)
        | Expr::TupleLit(elts)
        | Expr::Call { args: elts, .. }
        | Expr::DataclassCtor { args: elts, .. }
        | Expr::UnionWrap { args: elts, .. } => {
            for e in elts {
                collect_enum_value_uses_expr(e, out);
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_enum_value_uses_expr(cond, out);
            collect_enum_value_uses_expr(then_br, out);
            collect_enum_value_uses_expr(else_br, out);
        }
        Expr::Match { scrutinee, arms } => {
            collect_enum_value_uses_expr(scrutinee, out);
            for (_, body) in arms {
                collect_enum_value_uses_expr(body, out);
            }
        }
        Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::EmptyMap { .. }
        | Expr::NoneLit
        | Expr::DateMax
        | Expr::UuidNamespace(_)
        | Expr::Var(_)
        | Expr::This
        | Expr::EnumLit { .. } => {}
    }
}
