//! Pure Python AST inspection and formatting helpers.

use super::imports::{ImportTarget, ModuleLoader};
use super::{DataclassMeta, VerifyError};
use crate::verify::emit_dafny::format_expr_for_spec;
use crate::verify::ir::{
    BinOp, EnumKind, Expr, FnBody, FunctionDecl, Param, SourceLoc, Stmt, Type, UnaryOp,
    sanitize_ident,
};
use ruff_python_ast as py;
use ruff_text_size::Ranged;
use std::collections::{HashMap, HashSet};

// =============================================================================
// Pure AST inspection & formatting helpers
// =============================================================================

pub(super) fn format_dafny_real(v: f64, line: usize) -> Result<String, VerifyError> {
    if !v.is_finite() {
        return Err(VerifyError::new(format!(
            "line {line}: non-finite float literal `{v}` is not supported"
        )));
    }
    let s = format!("{v}");
    if s.contains('e') || s.contains('E') {
        // Convert scientific notation into plain decimal digits.
        let formatted = format!("{v:.15}");
        let trimmed = formatted.trim_end_matches('0');
        let out = if trimmed.ends_with('.') {
            format!("{trimmed}0")
        } else {
            trimmed.to_string()
        };
        Ok(out)
    } else if s.contains('.') {
        Ok(s)
    } else {
        Ok(format!("{s}.0"))
    }
}

pub(super) fn arith_binop(op: py::Operator) -> BinOp {
    match op {
        py::Operator::Add => BinOp::Add,
        py::Operator::Sub => BinOp::Sub,
        py::Operator::Mult => BinOp::Mul,
        _ => unreachable!(),
    }
}

pub(super) fn collect_union_exprs<'a>(expr: &'a py::Expr, out: &mut Vec<&'a py::Expr>) {
    if let py::Expr::BinOp(b) = expr
        && b.op == py::Operator::BitOr
    {
        collect_union_exprs(&b.left, out);
        collect_union_exprs(&b.right, out);
    } else {
        out.push(expr);
    }
}

pub(super) fn unpack_subscript_tuple(slice: &py::Expr) -> Vec<&py::Expr> {
    match slice {
        py::Expr::Tuple(t) => t.elts.iter().collect(),
        other => vec![other],
    }
}

pub(super) fn enum_class_kind(c: &py::StmtClassDef) -> Option<EnumKind> {
    let args = c.arguments.as_ref()?;
    let mut has_plain_enum = false;
    let mut has_str_base = false;
    let mut has_int_base = false;
    for b in &args.args {
        let base_name = match b {
            py::Expr::Name(n) => n.id.as_str(),
            py::Expr::Attribute(a) => a.attr.as_str(),
            _ => continue,
        };
        match base_name {
            "StrEnum" => return Some(EnumKind::Str),
            "IntEnum" => return Some(EnumKind::Int),
            "Enum" => has_plain_enum = true,
            "str" => has_str_base = true,
            "int" => has_int_base = true,
            _ => {}
        }
    }
    if has_plain_enum {
        if has_str_base {
            Some(EnumKind::Str)
        } else if has_int_base {
            Some(EnumKind::Int)
        } else {
            Some(EnumKind::Plain)
        }
    } else {
        None
    }
}

pub(super) fn is_enum_class(c: &py::StmtClassDef) -> bool {
    enum_class_kind(c).is_some()
}

pub(super) fn is_classvar_annotation(ann: &py::Expr) -> bool {
    match ann {
        py::Expr::Name(n) => n.id.as_str() == "ClassVar",
        py::Expr::Attribute(a) => a.attr.as_str() == "ClassVar",
        py::Expr::Subscript(s) => is_classvar_annotation(&s.value),
        _ => false,
    }
}

/// Whether an IR expression is guaranteed to be total (no preconditions, division,
/// indexing, or calls) and cheap enough that branch-hoisting is unnecessary.
pub(super) fn expr_is_total_trivial(expr: &Expr) -> bool {
    match expr {
        Expr::UnitLit
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::BoolLit(_)
        | Expr::StrLit(_)
        | Expr::NoneLit
        | Expr::Var(_)
        | Expr::This
        | Expr::EnumLit { .. }
        | Expr::DateMax
        | Expr::UuidNamespace(_) => true,
        Expr::Some(inner) | Expr::Ok(inner) | Expr::Err(inner) => expr_is_total_trivial(inner),
        Expr::SeqLit(v) | Expr::SetLit(v) | Expr::TupleLit(v) => {
            v.iter().all(expr_is_total_trivial)
        }
        Expr::MapLit(v) => v
            .iter()
            .all(|(k, val)| expr_is_total_trivial(k) && expr_is_total_trivial(val)),
        _ => false,
    }
}

pub(super) enum ZipStrictMode {
    False,
    True,
    Dynamic(Expr),
}

pub(super) fn build_zip_strict_assert(seq_exprs: &[Expr], mode: ZipStrictMode) -> Option<String> {
    if seq_exprs.len() < 2 {
        return None;
    }
    let eqs = || {
        let first = format_expr_for_spec(&seq_exprs[0]);
        seq_exprs[1..]
            .iter()
            .map(|s| format!("|{first}| == |{}|", format_expr_for_spec(s)))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    match mode {
        ZipStrictMode::False => None,
        ZipStrictMode::True => Some(eqs()),
        ZipStrictMode::Dynamic(cond_e) => {
            let cond_s = format_expr_for_spec(&cond_e);
            Some(format!("({cond_s}) ==> ({})", eqs()))
        }
    }
}

pub(super) fn is_zero_int_or_timedelta(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(0) => true,
        Expr::TimeDeltaCtor {
            weeks,
            days,
            hours,
            minutes,
            seconds,
            milliseconds,
            microseconds,
        } => {
            let parts = [
                weeks,
                days,
                hours,
                minutes,
                seconds,
                milliseconds,
                microseconds,
            ];
            parts.iter().all(|p| match p {
                None => true,
                Some(arg) => !arg.is_real && matches!(arg.expr.as_ref(), Expr::IntLit(0)),
            })
        }
        _ => false,
    }
}

pub(super) fn is_protocol_class(c: &py::StmtClassDef) -> bool {
    c.arguments.as_ref().is_some_and(|args| {
        args.args.iter().any(|b| match b {
            py::Expr::Name(n) => n.id.as_str() == "Protocol",
            py::Expr::Attribute(a) => a.attr.as_str() == "Protocol",
            _ => false,
        })
    })
}

pub(super) fn is_dataclass(c: &py::StmtClassDef) -> bool {
    c.decorator_list.iter().any(|d| match &d.expression {
        py::Expr::Name(n) => n.id.as_str() == "dataclass",
        py::Expr::Attribute(a) => a.attr.as_str() == "dataclass",
        py::Expr::Call(call) => match call.func.as_ref() {
            py::Expr::Name(n) => n.id.as_str() == "dataclass",
            py::Expr::Attribute(a) => a.attr.as_str() == "dataclass",
            _ => false,
        },
        _ => false,
    })
}

pub(super) fn is_pydantic_model(c: &py::StmtClassDef) -> bool {
    c.arguments.as_ref().is_some_and(|args| {
        args.args.iter().any(|b| match b {
            py::Expr::Name(n) => matches!(n.id.as_str(), "BaseModel" | "StrictModel"),
            py::Expr::Attribute(a) => matches!(a.attr.as_str(), "BaseModel" | "StrictModel"),
            _ => false,
        })
    })
}

pub(super) fn is_record_or_enum_class(c: &py::StmtClassDef) -> bool {
    is_enum_class(c) || is_dataclass(c) || is_protocol_class(c) || is_pydantic_model(c)
}

pub(super) fn has_decorator(f: &py::StmtFunctionDef, name: &str) -> bool {
    f.decorator_list.iter().any(|d| match &d.expression {
        py::Expr::Name(n) => n.id.as_str() == name,
        py::Expr::Attribute(a) => a.attr.as_str() == name,
        _ => false,
    })
}

pub(super) fn extract_dataclass_field_default(val: Option<&py::Expr>) -> (Option<py::Expr>, bool) {
    let Some(expr) = val else {
        return (None, true);
    };
    if let py::Expr::Call(call) = expr
        && matches!(
            call.func.as_ref(),
            py::Expr::Name(n) if matches!(n.id.as_str(), "field" | "Field")
        )
    {
        let mut init = true;
        let mut default_expr = None;
        // Pydantic `Field(default_val, ...)` supports a positional default (excluding `...`).
        if let Some(pos0) = call.arguments.args.first()
            && !matches!(pos0, py::Expr::EllipsisLiteral(_))
        {
            default_expr = Some(pos0.clone());
        }
        for kw in &call.arguments.keywords {
            if let Some(arg_name) = &kw.arg {
                match arg_name.as_str() {
                    "init" => {
                        if let py::Expr::BooleanLiteral(b) = &kw.value {
                            init = b.value;
                        }
                    }
                    "default" => {
                        if !matches!(kw.value, py::Expr::EllipsisLiteral(_)) {
                            default_expr = Some(kw.value.clone());
                        }
                    }
                    "default_factory" => {
                        if let py::Expr::Name(fn_name) = &kw.value {
                            match fn_name.id.as_str() {
                                "list" | "tuple" => {
                                    default_expr = Some(py::Expr::List(py::ExprList {
                                        elts: Vec::new(),
                                        ctx: py::ExprContext::Load,
                                        range: kw.value.range(),
                                        node_index: Default::default(),
                                    }));
                                }
                                "set" | "frozenset" => {
                                    default_expr = Some(py::Expr::Set(py::ExprSet {
                                        elts: Vec::new(),
                                        range: kw.value.range(),
                                        node_index: Default::default(),
                                    }));
                                }
                                "dict" => {
                                    default_expr = Some(py::Expr::Dict(py::ExprDict {
                                        items: Vec::new(),
                                        range: kw.value.range(),
                                        node_index: Default::default(),
                                    }));
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        return (default_expr, init);
    }
    (Some(expr.clone()), true)
}

pub(super) fn is_utc_expr(module: &str, loader: &ModuleLoader, expr: &py::Expr) -> bool {
    match expr {
        py::Expr::Name(n) => {
            if n.id.as_str() == "UTC" {
                return true;
            }
            loader
                .modules
                .get(module)
                .and_then(|pm| pm.imports.get(n.id.as_str()))
                .is_some_and(|imp| imp.module == "datetime" && imp.name == "UTC")
        }
        py::Expr::Attribute(a) => a.attr.as_str() == "UTC" || a.attr.as_str() == "utc",
        _ => false,
    }
}

pub(super) fn is_tzinfo_none_check(expr: &py::Expr) -> bool {
    if let py::Expr::Compare(c) = expr
        && c.ops.len() == 1
        && c.operands.len() == 2
        && matches!(c.ops[0], py::CmpOp::Is | py::CmpOp::IsNot)
    {
        let left_tz =
            matches!(&c.operands[0], py::Expr::Attribute(a) if a.attr.as_str() == "tzinfo");
        let right_none = matches!(&c.operands[1], py::Expr::NoneLiteral(_));
        return left_tz && right_none;
    }
    false
}

pub(super) fn is_none_empty_str_tuple(elts: &[py::Expr]) -> bool {
    if elts.len() != 2 {
        return false;
    }
    let has_none = elts.iter().any(|e| matches!(e, py::Expr::NoneLiteral(_)));
    let has_empty = elts
        .iter()
        .any(|e| matches!(e, py::Expr::StringLiteral(s) if s.value.to_str().is_empty()));
    has_none && has_empty
}

pub(super) fn expr_path(expr: &py::Expr) -> Option<String> {
    match expr {
        py::Expr::Name(n) => Some(n.id.as_str().to_string()),
        py::Expr::Attribute(a) => {
            let base = expr_path(&a.value)?;
            Some(format!("{base}.{}", a.attr.as_str()))
        }
        _ => None,
    }
}

pub(super) fn is_cheap_scrutinee(expr: &Expr) -> bool {
    match expr {
        Expr::Var(_) | Expr::This => true,
        Expr::FieldAccess { target, .. }
        | Expr::OptionValue(target)
        | Expr::UnionUnwrap { target, .. } => is_cheap_scrutinee(target),
        _ => false,
    }
}

pub(super) fn needs_explicit_var_type(expr: &Expr) -> bool {
    match expr {
        Expr::SeqLit(v) | Expr::SetLit(v) => v.is_empty(),
        Expr::MapLit(v) => v.is_empty(),
        Expr::NoneLit => true,
        _ => false,
    }
}

pub(super) fn pick_non_colliding_name(base: &str, params: &[Param], loop_var: &str) -> String {
    let empty = HashSet::new();
    pick_non_colliding_name_avoiding(base, params, loop_var, &empty)
}

pub(super) fn pick_non_colliding_name_avoiding(
    base: &str,
    params: &[Param],
    loop_var: &str,
    avoid: &HashSet<String>,
) -> String {
    let taken = |cand: &str| {
        cand == loop_var || avoid.contains(cand) || params.iter().any(|p| p.name == cand)
    };
    if !taken(base) {
        return base.to_string();
    }
    let mut n = 1;
    loop {
        let cand = format!("{base}_{n}");
        if !taken(&cand) {
            return cand;
        }
        n += 1;
    }
}

pub(super) fn is_wildcard_pattern(pat: &py::Pattern) -> bool {
    matches!(pat, py::Pattern::MatchAs(ma) if ma.pattern.is_none())
}

pub(super) fn simple_empty_class_pattern_name(pat: &py::Pattern) -> Option<String> {
    if let py::Pattern::MatchClass(mc) = pat
        && mc.arguments.patterns.is_empty()
        && mc.arguments.keywords.is_empty()
        && let py::Expr::Name(n) = mc.cls.as_ref()
    {
        return Some(n.id.as_str().to_string());
    }
    None
}

/// Recognize a resolved typing helper rather than any matching method name.
impl super::Lowerer {
    pub(super) fn is_assert_never_stmt(
        &self,
        module: &str,
        stmt: &py::Stmt,
        env: &super::LocalEnv,
    ) -> bool {
        let expr = match stmt {
            py::Stmt::Expr(e) => e.value.as_ref(),
            py::Stmt::Return(r) => match r.value.as_deref() {
                Some(e) => e,
                None => return false,
            },
            _ => return false,
        };
        let py::Expr::Call(call) = expr else {
            return false;
        };
        if call.arguments.args.len() != 1 || !call.arguments.keywords.is_empty() {
            return false;
        }
        let pm = self.loader.get(module);
        let unshadowed = |name: &str| {
            !env.vars.contains_key(name)
                && !env.local_fns.contains_key(name)
                && !pm.functions.contains_key(name)
                && !pm.classes.contains_key(name)
                && !pm.constants.contains_key(name)
        };
        let typing = |name: &str| matches!(name, "typing" | "typing_extensions");
        match call.func.as_ref() {
            py::Expr::Name(n) if unshadowed(n.id.as_str()) => pm
                .imports
                .get(n.id.as_str())
                .is_some_and(|target| target.name == "assert_never" && typing(&target.module)),
            py::Expr::Attribute(a) if a.attr.as_str() == "assert_never" => {
                matches!(a.value.as_ref(), py::Expr::Name(n) if unshadowed(n.id.as_str())
                    && pm.module_imports.get(n.id.as_str()).is_some_and(|name| typing(name)))
            }
            _ => false,
        }
    }

    /// Keep a typed IR expression for the assertion test, so prelude discovery,
    /// capture substitution and union rewrites still see its dependencies.
    pub(super) fn lower_python_assert(
        &mut self,
        module: &str,
        test: &py::Expr,
        env: &super::LocalEnv,
    ) -> Result<(Expr, super::LocalEnv), VerifyError> {
        let (value, ty) = self.lower_expr(module, test, env, Some(&Type::Bool))?;
        if matches!(ty, Type::Result(..) | Type::Unit) {
            return Err(self.err_node(
                module,
                test.range(),
                "assertion test must produce a value without raising",
            ));
        }
        let condition = if ty == Type::Bool {
            value
        } else {
            // Bind before coercion: even an always-truthy value can have a
            // precondition or an index access that must be checked.
            let name = self.fresh_local_name(env, "assert_value");
            Expr::Let {
                var: name.clone(),
                val: Box::new(value),
                body: Box::new(self.truthy_to_bool(Expr::Var(name), &ty)),
            }
        };
        let mut next = env.with_narrowed(&extract_positive_some(test));
        self.apply_isinstance_narrowing(module, test, env, &mut next)?;
        Ok((condition, next))
    }
}

pub(super) fn extract_positive_some(expr: &py::Expr) -> HashSet<String> {
    let mut out = HashSet::new();
    match expr {
        py::Expr::Name(_) | py::Expr::Attribute(_) => {
            if let Some(p) = expr_path(expr) {
                out.insert(p);
            }
        }
        py::Expr::Compare(c) if c.ops.len() == 1 && c.operands.len() == 2 => {
            if matches!(c.ops[0], py::CmpOp::IsNot | py::CmpOp::NotEq) {
                if matches!(&c.operands[1], py::Expr::NoneLiteral(_))
                    && let Some(p) = expr_path(&c.operands[0])
                {
                    out.insert(p);
                } else if matches!(&c.operands[0], py::Expr::NoneLiteral(_))
                    && let Some(p) = expr_path(&c.operands[1])
                {
                    out.insert(p);
                }
            } else if c.ops[0] == py::CmpOp::NotIn
                && container_contains_none(&c.operands[1])
                && let Some(p) = expr_path(&c.operands[0])
            {
                out.insert(p);
            }
        }
        py::Expr::BoolOp(b) if b.op == py::BoolOp::And => {
            for v in &b.values {
                out.extend(extract_positive_some(v));
            }
        }
        py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => {
            out.extend(extract_negative_some(&u.operand));
        }
        _ => {}
    }
    out
}

pub(super) fn extract_negative_some(expr: &py::Expr) -> HashSet<String> {
    let mut out = HashSet::new();
    match expr {
        py::Expr::Compare(c) if c.ops.len() == 1 && c.operands.len() == 2 => {
            if matches!(c.ops[0], py::CmpOp::Is | py::CmpOp::Eq) {
                if matches!(&c.operands[1], py::Expr::NoneLiteral(_))
                    && let Some(p) = expr_path(&c.operands[0])
                {
                    out.insert(p);
                } else if matches!(&c.operands[0], py::Expr::NoneLiteral(_))
                    && let Some(p) = expr_path(&c.operands[1])
                {
                    out.insert(p);
                }
            } else if c.ops[0] == py::CmpOp::In
                && container_contains_none(&c.operands[1])
                && let Some(p) = expr_path(&c.operands[0])
            {
                out.insert(p);
            }
        }
        py::Expr::BoolOp(b) if b.op == py::BoolOp::Or => {
            for v in &b.values {
                out.extend(extract_negative_some(v));
            }
        }
        py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => {
            out.extend(extract_positive_some(&u.operand));
        }
        _ => {}
    }
    out
}

pub(super) fn container_contains_none(expr: &py::Expr) -> bool {
    match expr {
        py::Expr::Tuple(t) => t.elts.iter().any(|e| matches!(e, py::Expr::NoneLiteral(_))),
        py::Expr::List(l) => l.elts.iter().any(|e| matches!(e, py::Expr::NoneLiteral(_))),
        py::Expr::Set(s) => s.elts.iter().any(|e| matches!(e, py::Expr::NoneLiteral(_))),
        _ => false,
    }
}

pub(super) fn branch_definitely_returns(stmts: &[&py::Stmt]) -> bool {
    for stmt in stmts {
        match stmt {
            py::Stmt::Return(_) | py::Stmt::Raise(_) => return true,
            py::Stmt::If(if_stmt) => {
                let then_ret = branch_definitely_returns(&if_stmt.body.iter().collect::<Vec<_>>());
                let has_else = if_stmt.elif_else_clauses.iter().any(|c| c.test.is_none());
                let all_clauses_ret = has_else
                    && if_stmt
                        .elif_else_clauses
                        .iter()
                        .all(|c| branch_definitely_returns(&c.body.iter().collect::<Vec<_>>()));
                if then_ret && all_clauses_ret {
                    return true;
                }
            }
            py::Stmt::Match(m) => {
                let has_wildcard = m
                    .cases
                    .iter()
                    .any(|c| is_wildcard_pattern(&c.pattern) && c.guard.is_none());
                if has_wildcard
                    && m.cases.iter().all(|c| {
                        let b: Vec<&py::Stmt> = c.body.iter().collect();
                        branch_definitely_returns(&b)
                    })
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn branch_ends_with_continue(stmts: &[&py::Stmt]) -> bool {
    matches!(stmts.last(), Some(py::Stmt::Continue(_)))
}

pub(super) fn branch_ends_with_break(stmts: &[&py::Stmt]) -> bool {
    matches!(stmts.last(), Some(py::Stmt::Break(_)))
}

pub(super) fn if_has_top_level_continue(if_stmt: &py::StmtIf) -> bool {
    if branch_ends_with_continue(&if_stmt.body.iter().collect::<Vec<_>>()) {
        return true;
    }
    if_stmt
        .elif_else_clauses
        .iter()
        .any(|c| branch_ends_with_continue(&c.body.iter().collect::<Vec<_>>()))
}

pub(super) fn is_simple_local_append_stmt(stmt: &py::Stmt) -> bool {
    matches!(
        stmt,
        py::Stmt::Expr(e)
            if matches!(
                e.value.as_ref(),
                py::Expr::Call(c)
                    if c.arguments.args.len() == 1
                        && c.arguments.keywords.is_empty()
                        && matches!(
                            c.func.as_ref(),
                            py::Expr::Attribute(a)
                                if matches!(a.attr.as_str(),"append"|"extend")
                                    && matches!(a.value.as_ref(), py::Expr::Name(_))
                        )
            )
    )
}

pub(super) fn expr_is_setdefault_call(expr: &py::Expr) -> bool {
    let py::Expr::Call(c) = expr else {
        return false;
    };
    let py::Expr::Attribute(a) = c.func.as_ref() else {
        return false;
    };
    if a.attr.as_str() == "setdefault" {
        return true;
    }
    if matches!(a.attr.as_str(), "append" | "add") {
        return expr_is_setdefault_call(&a.value);
    }
    false
}

pub(super) fn stmts_have_imperative_construct(stmts: &[py::Stmt]) -> bool {
    for stmt in stmts {
        match stmt {
            py::Stmt::For(_) | py::Stmt::While(_) | py::Stmt::AugAssign(_) => return true,
            py::Stmt::Assign(a)
                if matches!(a.targets.first(), Some(py::Expr::Subscript(_)))
                    || expr_is_setdefault_call(&a.value) =>
            {
                return true;
            }
            py::Stmt::AnnAssign(a) if a.value.as_deref().is_some_and(expr_is_setdefault_call) => {
                return true;
            }
            py::Stmt::Expr(e) => {
                if expr_is_setdefault_call(&e.value) {
                    return true;
                }
                if let py::Expr::Call(c) = e.value.as_ref()
                    && let py::Expr::Attribute(a) = c.func.as_ref()
                    && matches!(a.attr.as_str(), "add" | "update")
                {
                    return true;
                }
                if let py::Expr::Call(c) = e.value.as_ref()
                    && let py::Expr::Attribute(a) = c.func.as_ref()
                    && matches!(a.attr.as_str(), "append" | "extend")
                    && !is_simple_local_append_stmt(stmt)
                {
                    return true;
                }
            }
            py::Stmt::If(if_stmt) => {
                if if_stmt.elif_else_clauses.is_empty()
                    && if_stmt.body.len() == 1
                    && is_simple_local_append_stmt(&if_stmt.body[0])
                {
                    continue;
                }
                if stmts_have_imperative_construct(&if_stmt.body)
                    || if_stmt
                        .elif_else_clauses
                        .iter()
                        .any(|c| stmts_have_imperative_construct(&c.body))
                {
                    return true;
                }
            }
            py::Stmt::Match(m)
                if m.cases
                    .iter()
                    .any(|c| stmts_have_imperative_construct(&c.body)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(super) fn collect_direct_callees_in_stmts(stmts: &[py::Stmt], out: &mut Vec<String>) {
    for stmt in stmts {
        match stmt {
            py::Stmt::Return(r) => {
                if let Some(v) = &r.value {
                    collect_direct_callees_in_expr(v, out);
                }
            }
            py::Stmt::Assign(a) => collect_direct_callees_in_expr(&a.value, out),
            py::Stmt::AnnAssign(a) => {
                if let Some(v) = &a.value {
                    collect_direct_callees_in_expr(v, out);
                }
            }
            py::Stmt::AugAssign(a) => collect_direct_callees_in_expr(&a.value, out),
            py::Stmt::Assert(a) => collect_direct_callees_in_expr(&a.test, out),
            py::Stmt::Expr(e) => collect_direct_callees_in_expr(&e.value, out),
            py::Stmt::If(i) => {
                collect_direct_callees_in_expr(&i.test, out);
                collect_direct_callees_in_stmts(&i.body, out);
                for c in &i.elif_else_clauses {
                    if let Some(t) = &c.test {
                        collect_direct_callees_in_expr(t, out);
                    }
                    collect_direct_callees_in_stmts(&c.body, out);
                }
            }
            py::Stmt::Match(m) => {
                collect_direct_callees_in_expr(&m.subject, out);
                for c in &m.cases {
                    if let Some(g) = &c.guard {
                        collect_direct_callees_in_expr(g, out);
                    }
                    collect_direct_callees_in_stmts(&c.body, out);
                }
            }
            py::Stmt::For(f) => {
                collect_direct_callees_in_expr(&f.iter, out);
                collect_direct_callees_in_stmts(&f.body, out);
            }
            py::Stmt::While(w) => {
                collect_direct_callees_in_expr(&w.test, out);
                collect_direct_callees_in_stmts(&w.body, out);
            }
            py::Stmt::Raise(r) => {
                if let Some(exc) = &r.exc {
                    collect_direct_callees_in_expr(exc, out);
                }
            }
            py::Stmt::Try(t) => {
                collect_direct_callees_in_stmts(&t.body, out);
                for h in &t.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    collect_direct_callees_in_stmts(&eh.body, out);
                }
                collect_direct_callees_in_stmts(&t.orelse, out);
                collect_direct_callees_in_stmts(&t.finalbody, out);
            }
            _ => {}
        }
    }
}

pub(super) fn collect_direct_callees_in_expr(expr: &py::Expr, out: &mut Vec<String>) {
    match expr {
        py::Expr::Call(c) => {
            if let py::Expr::Name(n) = c.func.as_ref() {
                let s = n.id.as_str().to_string();
                if !out.contains(&s) {
                    out.push(s);
                }
            } else {
                collect_direct_callees_in_expr(&c.func, out);
            }
            for a in &c.arguments.args {
                collect_direct_callees_in_expr(a, out);
            }
            for kw in &c.arguments.keywords {
                collect_direct_callees_in_expr(&kw.value, out);
            }
        }
        py::Expr::BoolOp(b) => {
            for v in &b.values {
                collect_direct_callees_in_expr(v, out);
            }
        }
        py::Expr::BinOp(b) => {
            collect_direct_callees_in_expr(&b.left, out);
            collect_direct_callees_in_expr(&b.right, out);
        }
        py::Expr::Named(n) => collect_direct_callees_in_expr(&n.value, out),
        py::Expr::UnaryOp(u) => collect_direct_callees_in_expr(&u.operand, out),
        py::Expr::If(i) => {
            collect_direct_callees_in_expr(&i.test, out);
            collect_direct_callees_in_expr(&i.body, out);
            collect_direct_callees_in_expr(&i.orelse, out);
        }
        py::Expr::Compare(c) => {
            for op in &c.operands {
                collect_direct_callees_in_expr(op, out);
            }
        }
        py::Expr::Attribute(a) => collect_direct_callees_in_expr(&a.value, out),
        py::Expr::Subscript(s) => {
            collect_direct_callees_in_expr(&s.value, out);
            collect_direct_callees_in_expr(&s.slice, out);
        }
        py::Expr::Tuple(t) => {
            for e in &t.elts {
                collect_direct_callees_in_expr(e, out);
            }
        }
        py::Expr::List(l) => {
            for e in &l.elts {
                collect_direct_callees_in_expr(e, out);
            }
        }
        py::Expr::Set(s) => {
            for e in &s.elts {
                collect_direct_callees_in_expr(e, out);
            }
        }
        py::Expr::Generator(g) => {
            collect_direct_callees_in_expr(&g.elt, out);
            for comp in &g.generators {
                collect_direct_callees_in_expr(&comp.iter, out);
                for i in &comp.ifs {
                    collect_direct_callees_in_expr(i, out);
                }
            }
        }
        py::Expr::SetComp(sc) => {
            collect_direct_callees_in_expr(&sc.elt, out);
            for comp in &sc.generators {
                collect_direct_callees_in_expr(&comp.iter, out);
                for i in &comp.ifs {
                    collect_direct_callees_in_expr(i, out);
                }
            }
        }
        py::Expr::ListComp(lc) => {
            collect_direct_callees_in_expr(&lc.elt, out);
            for comp in &lc.generators {
                collect_direct_callees_in_expr(&comp.iter, out);
                for i in &comp.ifs {
                    collect_direct_callees_in_expr(i, out);
                }
            }
        }
        py::Expr::Dict(d) => {
            for item in &d.items {
                if let Some(k) = &item.key {
                    collect_direct_callees_in_expr(k, out);
                }
                collect_direct_callees_in_expr(&item.value, out);
            }
        }
        py::Expr::FString(fs) => {
            for part in fs.value.iter() {
                if let py::FStringPartRef::FString(fstr) = part {
                    for elem in &fstr.elements {
                        if let py::InterpolatedStringElement::Interpolation(interp) = elem {
                            collect_direct_callees_in_expr(&interp.expression, out);
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

pub(super) fn stmts_use_unsupported_runtime(
    stmts: &[py::Stmt],
    module_imports: &HashMap<String, String>,
) -> bool {
    for stmt in stmts {
        match stmt {
            py::Stmt::Return(r) => {
                if let Some(v) = &r.value
                    && expr_uses_unsupported_runtime(v, module_imports)
                {
                    return true;
                }
            }
            py::Stmt::Assign(a) => {
                if expr_uses_unsupported_runtime(&a.value, module_imports) {
                    return true;
                }
            }
            py::Stmt::AnnAssign(a) => {
                if let Some(v) = &a.value
                    && expr_uses_unsupported_runtime(v, module_imports)
                {
                    return true;
                }
            }
            py::Stmt::Expr(e) => {
                if expr_uses_unsupported_runtime(&e.value, module_imports) {
                    return true;
                }
            }
            py::Stmt::If(i)
                if expr_uses_unsupported_runtime(&i.test, module_imports)
                    || stmts_use_unsupported_runtime(&i.body, module_imports)
                    || i.elif_else_clauses
                        .iter()
                        .any(|c| stmts_use_unsupported_runtime(&c.body, module_imports)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(super) fn expr_uses_unsupported_runtime(
    expr: &py::Expr,
    module_imports: &HashMap<String, String>,
) -> bool {
    match expr {
        py::Expr::FString(_) | py::Expr::Lambda(_) => true,
        py::Expr::Call(c) => {
            if let py::Expr::Attribute(a) = c.func.as_ref()
                && let py::Expr::Name(m) = a.value.as_ref()
                && let Some(real_mod) = module_imports.get(m.id.as_str())
                && (matches!(real_mod.as_str(), "json" | "hashlib" | "base64" | "re")
                    || (real_mod.as_str() == "uuid"
                        && !matches!(
                            a.attr.as_str(),
                            "uuid5"
                                | "UUID"
                                | "NAMESPACE_URL"
                                | "NAMESPACE_DNS"
                                | "NAMESPACE_OID"
                                | "NAMESPACE_X500"
                        )))
            {
                return true;
            }
            if let py::Expr::Name(n) = c.func.as_ref()
                && matches!(n.id.as_str(), "asdict" | "uuid4")
            {
                return true;
            }
            expr_uses_unsupported_runtime(&c.func, module_imports)
                || c.arguments
                    .args
                    .iter()
                    .any(|a| expr_uses_unsupported_runtime(a, module_imports))
                || c.arguments
                    .keywords
                    .iter()
                    .any(|kw| expr_uses_unsupported_runtime(&kw.value, module_imports))
        }
        py::Expr::Attribute(a) => expr_uses_unsupported_runtime(&a.value, module_imports),
        py::Expr::Subscript(s) => {
            expr_uses_unsupported_runtime(&s.value, module_imports)
                || expr_uses_unsupported_runtime(&s.slice, module_imports)
        }
        py::Expr::BinOp(b) => {
            expr_uses_unsupported_runtime(&b.left, module_imports)
                || expr_uses_unsupported_runtime(&b.right, module_imports)
        }
        py::Expr::BoolOp(b) => b
            .values
            .iter()
            .any(|v| expr_uses_unsupported_runtime(v, module_imports)),
        py::Expr::If(i) => {
            expr_uses_unsupported_runtime(&i.test, module_imports)
                || expr_uses_unsupported_runtime(&i.body, module_imports)
                || expr_uses_unsupported_runtime(&i.orelse, module_imports)
        }
        _ => false,
    }
}

pub(super) fn has_conflicting_dataclass_fields(
    members: &[Type],
    meta: &HashMap<String, DataclassMeta>,
) -> bool {
    let mut seen: HashMap<String, Type> = HashMap::new();
    for m in members {
        if let Type::Dataclass(name) = m
            && let Some(dc) = meta.get(name)
        {
            for f in &dc.fields {
                if let Some(prev) = seen.get(&f.name) {
                    if prev != &f.ty {
                        return true;
                    }
                } else {
                    seen.insert(f.name.clone(), f.ty.clone());
                }
            }
        }
    }
    false
}

pub(super) fn unify_optional_types(a: &Type, b: &Type) -> Option<Type> {
    if a == b {
        return Some(a.clone());
    }
    match (a, b) {
        (Type::NoneOnly, Type::Option(inner)) | (Type::Option(inner), Type::NoneOnly) => {
            Some(Type::Option(inner.clone()))
        }
        (Type::NoneOnly, other) | (other, Type::NoneOnly) => {
            Some(Type::Option(Box::new(other.clone())))
        }
        (Type::Option(inner), other) | (other, Type::Option(inner)) if inner.as_ref() == other => {
            Some(Type::Option(inner.clone()))
        }
        (Type::Int, Type::Real) | (Type::Real, Type::Int) => Some(Type::Real),
        _ => None,
    }
}

pub(super) fn is_pure_map_diff_body(stmts: &[&py::Stmt]) -> bool {
    if stmts.len() != 3 {
        return false;
    }
    let res_name = match stmts[0] {
        py::Stmt::Assign(a)
            if a.targets.len() == 1
                && matches!(a.value.as_ref(), py::Expr::Dict(d) if d.items.is_empty()) =>
        {
            let py::Expr::Name(n) = &a.targets[0] else {
                return false;
            };
            n.id.as_str()
        }
        py::Stmt::AnnAssign(a) if matches!(a.value.as_deref(), Some(py::Expr::Dict(d)) if d.items.is_empty()) =>
        {
            let py::Expr::Name(n) = a.target.as_ref() else {
                return false;
            };
            n.id.as_str()
        }
        _ => return false,
    };

    let py::Stmt::For(for_stmt) = stmts[1] else {
        return false;
    };
    if !for_stmt.orelse.is_empty() || for_stmt.body.is_empty() {
        return false;
    }
    let py::Expr::Tuple(target_tup) = for_stmt.target.as_ref() else {
        return false;
    };
    if target_tup.elts.len() != 2 {
        return false;
    }
    let (py::Expr::Name(k_name), py::Expr::Name(_)) = (&target_tup.elts[0], &target_tup.elts[1])
    else {
        return false;
    };
    let py::Expr::Call(iter_call) = for_stmt.iter.as_ref() else {
        return false;
    };
    if !iter_call.arguments.args.is_empty() || !iter_call.arguments.keywords.is_empty() {
        return false;
    }
    let py::Expr::Attribute(iter_attr) = iter_call.func.as_ref() else {
        return false;
    };
    if iter_attr.attr.as_str() != "items" {
        return false;
    }

    let body_len = for_stmt.body.len();
    for stmt in &for_stmt.body[..body_len - 1] {
        let py::Stmt::Assign(a) = stmt else {
            return false;
        };
        if a.targets.len() != 1 || !matches!(a.targets[0], py::Expr::Name(_)) {
            return false;
        }
    }
    let py::Stmt::If(if_stmt) = &for_stmt.body[body_len - 1] else {
        return false;
    };
    if !if_stmt.elif_else_clauses.is_empty() || if_stmt.body.len() != 1 {
        return false;
    }
    let py::Stmt::Assign(set_assign) = &if_stmt.body[0] else {
        return false;
    };
    if set_assign.targets.len() != 1 {
        return false;
    }
    let py::Expr::Subscript(sub) = &set_assign.targets[0] else {
        return false;
    };
    let matches_target = matches!(sub.value.as_ref(), py::Expr::Name(n) if n.id.as_str() == res_name)
        && matches!(sub.slice.as_ref(), py::Expr::Name(n) if n.id.as_str() == k_name.id.as_str());
    if !matches_target {
        return false;
    }

    matches!(
        stmts[2],
        py::Stmt::Return(r) if matches!(r.value.as_deref(), Some(py::Expr::Name(n)) if n.id.as_str() == res_name)
    )
}

pub(super) fn extract_spec_identifiers(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        // Skip line comments `// ...`
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Skip string literals `"..."`
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            // Ignore field/member accesses like `d.email_draft.sent_form.Some?` (preceded by a single `.`),
            // while still capturing slice endpoints like `xs[..MAX_ITEMS]` (preceded by `..`).
            let preceded_by_single_dot =
                i > 0 && bytes[i - 1] == b'.' && !(i >= 2 && bytes[i - 2] == b'.');
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if !preceded_by_single_dot {
                let ident = &text[start..i];
                if !out.iter().any(|x| x == ident) {
                    out.push(ident.to_string());
                }
            }
            continue;
        }
        i += 1;
    }
    out
}

/// Rewrite standalone identifier tokens matching `from` (not preceded by a single `.`,
/// and outside `//` comments and `"..."` strings) to `to`.
pub(super) fn rewrite_ident_in_spec(text: &str, from: &str, to: &str) -> String {
    if from == to || !text.contains(from) {
        return text.to_string();
    }
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len + 8);
    let mut i = 0;
    while i < len {
        // Preserve `// ...` comments verbatim.
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            let start = i;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&text[start..i]);
            continue;
        }
        // Preserve `"..."` string literals verbatim.
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&text[start..i]);
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let preceded_by_single_dot =
                i > 0 && bytes[i - 1] == b'.' && !(i >= 2 && bytes[i - 2] == b'.');
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &text[start..i];
            if !preceded_by_single_dot && ident == from {
                out.push_str(to);
            } else {
                out.push_str(ident);
            }
            continue;
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Return `true` iff `stmts` contains no inherently impure/non-functional Python constructs
/// (`yield`, `yield from`, `await`, `global`, `nonlocal`, `with`, `del`).
pub(super) fn stmts_are_pure_python_candidate(stmts: &[py::Stmt]) -> bool {
    for stmt in stmts {
        match stmt {
            // Imported assertion-bearing helpers must not fall back to axioms.
            py::Stmt::Assert(_)
            | py::Stmt::Global(_)
            | py::Stmt::Nonlocal(_)
            | py::Stmt::With(_)
            | py::Stmt::Delete(_) => return false,
            py::Stmt::Return(r) => {
                if r.value
                    .as_deref()
                    .is_some_and(|v| !expr_is_pure_python_candidate(v))
                {
                    return false;
                }
            }
            py::Stmt::Assign(a) => {
                if !expr_is_pure_python_candidate(&a.value) {
                    return false;
                }
            }
            py::Stmt::AnnAssign(a) => {
                if a.value
                    .as_deref()
                    .is_some_and(|v| !expr_is_pure_python_candidate(v))
                {
                    return false;
                }
            }
            py::Stmt::AugAssign(a) => {
                if !expr_is_pure_python_candidate(&a.value) {
                    return false;
                }
            }
            py::Stmt::Expr(e) => {
                if !expr_is_pure_python_candidate(&e.value) {
                    return false;
                }
            }
            py::Stmt::If(i) => {
                if !expr_is_pure_python_candidate(&i.test)
                    || !stmts_are_pure_python_candidate(&i.body)
                    || i.elif_else_clauses.iter().any(|c| {
                        c.test
                            .as_ref()
                            .is_some_and(|t| !expr_is_pure_python_candidate(t))
                            || !stmts_are_pure_python_candidate(&c.body)
                    })
                {
                    return false;
                }
            }
            py::Stmt::Match(m) => {
                if !expr_is_pure_python_candidate(&m.subject)
                    || m.cases.iter().any(|c| {
                        c.guard
                            .as_deref()
                            .is_some_and(|g| !expr_is_pure_python_candidate(g))
                            || !stmts_are_pure_python_candidate(&c.body)
                    })
                {
                    return false;
                }
            }
            py::Stmt::For(f) => {
                if f.is_async
                    || !expr_is_pure_python_candidate(&f.iter)
                    || !stmts_are_pure_python_candidate(&f.body)
                    || !stmts_are_pure_python_candidate(&f.orelse)
                {
                    return false;
                }
            }
            py::Stmt::While(w) => {
                if !expr_is_pure_python_candidate(&w.test)
                    || !stmts_are_pure_python_candidate(&w.body)
                    || !stmts_are_pure_python_candidate(&w.orelse)
                {
                    return false;
                }
            }
            py::Stmt::Try(t) => {
                if !stmts_are_pure_python_candidate(&t.body)
                    || t.handlers.iter().any(|h| {
                        let py::ExceptHandler::ExceptHandler(eh) = h;
                        !stmts_are_pure_python_candidate(&eh.body)
                    })
                    || !stmts_are_pure_python_candidate(&t.orelse)
                    || !stmts_are_pure_python_candidate(&t.finalbody)
                {
                    return false;
                }
            }
            py::Stmt::FunctionDef(f) if f.is_async || !stmts_are_pure_python_candidate(&f.body) => {
                return false;
            }
            _ => {}
        }
    }
    true
}

fn expr_is_pure_python_candidate(expr: &py::Expr) -> bool {
    match expr {
        py::Expr::Yield(_) | py::Expr::YieldFrom(_) | py::Expr::Await(_) => false,
        py::Expr::Call(c) => {
            expr_is_pure_python_candidate(&c.func)
                && c.arguments.args.iter().all(expr_is_pure_python_candidate)
                && c.arguments
                    .keywords
                    .iter()
                    .all(|kw| expr_is_pure_python_candidate(&kw.value))
        }
        py::Expr::BoolOp(b) => b.values.iter().all(expr_is_pure_python_candidate),
        py::Expr::BinOp(b) => {
            expr_is_pure_python_candidate(&b.left) && expr_is_pure_python_candidate(&b.right)
        }
        py::Expr::UnaryOp(u) => expr_is_pure_python_candidate(&u.operand),
        py::Expr::If(i) => {
            expr_is_pure_python_candidate(&i.test)
                && expr_is_pure_python_candidate(&i.body)
                && expr_is_pure_python_candidate(&i.orelse)
        }
        py::Expr::Compare(c) => c.operands.iter().all(expr_is_pure_python_candidate),
        py::Expr::Attribute(a) => expr_is_pure_python_candidate(&a.value),
        py::Expr::Subscript(s) => {
            expr_is_pure_python_candidate(&s.value) && expr_is_pure_python_candidate(&s.slice)
        }
        py::Expr::Tuple(t) => t.elts.iter().all(expr_is_pure_python_candidate),
        py::Expr::List(l) => l.elts.iter().all(expr_is_pure_python_candidate),
        py::Expr::Set(s) => s.elts.iter().all(expr_is_pure_python_candidate),
        py::Expr::Dict(d) => d.items.iter().all(|it| {
            it.key.as_ref().is_none_or(expr_is_pure_python_candidate)
                && expr_is_pure_python_candidate(&it.value)
        }),
        py::Expr::Generator(g) => {
            expr_is_pure_python_candidate(&g.elt)
                && g.generators.iter().all(|c| {
                    !c.is_async
                        && expr_is_pure_python_candidate(&c.iter)
                        && c.ifs.iter().all(expr_is_pure_python_candidate)
                })
        }
        py::Expr::ListComp(g) => {
            expr_is_pure_python_candidate(&g.elt)
                && g.generators.iter().all(|c| {
                    !c.is_async
                        && expr_is_pure_python_candidate(&c.iter)
                        && c.ifs.iter().all(expr_is_pure_python_candidate)
                })
        }
        py::Expr::SetComp(g) => {
            expr_is_pure_python_candidate(&g.elt)
                && g.generators.iter().all(|c| {
                    !c.is_async
                        && expr_is_pure_python_candidate(&c.iter)
                        && c.ifs.iter().all(expr_is_pure_python_candidate)
                })
        }
        py::Expr::DictComp(g) => {
            g.key.as_deref().is_none_or(expr_is_pure_python_candidate)
                && expr_is_pure_python_candidate(&g.value)
                && g.generators.iter().all(|c| {
                    !c.is_async
                        && expr_is_pure_python_candidate(&c.iter)
                        && c.ifs.iter().all(expr_is_pure_python_candidate)
                })
        }
        py::Expr::Lambda(l) => expr_is_pure_python_candidate(&l.body),
        py::Expr::Named(n) => expr_is_pure_python_candidate(&n.value),
        py::Expr::Starred(s) => expr_is_pure_python_candidate(&s.value),
        py::Expr::FString(fs) => fs.value.iter().all(|part| {
            if let py::FStringPartRef::FString(fstr) = part {
                fstr.elements.iter().all(|elem| {
                    if let py::InterpolatedStringElement::Interpolation(interp) = elem {
                        expr_is_pure_python_candidate(&interp.expression)
                    } else {
                        true
                    }
                })
            } else {
                true
            }
        }),
        _ => true,
    }
}

pub(super) fn stmts_use_unsupported_stdlib(
    stmts: &[py::Stmt],
    module_imports: &HashMap<String, String>,
    from_imports: &HashMap<String, ImportTarget>,
) -> bool {
    for stmt in stmts {
        match stmt {
            py::Stmt::Return(r) => {
                if let Some(v) = &r.value
                    && expr_uses_unsupported_stdlib(v, module_imports, from_imports)
                {
                    return true;
                }
            }
            py::Stmt::Assign(a) => {
                if expr_uses_unsupported_stdlib(&a.value, module_imports, from_imports) {
                    return true;
                }
            }
            py::Stmt::AnnAssign(a) => {
                if let Some(v) = &a.value
                    && expr_uses_unsupported_stdlib(v, module_imports, from_imports)
                {
                    return true;
                }
            }
            py::Stmt::AugAssign(a) => {
                if expr_uses_unsupported_stdlib(&a.value, module_imports, from_imports) {
                    return true;
                }
            }
            py::Stmt::Expr(e) => {
                if expr_uses_unsupported_stdlib(&e.value, module_imports, from_imports) {
                    return true;
                }
            }
            py::Stmt::If(i) => {
                if expr_uses_unsupported_stdlib(&i.test, module_imports, from_imports)
                    || stmts_use_unsupported_stdlib(&i.body, module_imports, from_imports)
                    || i.elif_else_clauses.iter().any(|c| {
                        c.test.as_ref().is_some_and(|t| {
                            expr_uses_unsupported_stdlib(t, module_imports, from_imports)
                        }) || stmts_use_unsupported_stdlib(&c.body, module_imports, from_imports)
                    })
                {
                    return true;
                }
            }
            py::Stmt::For(f) => {
                if expr_uses_unsupported_stdlib(&f.iter, module_imports, from_imports)
                    || stmts_use_unsupported_stdlib(&f.body, module_imports, from_imports)
                {
                    return true;
                }
            }
            py::Stmt::While(w) => {
                if expr_uses_unsupported_stdlib(&w.test, module_imports, from_imports)
                    || stmts_use_unsupported_stdlib(&w.body, module_imports, from_imports)
                {
                    return true;
                }
            }
            py::Stmt::Try(t)
                if stmts_use_unsupported_stdlib(&t.body, module_imports, from_imports)
                    || t.handlers.iter().any(|h| {
                        let py::ExceptHandler::ExceptHandler(eh) = h;
                        stmts_use_unsupported_stdlib(&eh.body, module_imports, from_imports)
                    }) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(super) fn is_unsupported_stdlib_mod(mod_name: &str) -> bool {
    let root = mod_name.split('.').next().unwrap_or(mod_name);
    matches!(
        root,
        "re" | "hashlib" | "json" | "base64" | "html" | "markdown_it"
    ) || mod_name.starts_with("email.parser")
        || mod_name.starts_with("email.policy")
        || mod_name.starts_with("email.utils")
}

pub(super) fn expr_uses_unsupported_stdlib(
    expr: &py::Expr,
    module_imports: &HashMap<String, String>,
    from_imports: &HashMap<String, ImportTarget>,
) -> bool {
    match expr {
        py::Expr::Call(c) => {
            if let py::Expr::Attribute(a) = c.func.as_ref() {
                if matches!(
                    a.attr.as_str(),
                    "strftime"
                        | "partition"
                        | "rstrip"
                        | "lstrip"
                        | "match"
                        | "fullmatch"
                        | "search"
                        | "sub"
                        | "findall"
                        | "parsebytes"
                        | "render"
                        | "hexdigest"
                        | "digest"
                        | "encode"
                        | "decode"
                ) {
                    return true;
                }
                if let py::Expr::Name(m) = a.value.as_ref()
                    && let Some(real_mod) = module_imports.get(m.id.as_str())
                    && (is_unsupported_stdlib_mod(real_mod)
                        || (real_mod == "uuid"
                            && !matches!(
                                a.attr.as_str(),
                                "uuid5"
                                    | "UUID"
                                    | "NAMESPACE_URL"
                                    | "NAMESPACE_DNS"
                                    | "NAMESPACE_OID"
                                    | "NAMESPACE_X500"
                            )))
                {
                    return true;
                }
            }
            if let py::Expr::Name(n) = c.func.as_ref() {
                if matches!(
                    n.id.as_str(),
                    "asdict" | "uuid4" | "sha256" | "BytesHeaderParser" | "MarkdownIt"
                ) {
                    return true;
                }
                if let Some(imp) = from_imports.get(n.id.as_str())
                    && is_unsupported_stdlib_mod(&imp.module)
                {
                    return true;
                }
            }
            expr_uses_unsupported_stdlib(&c.func, module_imports, from_imports)
                || c.arguments
                    .args
                    .iter()
                    .any(|a| expr_uses_unsupported_stdlib(a, module_imports, from_imports))
                || c.arguments
                    .keywords
                    .iter()
                    .any(|kw| expr_uses_unsupported_stdlib(&kw.value, module_imports, from_imports))
        }
        py::Expr::Attribute(a) => {
            expr_uses_unsupported_stdlib(&a.value, module_imports, from_imports)
        }
        py::Expr::Subscript(s) => {
            expr_uses_unsupported_stdlib(&s.value, module_imports, from_imports)
                || expr_uses_unsupported_stdlib(&s.slice, module_imports, from_imports)
        }
        py::Expr::BinOp(b) => {
            expr_uses_unsupported_stdlib(&b.left, module_imports, from_imports)
                || expr_uses_unsupported_stdlib(&b.right, module_imports, from_imports)
        }
        py::Expr::BoolOp(b) => b
            .values
            .iter()
            .any(|v| expr_uses_unsupported_stdlib(v, module_imports, from_imports)),
        py::Expr::UnaryOp(u) => {
            expr_uses_unsupported_stdlib(&u.operand, module_imports, from_imports)
        }
        py::Expr::Compare(c) => c
            .operands
            .iter()
            .any(|o| expr_uses_unsupported_stdlib(o, module_imports, from_imports)),
        py::Expr::If(i) => {
            expr_uses_unsupported_stdlib(&i.test, module_imports, from_imports)
                || expr_uses_unsupported_stdlib(&i.body, module_imports, from_imports)
                || expr_uses_unsupported_stdlib(&i.orelse, module_imports, from_imports)
        }
        py::Expr::Tuple(t) => t
            .elts
            .iter()
            .any(|e| expr_uses_unsupported_stdlib(e, module_imports, from_imports)),
        py::Expr::List(l) => l
            .elts
            .iter()
            .any(|e| expr_uses_unsupported_stdlib(e, module_imports, from_imports)),
        py::Expr::FString(fs) => fs.value.iter().any(|part| {
            if let py::FStringPartRef::FString(fstr) = part {
                fstr.elements.iter().any(|elem| {
                    if let py::InterpolatedStringElement::Interpolation(interp) = elem {
                        expr_uses_unsupported_stdlib(
                            &interp.expression,
                            module_imports,
                            from_imports,
                        )
                    } else {
                        false
                    }
                })
            } else {
                false
            }
        }),
        _ => false,
    }
}

pub(super) fn wrap_stmts_located(out: &mut [Stmt], start_len: usize, loc: &SourceLoc) {
    for stmt in &mut out[start_len..] {
        if !matches!(stmt, Stmt::Located(_, _)) {
            let owned = std::mem::replace(stmt, Stmt::Break);
            *stmt = Stmt::Located(loc.clone(), Box::new(owned));
        }
    }
}

/// Extract method/property names appearing as `.ident(` inside `#@` spec text
/// (skipping string literals and `//` comments) so `@property`/method references
/// in specs keep their Dafny member functions alive even if removed from Python bodies.
pub(super) fn extract_spec_dot_calls(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < len {
        let b = bytes[i];
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if b == b'.' && i + 1 < len && (bytes[i + 1].is_ascii_alphabetic() || bytes[i + 1] == b'_')
        {
            i += 1;
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &text[start..i];
            let mut j = i;
            while j < len && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < len && bytes[j] == b'(' {
                out.push(ident.to_string());
                if let Some(rest) = ident.strip_prefix("py_") {
                    out.push(format!("_{rest}"));
                }
                if let Some(stripped) = ident.strip_suffix('_') {
                    out.push(stripped.to_string());
                }
            }
            continue;
        }
        i += 1;
    }
    out
}

pub(super) fn collect_unconstrained_class_patterns(
    pattern: &py::Pattern,
    out: &mut HashSet<String>,
) {
    match pattern {
        py::Pattern::MatchClass(mc) => {
            if let py::Expr::Name(cls) = mc.cls.as_ref() {
                let all_wild_or_bind = mc.arguments.patterns.iter().all(is_wildcard_pattern)
                    && mc
                        .arguments
                        .keywords
                        .iter()
                        .all(|kw| is_wildcard_pattern(&kw.pattern));
                if all_wild_or_bind {
                    out.insert(sanitize_ident(cls.id.as_str()));
                }
            }
        }
        py::Pattern::MatchOr(mo) => {
            for sub in &mo.patterns {
                collect_unconstrained_class_patterns(sub, out);
            }
        }
        py::Pattern::MatchAs(ma) => {
            if let Some(inner) = ma.pattern.as_deref() {
                collect_unconstrained_class_patterns(inner, out);
            }
        }
        _ => {}
    }
}

pub(super) fn extract_attr_chain(expr: &py::Expr) -> Option<Vec<String>> {
    match expr {
        py::Expr::Name(n) => Some(vec![n.id.as_str().to_string()]),
        py::Expr::Attribute(a) => {
            let mut chain = extract_attr_chain(&a.value)?;
            chain.push(a.attr.as_str().to_string());
            Some(chain)
        }
        _ => None,
    }
}

pub(super) fn collect_attr_calls_in_stmts(
    stmts: &[py::Stmt],
    out: &mut Vec<(Vec<String>, String)>,
) {
    for stmt in stmts {
        match stmt {
            py::Stmt::Return(r) => {
                if let Some(v) = r.value.as_deref() {
                    collect_attr_calls_in_expr(v, out);
                }
            }
            py::Stmt::Assign(a) => collect_attr_calls_in_expr(&a.value, out),
            py::Stmt::AnnAssign(a) => {
                if let Some(v) = a.value.as_deref() {
                    collect_attr_calls_in_expr(v, out);
                }
            }
            py::Stmt::AugAssign(a) => collect_attr_calls_in_expr(&a.value, out),
            py::Stmt::Assert(a) => collect_attr_calls_in_expr(&a.test, out),
            py::Stmt::Expr(e) => collect_attr_calls_in_expr(&e.value, out),
            py::Stmt::If(i) => {
                collect_attr_calls_in_expr(&i.test, out);
                collect_attr_calls_in_stmts(&i.body, out);
                for c in &i.elif_else_clauses {
                    if let Some(t) = c.test.as_ref() {
                        collect_attr_calls_in_expr(t, out);
                    }
                    collect_attr_calls_in_stmts(&c.body, out);
                }
            }
            py::Stmt::Match(m) => {
                collect_attr_calls_in_expr(&m.subject, out);
                for case in &m.cases {
                    if let Some(g) = case.guard.as_deref() {
                        collect_attr_calls_in_expr(g, out);
                    }
                    collect_attr_calls_in_stmts(&case.body, out);
                }
            }
            py::Stmt::For(f) => {
                collect_attr_calls_in_expr(&f.iter, out);
                collect_attr_calls_in_stmts(&f.body, out);
            }
            py::Stmt::While(w) => {
                collect_attr_calls_in_expr(&w.test, out);
                collect_attr_calls_in_stmts(&w.body, out);
            }
            _ => {}
        }
    }
}

pub(super) fn collect_attr_calls_in_expr(expr: &py::Expr, out: &mut Vec<(Vec<String>, String)>) {
    match expr {
        py::Expr::Call(c) => {
            if let py::Expr::Attribute(a) = c.func.as_ref()
                && let Some(chain) = extract_attr_chain(&a.value)
            {
                out.push((chain, a.attr.as_str().to_string()));
            }
            collect_attr_calls_in_expr(&c.func, out);
            for arg in &c.arguments.args {
                collect_attr_calls_in_expr(arg, out);
            }
            for kw in &c.arguments.keywords {
                collect_attr_calls_in_expr(&kw.value, out);
            }
        }
        py::Expr::If(i) => {
            collect_attr_calls_in_expr(&i.test, out);
            collect_attr_calls_in_expr(&i.body, out);
            collect_attr_calls_in_expr(&i.orelse, out);
        }
        py::Expr::Named(n) => collect_attr_calls_in_expr(&n.value, out),
        py::Expr::UnaryOp(u) => collect_attr_calls_in_expr(&u.operand, out),
        py::Expr::BinOp(b) => {
            collect_attr_calls_in_expr(&b.left, out);
            collect_attr_calls_in_expr(&b.right, out);
        }
        py::Expr::BoolOp(b) => {
            for v in &b.values {
                collect_attr_calls_in_expr(v, out);
            }
        }
        py::Expr::Compare(c) => {
            for op in &c.operands {
                collect_attr_calls_in_expr(op, out);
            }
        }
        py::Expr::Subscript(s) => {
            collect_attr_calls_in_expr(&s.value, out);
            collect_attr_calls_in_expr(&s.slice, out);
        }
        py::Expr::Attribute(a) => collect_attr_calls_in_expr(&a.value, out),
        py::Expr::Starred(s) => collect_attr_calls_in_expr(&s.value, out),
        py::Expr::Tuple(t) => {
            for e in &t.elts {
                collect_attr_calls_in_expr(e, out);
            }
        }
        py::Expr::List(l) => {
            for e in &l.elts {
                collect_attr_calls_in_expr(e, out);
            }
        }
        py::Expr::Set(s) => {
            for e in &s.elts {
                collect_attr_calls_in_expr(e, out);
            }
        }
        py::Expr::Dict(d) => {
            for item in &d.items {
                if let Some(k) = &item.key {
                    collect_attr_calls_in_expr(k, out);
                }
                collect_attr_calls_in_expr(&item.value, out);
            }
        }
        py::Expr::Generator(g) => {
            collect_attr_calls_in_expr(&g.elt, out);
            for comp in &g.generators {
                collect_attr_calls_in_expr(&comp.iter, out);
                for ifc in &comp.ifs {
                    collect_attr_calls_in_expr(ifc, out);
                }
            }
        }
        py::Expr::ListComp(g) => {
            collect_attr_calls_in_expr(&g.elt, out);
            for comp in &g.generators {
                collect_attr_calls_in_expr(&comp.iter, out);
                for ifc in &comp.ifs {
                    collect_attr_calls_in_expr(ifc, out);
                }
            }
        }
        py::Expr::SetComp(g) => {
            collect_attr_calls_in_expr(&g.elt, out);
            for comp in &g.generators {
                collect_attr_calls_in_expr(&comp.iter, out);
                for ifc in &comp.ifs {
                    collect_attr_calls_in_expr(ifc, out);
                }
            }
        }
        py::Expr::DictComp(g) => {
            if let Some(k) = g.key.as_deref() {
                collect_attr_calls_in_expr(k, out);
            }
            collect_attr_calls_in_expr(&g.value, out);
            for comp in &g.generators {
                collect_attr_calls_in_expr(&comp.iter, out);
                for ifc in &comp.ifs {
                    collect_attr_calls_in_expr(ifc, out);
                }
            }
        }
        _ => {}
    }
}

/// Transfer unconditional character-index bounds to helper call sites.
/// The selected entry point keeps its original domain. A caller must prove
/// these bounds, for example from its preceding nonempty-word filter.
pub(super) fn require_helper_indices(f: &mut FunctionDecl) {
    fn minimum(expr: &Expr) -> Option<(&Expr, i64)> {
        let Expr::Call { callee, args } = expr else {
            return None;
        };
        if callee != "Py'CharAt" {
            return None;
        }
        let [s, index] = args.as_slice() else {
            return None;
        };
        let size = match index {
            Expr::IntLit(n) if *n >= 0 => n.checked_add(1)?,
            Expr::UnaryOp {
                op: UnaryOp::Neg,
                expr,
            } if let Expr::IntLit(n) = expr.as_ref()
                && *n > 0 =>
            {
                *n
            }
            _ => return None,
        };
        Some((s, size))
    }

    fn bound(e: &Expr, params: &[Param]) -> Option<String> {
        if let Some((Expr::Var(s), n)) = minimum(e)
            && params.iter().any(|p| p.name == *s && p.ty == Type::Str)
        {
            return Some(format!("|{s}| >= {n}"));
        }
        let Expr::SeqMap { idx_var, len, body } = e else {
            return None;
        };
        let Expr::Len(seq) = len.as_ref() else {
            return None;
        };
        let Expr::Var(xs) = seq.as_ref() else {
            return None;
        };
        let (Expr::Index { target, index }, n) = minimum(body)? else {
            return None;
        };
        if target != seq
            || !matches!(index.as_ref(),Expr::Var(i) if i==idx_var)
            || !params
                .iter()
                .any(|p| p.name == *xs && matches!(&p.ty, Type::Seq(t) if **t == Type::Str))
        {
            return None;
        }
        Some(format!(
            "forall {idx_var} :: 0 <= {idx_var} < |{xs}| ==> |{xs}[{idx_var}]| >= {n}"
        ))
    }
    let Some(FnBody::Expr(body)) = &f.body else {
        return;
    };
    let mut pending = vec![body];
    while let Some(e) = pending.pop() {
        match e {
            Expr::Let { var, val, body } => {
                pending.push(val);
                if !f.params.iter().any(|p| p.name == *var) {
                    pending.push(body);
                }
            }
            Expr::JoinStr { xs, .. } => pending.push(xs),
            _ => {
                if let Some(condition) = bound(e, &f.params)
                    && !f.requires.contains(&condition)
                {
                    f.requires.push(condition);
                    f.requires_locs.push(f.loc.clone());
                }
            }
        }
    }
}
