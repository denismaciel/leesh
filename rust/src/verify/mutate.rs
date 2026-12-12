//! IR-level specification mutation testing (`leesh verify mutate`).
//!
//! Generates targeted, type-safe IR mutations for each verified non-axiom callable
//! in a `ModuleIr`, re-emits Dafny, and runs `dafny verify` in parallel to identify
//! **surviving mutants** (mutations that still satisfy all specs/lemmas -> weak spec!).

use crate::verify::{
    apply_changed_filter, collect_verify_targets, compute_module_paths, default_verify_jobs,
    discover_src_roots, emit_dafny,
    ir::{BinOp, DataclassDecl, Expr, FnBody, FunctionDecl, ModuleIr, Stmt, Type, UnaryOp},
    lower, resolve_config_dafny, resolve_workspace_root, runner,
};
use crate::workspace;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const DEFAULT_MAX_MUTANTS: usize = 25;
const DEFAULT_MUTANT_TIMEOUT_SECS: u64 = 15;

#[derive(Debug, Clone)]
pub struct MutateOptions {
    pub python_tests: bool,
    pub functions: Vec<String>,
    pub paths: Vec<PathBuf>,
    pub root: Option<PathBuf>,
    pub dafny: Option<PathBuf>,
    pub jobs: Option<usize>,
    pub max_mutants: usize,
    pub timeout_seconds: Option<u64>,
    pub changed: Option<Option<String>>,
    pub fail_on_survivor: bool,
    pub auto_setup: bool,
}

impl Default for MutateOptions {
    fn default() -> Self {
        Self {
            python_tests: false,
            functions: Vec::new(),
            paths: Vec::new(),
            root: None,
            dafny: None,
            jobs: None,
            max_mutants: DEFAULT_MAX_MUTANTS,
            timeout_seconds: None,
            changed: None,
            fail_on_survivor: false,
            auto_setup: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutantStatus {
    Killed,
    Survived,
    TimedOut,
    Invalid,
}

#[derive(Debug, Clone)]
pub struct MutantSpec {
    pub callable: String,
    pub file: String,
    pub line: usize,
    pub description: String,
    pub mutated_ir: ModuleIr,
}

#[derive(Debug, Clone)]
pub struct MutantResult {
    pub callable: String,
    pub file: String,
    pub line: usize,
    pub description: String,
    pub status: MutantStatus,
}

#[derive(Debug, Clone)]
pub struct ModuleMutationSummary {
    pub source_rel_path: String,
    pub baseline_passed: bool,
    pub results: Vec<MutantResult>,
}

#[derive(Debug, Clone, Copy)]
enum CallableSlot {
    TopLevel(usize),
    DataclassMethod(usize, usize),
    EnumMethod(usize, usize),
}

fn get_fn(ir: &ModuleIr, slot: CallableSlot) -> &FunctionDecl {
    match slot {
        CallableSlot::TopLevel(i) => &ir.functions[i],
        CallableSlot::DataclassMethod(d, m) => &ir.dataclasses[d].methods[m],
        CallableSlot::EnumMethod(e, m) => &ir.enums[e].methods[m],
    }
}

fn get_fn_mut(ir: &mut ModuleIr, slot: CallableSlot) -> &mut FunctionDecl {
    match slot {
        CallableSlot::TopLevel(i) => &mut ir.functions[i],
        CallableSlot::DataclassMethod(d, m) => &mut ir.dataclasses[d].methods[m],
        CallableSlot::EnumMethod(e, m) => &mut ir.enums[e].methods[m],
    }
}

fn collect_target_callables(
    report: &lower::LowerReport,
    property: bool,
) -> Vec<(CallableSlot, String)> {
    let ir = &report.ir;
    let verified_set: BTreeSet<&str> = report
        .verified_callables
        .iter()
        .map(String::as_str)
        .collect();
    let mut with_ensures: Vec<(CallableSlot, String)> = Vec::new();
    let mut without_ensures: Vec<(CallableSlot, String)> = Vec::new();

    let mut consider = |slot: CallableSlot, qual_name: String, decl: &FunctionDecl| {
        if decl.assume_pure || decl.body.is_none() {
            return;
        }
        if !verified_set.contains(qual_name.as_str()) {
            return;
        }
        let in_target_file = decl
            .loc
            .as_ref()
            .is_some_and(|l| l.path == ir.source_rel_path);
        // Keep the property fixed. Exercise its transitive Python dependencies,
        // including imported code, but never mutate test assertions themselves.
        let excluded = if property {
            in_target_file && qual_name.starts_with("test_")
        } else {
            !in_target_file
        };
        if excluded {
            return;
        }
        if !decl.ensures.is_empty() {
            with_ensures.push((slot, qual_name));
        } else {
            without_ensures.push((slot, qual_name));
        }
    };

    for (i, f) in ir.functions.iter().enumerate() {
        consider(CallableSlot::TopLevel(i), f.name.clone(), f);
    }
    for (d, dc) in ir.dataclasses.iter().enumerate() {
        for (m, method) in dc.methods.iter().enumerate() {
            consider(
                CallableSlot::DataclassMethod(d, m),
                format!("{}.{}", dc.name, method.name),
                method,
            );
        }
    }
    for (e, en) in ir.enums.iter().enumerate() {
        for (m, method) in en.methods.iter().enumerate() {
            consider(
                CallableSlot::EnumMethod(e, m),
                format!("{}.{}", en.name, method.name),
                method,
            );
        }
    }

    with_ensures.extend(without_ensures);
    with_ensures
}

fn find_dataclass<'a>(ir: &'a ModuleIr, name: &str) -> Option<&'a DataclassDecl> {
    ir.dataclasses.iter().find(|dc| dc.name == name)
}

fn dataclass_needs_qualification(ir: &ModuleIr, name: &str) -> bool {
    ir.unions
        .iter()
        .any(|u| u.variants.iter().any(|v| v.ctor_name == name))
}

/// Build an empty/default field expression for constructing an empty dataclass mutant.
fn empty_field_expr(ty: &Type, ir: &ModuleIr, depth: usize) -> Option<(Expr, String)> {
    if depth > 4 {
        return None;
    }
    match ty {
        Type::Option(_) | Type::NoneOnly => Some((Expr::NoneLit, "None".to_string())),
        Type::Seq(_) => Some((Expr::SeqLit(Vec::new()), "[]".to_string())),
        Type::Set(_) => Some((Expr::SetLit(Vec::new()), "{}".to_string())),
        Type::Map(_, _) => Some((Expr::MapLit(Vec::new()), "map[]".to_string())),
        Type::Bool => Some((Expr::BoolLit(false), "false".to_string())),
        Type::Int => Some((Expr::IntLit(0), "0".to_string())),
        Type::Real => Some((Expr::RealLit("0.0".to_string()), "0.0".to_string())),
        Type::Str => Some((Expr::StrLit(String::new()), "\"\"".to_string())),
        Type::Unit => Some((Expr::UnitLit, "Unit".to_string())),
        Type::Tuple(elems) => {
            let mut exprs = Vec::with_capacity(elems.len());
            let mut labels = Vec::with_capacity(elems.len());
            for elem in elems {
                let (e, lbl) = empty_field_expr(elem, ir, depth + 1)?;
                exprs.push(e);
                labels.push(lbl);
            }
            Some((Expr::TupleLit(exprs), format!("({})", labels.join(", "))))
        }
        Type::Dataclass(name) => {
            let dc = find_dataclass(ir, name)?;
            let mut args = Vec::with_capacity(dc.fields.len());
            let mut labels = Vec::with_capacity(dc.fields.len());
            for field in &dc.fields {
                let (e, lbl) = if let Some(def) = &field.default {
                    (def.clone(), emit_dafny::format_expr_for_spec(def))
                } else {
                    empty_field_expr(&field.ty, ir, depth + 1)?
                };
                args.push(e);
                labels.push(lbl);
            }
            let qualified = dataclass_needs_qualification(ir, name);
            let label = if labels.is_empty() {
                format!("{name}()")
            } else {
                format!("{name}({})", labels.join(", "))
            };
            Some((
                Expr::DataclassCtor {
                    type_name: name.clone(),
                    qualified,
                    args,
                },
                label,
            ))
        }
        _ => None,
    }
}

/// Build Tier-1 return-empty and return-constant replacement bodies for `decl`.
fn generate_return_mutants(ir: &ModuleIr, slot: CallableSlot, callable: &str) -> Vec<MutantSpec> {
    let decl = get_fn(ir, slot);
    let Some(orig_body) = &decl.body else {
        return Vec::new();
    };
    let file = decl
        .loc
        .as_ref()
        .map(|l| l.path.clone())
        .unwrap_or_else(|| ir.source_rel_path.clone());
    let line = decl.loc.as_ref().map(|l| l.line).unwrap_or(1);

    let mut candidates: Vec<(FnBody, String)> = Vec::new();
    let wrap_return = |expr: Expr| -> FnBody {
        match orig_body {
            FnBody::Expr(_) => FnBody::Expr(expr),
            FnBody::Stmts(_) => FnBody::Stmts(vec![Stmt::Return(expr)]),
        }
    };

    match &decl.ret_ty {
        Type::Seq(_) => {
            candidates.push((
                wrap_return(Expr::SeqLit(Vec::new())),
                "replace body with empty sequence `[]`".to_string(),
            ));
        }
        Type::Set(_) => {
            candidates.push((
                wrap_return(Expr::SetLit(Vec::new())),
                "replace body with empty set `{}`".to_string(),
            ));
        }
        Type::Map(_, _) => {
            candidates.push((
                wrap_return(Expr::MapLit(Vec::new())),
                "replace body with empty map `map[]`".to_string(),
            ));
        }
        Type::Option(_) | Type::NoneOnly => {
            candidates.push((
                wrap_return(Expr::NoneLit),
                "replace body with `None`".to_string(),
            ));
        }
        Type::Bool => {
            candidates.push((
                wrap_return(Expr::BoolLit(true)),
                "replace body with constant `true`".to_string(),
            ));
            candidates.push((
                wrap_return(Expr::BoolLit(false)),
                "replace body with constant `false`".to_string(),
            ));
        }
        Type::Int => {
            candidates.push((
                wrap_return(Expr::IntLit(0)),
                "replace body with constant `0`".to_string(),
            ));
            let plus_one_body = match orig_body {
                FnBody::Expr(e) => Some(FnBody::Expr(Expr::Let {
                    var: "leesh_mut_res".to_string(),
                    val: Box::new(e.clone()),
                    body: Box::new(Expr::BinOp {
                        op: BinOp::Add,
                        left: Box::new(Expr::Var("leesh_mut_res".to_string())),
                        right: Box::new(Expr::IntLit(1)),
                    }),
                })),
                FnBody::Stmts(stmts) => {
                    let mut cloned = stmts.clone();
                    if offset_return_stmts_plus_one(&mut cloned) {
                        Some(FnBody::Stmts(cloned))
                    } else {
                        None
                    }
                }
            };
            if let Some(body) = plus_one_body {
                candidates.push((body, "offset return value by `+ 1`".to_string()));
            }
        }
        Type::Str => {
            candidates.push((
                wrap_return(Expr::StrLit(String::new())),
                "replace body with empty string `\"\"`".to_string(),
            ));
        }
        Type::Dataclass(name) => {
            if let Some(dc) = find_dataclass(ir, name) {
                let mut args = Vec::with_capacity(dc.fields.len());
                let mut labels = Vec::with_capacity(dc.fields.len());
                let mut ok = true;
                for field in &dc.fields {
                    if let Some((e, lbl)) = empty_field_expr(&field.ty, ir, 0) {
                        args.push(e);
                        labels.push(lbl);
                    } else if let Some(def) = &field.default {
                        args.push(def.clone());
                        labels.push(emit_dafny::format_expr_for_spec(def));
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    let qualified = dataclass_needs_qualification(ir, name);
                    let label = if labels.is_empty() {
                        format!("{name}()")
                    } else {
                        format!("{name}({})", labels.join(", "))
                    };
                    candidates.push((
                        wrap_return(Expr::DataclassCtor {
                            type_name: name.clone(),
                            qualified,
                            args,
                        }),
                        format!("replace body with empty `{label}`"),
                    ));
                }
            }
        }
        Type::Tuple(elems) => {
            let mut exprs = Vec::with_capacity(elems.len());
            let mut labels = Vec::with_capacity(elems.len());
            let mut ok = true;
            for elem in elems {
                if let Some((e, lbl)) = empty_field_expr(elem, ir, 0) {
                    exprs.push(e);
                    labels.push(lbl);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                candidates.push((
                    wrap_return(Expr::TupleLit(exprs)),
                    format!("replace body with empty tuple `({})`", labels.join(", ")),
                ));
            }
        }
        _ => {}
    }

    let mut out = Vec::new();
    for (new_body, description) in candidates {
        if &new_body == orig_body {
            continue;
        }
        let mut mutated_ir = ir.clone();
        get_fn_mut(&mut mutated_ir, slot).body = Some(new_body);
        out.push(MutantSpec {
            callable: callable.to_string(),
            file: file.clone(),
            line,
            description,
            mutated_ir,
        });
    }
    out
}

fn offset_return_stmts_plus_one(stmts: &mut [Stmt]) -> bool {
    let mut changed = false;
    for stmt in stmts {
        match stmt {
            Stmt::Return(expr) => {
                let orig = expr.clone();
                *expr = Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(orig),
                    right: Box::new(Expr::IntLit(1)),
                };
                changed = true;
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                changed |= offset_return_stmts_plus_one(then_body);
                changed |= offset_return_stmts_plus_one(else_body);
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    changed |= offset_return_stmts_plus_one(body);
                }
            }
            Stmt::While { body, .. } => {
                changed |= offset_return_stmts_plus_one(body);
            }
            Stmt::Located(_, inner) => {
                changed |= offset_return_stmts_plus_one(std::slice::from_mut(inner.as_mut()));
            }
            _ => {}
        }
    }
    changed
}

fn negate_bool_expr(expr: Expr) -> Expr {
    match expr {
        Expr::UnaryOp {
            op: UnaryOp::Not,
            expr: inner,
        } => *inner,
        Expr::BoolLit(b) => Expr::BoolLit(!b),
        other => Expr::UnaryOp {
            op: UnaryOp::Not,
            expr: Box::new(other),
        },
    }
}

fn flip_comparison(op: BinOp) -> Option<(BinOp, &'static str, &'static str)> {
    match op {
        BinOp::Lt => Some((BinOp::Le, "<", "<=")),
        BinOp::Le => Some((BinOp::Lt, "<=", "<")),
        BinOp::Gt => Some((BinOp::Ge, ">", ">=")),
        BinOp::Ge => Some((BinOp::Gt, ">=", ">")),
        BinOp::Eq => Some((BinOp::Ne, "==", "!=")),
        BinOp::Ne => Some((BinOp::Eq, "!=", "==")),
        _ => None,
    }
}

/// Generate single-point conditional branch flips (`if cond` -> `if !cond`) for `decl`.
fn generate_branch_flip_mutants(
    ir: &ModuleIr,
    slot: CallableSlot,
    callable: &str,
) -> Vec<MutantSpec> {
    let decl = get_fn(ir, slot);
    let Some(body) = &decl.body else {
        return Vec::new();
    };
    let default_file = decl
        .loc
        .as_ref()
        .map(|l| l.path.clone())
        .unwrap_or_else(|| ir.source_rel_path.clone());
    let default_line = decl.loc.as_ref().map(|l| l.line).unwrap_or(1);

    let mut sites: Vec<(String, usize)> = Vec::new();
    collect_if_sites_body(body, &default_file, default_line, &mut sites);

    let mut out = Vec::new();
    for (target_idx, (file, line)) in sites.into_iter().enumerate() {
        let mut mutated_ir = ir.clone();
        if let Some(m_body) = get_fn_mut(&mut mutated_ir, slot).body.as_mut() {
            let mut cursor = 0usize;
            if flip_nth_if_body(m_body, target_idx, &mut cursor) {
                out.push(MutantSpec {
                    callable: callable.to_string(),
                    file,
                    line,
                    description: "negate `if` condition (`if cond` -> `if !cond`)".to_string(),
                    mutated_ir,
                });
            }
        }
    }
    out
}

fn collect_if_sites_body(body: &FnBody, file: &str, line: usize, out: &mut Vec<(String, usize)>) {
    match body {
        FnBody::Expr(e) => collect_if_sites_expr(e, file, line, out),
        FnBody::Stmts(stmts) => collect_if_sites_stmts(stmts, file, line, out),
    }
}

fn collect_if_sites_stmts(stmts: &[Stmt], file: &str, line: usize, out: &mut Vec<(String, usize)>) {
    for stmt in stmts {
        match stmt {
            Stmt::Located(loc, inner) => {
                collect_if_sites_stmts(
                    std::slice::from_ref(inner.as_ref()),
                    &loc.path,
                    loc.line,
                    out,
                );
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                out.push((file.to_string(), line));
                collect_if_sites_expr(cond, file, line, out);
                collect_if_sites_stmts(then_body, file, line, out);
                collect_if_sites_stmts(else_body, file, line, out);
            }
            Stmt::VarDecl { val, .. }
            | Stmt::TupleUnpackDecl { val, .. }
            | Stmt::Assign { val, .. }
            | Stmt::Return(val) => {
                collect_if_sites_expr(val, file, line, out);
            }
            Stmt::MethodCallAssign { receiver, args, .. }
            | Stmt::MethodCallUnpack { receiver, args, .. }
            | Stmt::ReturnMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver {
                    collect_if_sites_expr(r, file, line, out);
                }
                for a in args {
                    collect_if_sites_expr(a, file, line, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_if_sites_expr(scrutinee, file, line, out);
                for (_, arm_stmts) in arms {
                    collect_if_sites_stmts(arm_stmts, file, line, out);
                }
            }
            Stmt::While { body, .. } => {
                collect_if_sites_stmts(body, file, line, out);
            }
            Stmt::VarDeclUninit { .. } | Stmt::Assert(_) | Stmt::Break => {}
        }
    }
}

fn collect_if_sites_expr(expr: &Expr, file: &str, line: usize, out: &mut Vec<(String, usize)>) {
    match expr {
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            out.push((file.to_string(), line));
            collect_if_sites_expr(cond, file, line, out);
            collect_if_sites_expr(then_br, file, line, out);
            collect_if_sites_expr(else_br, file, line, out);
        }
        Expr::Let { val, body, .. } => {
            collect_if_sites_expr(val, file, line, out);
            collect_if_sites_expr(body, file, line, out);
        }
        Expr::Match { scrutinee, arms } => {
            collect_if_sites_expr(scrutinee, file, line, out);
            for (_, arm) in arms {
                collect_if_sites_expr(arm, file, line, out);
            }
        }
        Expr::Assert { body, loc, .. } => {
            let (f, l) = loc
                .as_ref()
                .map(|s| (s.path.as_str(), s.line))
                .unwrap_or((file, line));
            collect_if_sites_expr(body, f, l, out);
        }
        Expr::BinOp { left, right, .. } => {
            collect_if_sites_expr(left, file, line, out);
            collect_if_sites_expr(right, file, line, out);
        }
        Expr::UnaryOp { expr: inner, .. }
        | Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner) => {
            collect_if_sites_expr(inner, file, line, out);
        }
        _ => {}
    }
}

fn flip_nth_if_body(body: &mut FnBody, target: usize, cursor: &mut usize) -> bool {
    match body {
        FnBody::Expr(e) => flip_nth_if_expr(e, target, cursor),
        FnBody::Stmts(stmts) => flip_nth_if_stmts(stmts, target, cursor),
    }
}

fn flip_nth_if_stmts(stmts: &mut [Stmt], target: usize, cursor: &mut usize) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::Located(_, inner) => {
                if flip_nth_if_stmts(std::slice::from_mut(inner.as_mut()), target, cursor) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                if *cursor == target {
                    let orig = cond.clone();
                    *cond = negate_bool_expr(orig);
                    return true;
                }
                *cursor += 1;
                if flip_nth_if_expr(cond, target, cursor)
                    || flip_nth_if_stmts(then_body, target, cursor)
                    || flip_nth_if_stmts(else_body, target, cursor)
                {
                    return true;
                }
            }
            Stmt::VarDecl { val, .. }
            | Stmt::TupleUnpackDecl { val, .. }
            | Stmt::Assign { val, .. }
            | Stmt::Return(val) => {
                if flip_nth_if_expr(val, target, cursor) {
                    return true;
                }
            }
            Stmt::MethodCallAssign { receiver, args, .. }
            | Stmt::MethodCallUnpack { receiver, args, .. }
            | Stmt::ReturnMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver
                    && flip_nth_if_expr(r, target, cursor)
                {
                    return true;
                }
                for a in args {
                    if flip_nth_if_expr(a, target, cursor) {
                        return true;
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                if flip_nth_if_expr(scrutinee, target, cursor) {
                    return true;
                }
                for (_, arm_stmts) in arms {
                    if flip_nth_if_stmts(arm_stmts, target, cursor) {
                        return true;
                    }
                }
            }
            Stmt::While { body, .. } => {
                if flip_nth_if_stmts(body, target, cursor) {
                    return true;
                }
            }
            Stmt::VarDeclUninit { .. } | Stmt::Assert(_) | Stmt::Break => {}
        }
    }
    false
}

fn flip_nth_if_expr(expr: &mut Expr, target: usize, cursor: &mut usize) -> bool {
    match expr {
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            if *cursor == target {
                let orig = cond.as_ref().clone();
                **cond = negate_bool_expr(orig);
                return true;
            }
            *cursor += 1;
            flip_nth_if_expr(cond, target, cursor)
                || flip_nth_if_expr(then_br, target, cursor)
                || flip_nth_if_expr(else_br, target, cursor)
        }
        Expr::Let { val, body, .. } => {
            flip_nth_if_expr(val, target, cursor) || flip_nth_if_expr(body, target, cursor)
        }
        Expr::Match { scrutinee, arms } => {
            if flip_nth_if_expr(scrutinee, target, cursor) {
                return true;
            }
            for (_, arm) in arms {
                if flip_nth_if_expr(arm, target, cursor) {
                    return true;
                }
            }
            false
        }
        Expr::Assert { body, .. } => flip_nth_if_expr(body, target, cursor),
        Expr::BinOp { left, right, .. } => {
            flip_nth_if_expr(left, target, cursor) || flip_nth_if_expr(right, target, cursor)
        }
        Expr::UnaryOp { expr: inner, .. }
        | Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner) => flip_nth_if_expr(inner, target, cursor),
        _ => false,
    }
}

/// Generate single-point comparison boundary flips (`<` <-> `<=`, `>` <-> `>=`, `==` <-> `!=`).
fn generate_cmp_flip_mutants(ir: &ModuleIr, slot: CallableSlot, callable: &str) -> Vec<MutantSpec> {
    let decl = get_fn(ir, slot);
    let Some(body) = &decl.body else {
        return Vec::new();
    };
    let default_file = decl
        .loc
        .as_ref()
        .map(|l| l.path.clone())
        .unwrap_or_else(|| ir.source_rel_path.clone());
    let default_line = decl.loc.as_ref().map(|l| l.line).unwrap_or(1);

    let mut sites: Vec<(String, usize, &'static str, &'static str)> = Vec::new();
    collect_cmp_sites_body(body, &default_file, default_line, &mut sites);

    let mut out = Vec::new();
    for (target_idx, (file, line, from_s, to_s)) in sites.into_iter().enumerate() {
        let mut mutated_ir = ir.clone();
        if let Some(m_body) = get_fn_mut(&mut mutated_ir, slot).body.as_mut() {
            let mut cursor = 0usize;
            if flip_nth_cmp_body(m_body, target_idx, &mut cursor) {
                out.push(MutantSpec {
                    callable: callable.to_string(),
                    file,
                    line,
                    description: format!("flip comparison `{from_s}` to `{to_s}`"),
                    mutated_ir,
                });
            }
        }
    }
    out
}

fn collect_cmp_sites_body(
    body: &FnBody,
    file: &str,
    line: usize,
    out: &mut Vec<(String, usize, &'static str, &'static str)>,
) {
    match body {
        FnBody::Expr(e) => collect_cmp_sites_expr(e, file, line, out),
        FnBody::Stmts(stmts) => collect_cmp_sites_stmts(stmts, file, line, out),
    }
}

fn collect_cmp_sites_stmts(
    stmts: &[Stmt],
    file: &str,
    line: usize,
    out: &mut Vec<(String, usize, &'static str, &'static str)>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Located(loc, inner) => {
                collect_cmp_sites_stmts(
                    std::slice::from_ref(inner.as_ref()),
                    &loc.path,
                    loc.line,
                    out,
                );
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_cmp_sites_expr(cond, file, line, out);
                collect_cmp_sites_stmts(then_body, file, line, out);
                collect_cmp_sites_stmts(else_body, file, line, out);
            }
            Stmt::VarDecl { val, .. }
            | Stmt::TupleUnpackDecl { val, .. }
            | Stmt::Assign { val, .. }
            | Stmt::Return(val) => {
                collect_cmp_sites_expr(val, file, line, out);
            }
            Stmt::MethodCallAssign { receiver, args, .. }
            | Stmt::MethodCallUnpack { receiver, args, .. }
            | Stmt::ReturnMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver {
                    collect_cmp_sites_expr(r, file, line, out);
                }
                for a in args {
                    collect_cmp_sites_expr(a, file, line, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_cmp_sites_expr(scrutinee, file, line, out);
                for (_, arm_stmts) in arms {
                    collect_cmp_sites_stmts(arm_stmts, file, line, out);
                }
            }
            Stmt::While { body, .. } => {
                // Skip `While.cond` to avoid introducing non-terminating loop mutants.
                collect_cmp_sites_stmts(body, file, line, out);
            }
            Stmt::VarDeclUninit { .. } | Stmt::Assert(_) | Stmt::Break => {}
        }
    }
}

fn collect_cmp_sites_expr(
    expr: &Expr,
    file: &str,
    line: usize,
    out: &mut Vec<(String, usize, &'static str, &'static str)>,
) {
    match expr {
        Expr::BinOp { op, left, right } => {
            if let Some((_, from_s, to_s)) = flip_comparison(*op) {
                out.push((file.to_string(), line, from_s, to_s));
            }
            collect_cmp_sites_expr(left, file, line, out);
            collect_cmp_sites_expr(right, file, line, out);
        }
        Expr::UnaryOp { expr: inner, .. }
        | Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner) => {
            collect_cmp_sites_expr(inner, file, line, out);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_cmp_sites_expr(cond, file, line, out);
            collect_cmp_sites_expr(then_br, file, line, out);
            collect_cmp_sites_expr(else_br, file, line, out);
        }
        Expr::Let { val, body, .. } => {
            collect_cmp_sites_expr(val, file, line, out);
            collect_cmp_sites_expr(body, file, line, out);
        }
        Expr::Match { scrutinee, arms } => {
            collect_cmp_sites_expr(scrutinee, file, line, out);
            for (_, arm) in arms {
                collect_cmp_sites_expr(arm, file, line, out);
            }
        }
        Expr::Assert { body, loc, .. } => {
            let (f, l) = loc
                .as_ref()
                .map(|s| (s.path.as_str(), s.line))
                .unwrap_or((file, line));
            collect_cmp_sites_expr(body, f, l, out);
        }
        Expr::Exists { body, .. } | Expr::Forall { body, .. } => {
            collect_cmp_sites_expr(body, file, line, out);
        }
        Expr::Call { args, .. }
        | Expr::DataclassCtor { args, .. }
        | Expr::UnionWrap { args, .. } => {
            for a in args {
                collect_cmp_sites_expr(a, file, line, out);
            }
        }
        Expr::MethodCall { target, args, .. } => {
            collect_cmp_sites_expr(target, file, line, out);
            for a in args {
                collect_cmp_sites_expr(a, file, line, out);
            }
        }
        _ => {}
    }
}

fn flip_nth_cmp_body(body: &mut FnBody, target: usize, cursor: &mut usize) -> bool {
    match body {
        FnBody::Expr(e) => flip_nth_cmp_expr(e, target, cursor),
        FnBody::Stmts(stmts) => flip_nth_cmp_stmts(stmts, target, cursor),
    }
}

fn flip_nth_cmp_stmts(stmts: &mut [Stmt], target: usize, cursor: &mut usize) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::Located(_, inner) => {
                if flip_nth_cmp_stmts(std::slice::from_mut(inner.as_mut()), target, cursor) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                if flip_nth_cmp_expr(cond, target, cursor)
                    || flip_nth_cmp_stmts(then_body, target, cursor)
                    || flip_nth_cmp_stmts(else_body, target, cursor)
                {
                    return true;
                }
            }
            Stmt::VarDecl { val, .. }
            | Stmt::TupleUnpackDecl { val, .. }
            | Stmt::Assign { val, .. }
            | Stmt::Return(val) => {
                if flip_nth_cmp_expr(val, target, cursor) {
                    return true;
                }
            }
            Stmt::MethodCallAssign { receiver, args, .. }
            | Stmt::MethodCallUnpack { receiver, args, .. }
            | Stmt::ReturnMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver
                    && flip_nth_cmp_expr(r, target, cursor)
                {
                    return true;
                }
                for a in args {
                    if flip_nth_cmp_expr(a, target, cursor) {
                        return true;
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                if flip_nth_cmp_expr(scrutinee, target, cursor) {
                    return true;
                }
                for (_, arm_stmts) in arms {
                    if flip_nth_cmp_stmts(arm_stmts, target, cursor) {
                        return true;
                    }
                }
            }
            Stmt::While { body, .. } => {
                if flip_nth_cmp_stmts(body, target, cursor) {
                    return true;
                }
            }
            Stmt::VarDeclUninit { .. } | Stmt::Assert(_) | Stmt::Break => {}
        }
    }
    false
}

fn flip_nth_cmp_expr(expr: &mut Expr, target: usize, cursor: &mut usize) -> bool {
    match expr {
        Expr::BinOp { op, left, right } => {
            if let Some((flipped, _, _)) = flip_comparison(*op) {
                if *cursor == target {
                    *op = flipped;
                    return true;
                }
                *cursor += 1;
            }
            flip_nth_cmp_expr(left, target, cursor) || flip_nth_cmp_expr(right, target, cursor)
        }
        Expr::UnaryOp { expr: inner, .. }
        | Expr::Some(inner)
        | Expr::Ok(inner)
        | Expr::Err(inner) => flip_nth_cmp_expr(inner, target, cursor),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            flip_nth_cmp_expr(cond, target, cursor)
                || flip_nth_cmp_expr(then_br, target, cursor)
                || flip_nth_cmp_expr(else_br, target, cursor)
        }
        Expr::Let { val, body, .. } => {
            flip_nth_cmp_expr(val, target, cursor) || flip_nth_cmp_expr(body, target, cursor)
        }
        Expr::Match { scrutinee, arms } => {
            if flip_nth_cmp_expr(scrutinee, target, cursor) {
                return true;
            }
            for (_, arm) in arms {
                if flip_nth_cmp_expr(arm, target, cursor) {
                    return true;
                }
            }
            false
        }
        Expr::Assert { body, .. } => flip_nth_cmp_expr(body, target, cursor),
        Expr::Exists { body, .. } | Expr::Forall { body, .. } => {
            flip_nth_cmp_expr(body, target, cursor)
        }
        Expr::Call { args, .. }
        | Expr::DataclassCtor { args, .. }
        | Expr::UnionWrap { args, .. } => {
            for a in args {
                if flip_nth_cmp_expr(a, target, cursor) {
                    return true;
                }
            }
            false
        }
        Expr::MethodCall {
            target: recv, args, ..
        } => {
            if flip_nth_cmp_expr(recv, target, cursor) {
                return true;
            }
            for a in args {
                if flip_nth_cmp_expr(a, target, cursor) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Generate up to `max_mutants` prioritized IR mutants for `report` using round-robin
/// stratification across all verified callables (Tier 1: return-empty/return-const,
/// Tier 2: conditional branch flip, Tier 3: comparison boundary flip).
pub fn generate_mutants(report: &lower::LowerReport, max_mutants: usize) -> Vec<MutantSpec> {
    generate_selected_mutants(report, max_mutants, false)
}

fn generate_selected_mutants(
    report: &lower::LowerReport,
    max_mutants: usize,
    property: bool,
) -> Vec<MutantSpec> {
    if max_mutants == 0 {
        return Vec::new();
    }
    let targets = collect_target_callables(report, property);
    if targets.is_empty() {
        return Vec::new();
    }

    let mut tier1: Vec<std::collections::VecDeque<MutantSpec>> = Vec::with_capacity(targets.len());
    let mut tier2: Vec<std::collections::VecDeque<MutantSpec>> = Vec::with_capacity(targets.len());
    let mut tier3: Vec<std::collections::VecDeque<MutantSpec>> = Vec::with_capacity(targets.len());

    for (slot, callable) in &targets {
        tier1.push(generate_return_mutants(&report.ir, *slot, callable).into());
        tier2.push(generate_branch_flip_mutants(&report.ir, *slot, callable).into());
        tier3.push(generate_cmp_flip_mutants(&report.ir, *slot, callable).into());
    }

    let mut selected = Vec::with_capacity(max_mutants);
    for tier in [&mut tier1, &mut tier2, &mut tier3] {
        loop {
            let mut progressed = false;
            for queue in tier.iter_mut() {
                if selected.len() >= max_mutants {
                    return selected;
                }
                if let Some(m) = queue.pop_front() {
                    selected.push(m);
                    progressed = true;
                }
            }
            if !progressed {
                break;
            }
        }
    }

    selected
}

fn evaluate_mutant(
    dafny_bin: &Path,
    mutant: MutantSpec,
    timeout_seconds: u64,
) -> Result<MutantResult, lower::VerifyError> {
    let dfy = emit_dafny::emit_module(&mutant.mutated_ir);
    let output = runner::run_dafny_stdin(dafny_bin, &dfy, Some(timeout_seconds), &[])?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}\n{stderr}");

    let is_syntax_or_type_error = combined.contains("parse errors detected")
        || combined.contains("resolution/type errors detected");
    let is_timeout = combined.contains("timed out") || combined.contains("Verification timed out");

    let status = if is_syntax_or_type_error {
        MutantStatus::Invalid
    } else if output.status.success() {
        MutantStatus::Survived
    } else if is_timeout {
        MutantStatus::TimedOut
    } else if combined.contains("Dafny program verifier finished") && combined.contains("Error:") {
        MutantStatus::Killed
    } else {
        MutantStatus::Invalid
    };

    Ok(MutantResult {
        callable: mutant.callable,
        file: mutant.file,
        line: mutant.line,
        description: mutant.description,
        status,
    })
}

/// Run IR-level mutation testing on a single already-lowered module report.
pub fn mutate_module_report(
    dafny_bin: &Path,
    report: &lower::LowerReport,
    max_mutants: usize,
    timeout_seconds: u64,
    pool: &rayon::ThreadPool,
) -> Result<ModuleMutationSummary, lower::VerifyError> {
    mutate_selected(dafny_bin, report, max_mutants, timeout_seconds, pool, false)
}

fn mutate_selected(
    dafny_bin: &Path,
    report: &lower::LowerReport,
    max_mutants: usize,
    timeout_seconds: u64,
    pool: &rayon::ThreadPool,
    property: bool,
) -> Result<ModuleMutationSummary, lower::VerifyError> {
    // 1. Verify baseline unmutated module passes before mutating.
    let baseline_dfy = emit_dafny::emit_module(&report.ir);
    let baseline_out =
        runner::run_dafny_stdin(dafny_bin, &baseline_dfy, Some(timeout_seconds), &[])?;
    if !baseline_out.status.success() {
        return Ok(ModuleMutationSummary {
            source_rel_path: report.ir.source_rel_path.clone(),
            baseline_passed: false,
            results: Vec::new(),
        });
    }

    let mutants = generate_selected_mutants(report, max_mutants, property);
    let evals: Vec<Result<MutantResult, lower::VerifyError>> = pool.install(|| {
        mutants
            .into_par_iter()
            .map(|m| evaluate_mutant(dafny_bin, m, timeout_seconds))
            .collect()
    });

    let mut results = Vec::with_capacity(evals.len());
    for res in evals {
        results.push(res?);
    }

    Ok(ModuleMutationSummary {
        source_rel_path: report.ir.source_rel_path.clone(),
        baseline_passed: true,
        results,
    })
}

/// Execute `leesh verify mutate [PATHS...]`.
pub fn run_mutate(opts: &MutateOptions) -> Result<u8, String> {
    let resolved_root =
        resolve_workspace_root(&opts.paths, opts.root.as_deref()).map_err(|e| e.message)?;
    let verify_cfg = workspace::load_verify_config(&resolved_root)?;
    let mode = if opts.python_tests {
        lower::Selection::PythonTests
    } else {
        lower::Selection::Contracts
    };
    let py_files = if opts.python_tests {
        if opts.changed.is_some() {
            return Err("--changed only supports contract verification".into());
        }
        super::python_targets(&opts.paths, &resolved_root, mode, &opts.functions, None)?
    } else {
        let files = collect_verify_targets(&opts.paths, &resolved_root).map_err(|e| e.message)?;
        apply_changed_filter(files, &resolved_root, &opts.changed)?
            .into_iter()
            .map(|p| (p, Vec::new()))
            .collect()
    };
    if py_files.is_empty() {
        if opts.changed.is_some() {
            println!("No changed files with #@ verify annotations found.");
        } else {
            println!("No files with #@ verify annotations found.");
        }
        return Ok(0);
    }

    let config_dafny = resolve_config_dafny(&resolved_root, verify_cfg.dafny.as_deref());
    let auto_setup = opts.auto_setup || verify_cfg.auto_setup.unwrap_or(false);
    let dafny_bin = runner::resolve_dafny_bin_or_setup(
        opts.dafny.as_deref(),
        config_dafny.as_deref(),
        auto_setup,
    )
    .map_err(|e| e.message)?;

    let src_roots = discover_src_roots(&resolved_root);
    let jobs = opts
        .jobs
        .or(verify_cfg.jobs)
        .unwrap_or_else(default_verify_jobs)
        .max(1);
    let timeout_seconds = opts
        .timeout_seconds
        .or(verify_cfg.timeout_seconds)
        .unwrap_or(DEFAULT_MUTANT_TIMEOUT_SECS);
    let max_mutants = opts.max_mutants.max(1);

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .build()
        .map_err(|e| format!("failed to build thread pool: {e}"))?;

    let mut total_killed = 0usize;
    let mut total_survived = 0usize;
    let mut total_timed_out = 0usize;
    let mut total_invalid = 0usize;
    let mut any_baseline_failed = false;

    for (idx, (py_path, names)) in py_files.iter().enumerate() {
        if idx > 0 {
            println!();
        }
        let (rel_module_no_ext, source_rel_path) =
            compute_module_paths(py_path, &resolved_root, &src_roots);
        let report = lower::lower_selected(
            py_path,
            &rel_module_no_ext,
            &source_rel_path,
            src_roots.clone(),
            Some(&resolved_root),
            mode,
            names,
        )
        .map_err(|e| e.message)?;

        if opts.python_tests {
            super::audit::validate(&report, &emit_dafny::emit_module(&report.ir))
                .map_err(|e| e.message)?;
            super::audit::check_domain(&dafny_bin, &report, &names[0], Some(timeout_seconds))
                .map_err(|e| e.message)?;
        }
        let summary = mutate_selected(
            &dafny_bin,
            &report,
            max_mutants,
            timeout_seconds,
            &pool,
            opts.python_tests,
        )
        .map_err(|e| e.message)?;

        if opts.python_tests {
            println!("=== {}::{} ===", summary.source_rel_path, names[0]);
        } else {
            println!("=== {} ===", summary.source_rel_path);
        }
        if !summary.baseline_passed {
            any_baseline_failed = true;
            eprintln!(
                "FAIL {}: baseline verification failed; fix verification errors before running mutation testing",
                summary.source_rel_path
            );
            continue;
        }
        if summary.results.is_empty() {
            if opts.python_tests {
                any_baseline_failed = true;
            }
            println!("  (no mutable verified callables found)");
            continue;
        }

        let mut by_callable: BTreeMap<&str, Vec<&MutantResult>> = BTreeMap::new();
        for r in &summary.results {
            by_callable.entry(r.callable.as_str()).or_default().push(r);
        }

        let mut mod_killed = 0usize;
        let mut mod_survived = 0usize;
        let mut mod_timed_out = 0usize;
        let mut mod_invalid = 0usize;

        for (callable, results) in by_callable {
            let mut c_killed = 0usize;
            let mut c_survived = 0usize;
            let mut c_timed_out = 0usize;
            let mut c_invalid = 0usize;
            for r in &results {
                match r.status {
                    MutantStatus::Killed => c_killed += 1,
                    MutantStatus::Survived => c_survived += 1,
                    MutantStatus::TimedOut => c_timed_out += 1,
                    MutantStatus::Invalid => c_invalid += 1,
                }
            }
            mod_killed += c_killed;
            mod_survived += c_survived;
            mod_timed_out += c_timed_out;
            mod_invalid += c_invalid;

            let denom = c_killed + c_survived;
            let pct = if denom == 0 {
                100.0
            } else {
                (c_killed as f64) * 100.0 / (denom as f64)
            };
            let status_tag = if c_survived > 0 {
                format!("{c_survived} SURVIVED")
            } else {
                "all killed".to_string()
            };
            println!("  {callable}: {c_killed}/{denom} killed ({pct:.0}%) [{status_tag}]");
            for r in &results {
                if r.status == MutantStatus::Survived {
                    println!("    SURVIVED {}:{}: {}", r.file, r.line, r.description);
                }
            }
            if c_timed_out > 0 {
                println!("    note: {c_timed_out} mutant(s) timed out");
            }
            if c_invalid > 0 {
                println!("    note: {c_invalid} invalid mutant(s) skipped");
            }
        }

        total_killed += mod_killed;
        total_survived += mod_survived;
        total_timed_out += mod_timed_out;
        total_invalid += mod_invalid;
    }

    let denom = total_killed + total_survived;
    let pct = if denom == 0 {
        0.0
    } else {
        (total_killed as f64) * 100.0 / (denom as f64)
    };
    let mut extra = String::new();
    if total_timed_out > 0 {
        extra.push_str(&format!(", {total_timed_out} timed out"));
    }
    if total_invalid > 0 {
        extra.push_str(&format!(", {total_invalid} invalid"));
    }
    println!(
        "Mutation summary: {total_killed}/{denom} killed ({pct:.0}%) | {total_survived} survived{extra}"
    );

    if any_baseline_failed
        || (opts.python_tests && (total_invalid + total_timed_out > 0))
        || (opts.fail_on_survivor && total_survived > 0)
    {
        Ok(1)
    } else {
        Ok(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn write_temp_workspace(prefix: &str, files: &[(&str, &str)]) -> PathBuf {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("leesh_mutate_{prefix}_{}_{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (rel, content) in files {
            let full = dir.join(rel);
            if let Some(parent) = full.parent() {
                std::fs::create_dir_all(parent).unwrap();
            }
            std::fs::write(full, content).unwrap();
        }
        dir.canonicalize().unwrap_or(dir)
    }

    #[test]
    fn detects_surviving_empty_return_mutant_on_weak_spec_and_kills_on_strong_spec() {
        let Ok(dafny_bin) = runner::resolve_dafny_bin(None, None) else {
            return;
        };
        if std::process::Command::new(&dafny_bin)
            .arg("--version")
            .output()
            .is_err()
        {
            return;
        }

        let dir = write_temp_workspace(
            "weak_vs_strong",
            &[
                (
                    "src/pkg/weak.py",
                    r#"
# @ verify
# @ ensures all(result[i] > 0 for i in range(len(result)))
def positives_weak(xs: list[int]) -> list[int]:
    return [x for x in xs if x > 0]
"#,
                ),
                (
                    "src/pkg/strong.py",
                    r#"
# @ verify
# @ ensures all(result[i] > 0 for i in range(len(result)))
# @ ensures all(xs[i] > 0 => xs[i] in result for i in range(len(xs)))
def positives_strong(xs: list[int]) -> list[int]:
    return [x for x in xs if x > 0]
"#,
                ),
            ],
        );

        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .unwrap();

        // Weak spec: empty-return mutant MUST survive!
        let weak_path = dir.join("src/pkg/weak.py");
        let weak_report = lower::lower_file_with_report(
            &weak_path,
            "pkg/weak",
            "src/pkg/weak.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();
        let weak_summary = mutate_module_report(&dafny_bin, &weak_report, 10, 15, &pool).unwrap();
        assert!(weak_summary.baseline_passed);
        assert!(
            weak_summary.results.iter().any(|r| {
                r.callable == "positives_weak"
                    && r.status == MutantStatus::Survived
                    && r.description.contains("empty sequence")
            }),
            "expected empty-return mutant to SURVIVE weak spec, got: {:?}",
            weak_summary.results
        );

        // CLI `--fail-on-survivor` returns exit 1 on weak spec.
        let fail_opts = MutateOptions {
            paths: vec![weak_path],
            root: Some(dir.clone()),
            max_mutants: 5,
            timeout_seconds: Some(15),
            fail_on_survivor: true,
            jobs: Some(2),
            ..Default::default()
        };
        assert_eq!(run_mutate(&fail_opts).unwrap(), 1);

        // Strong spec: empty-return mutant MUST be killed!
        let strong_path = dir.join("src/pkg/strong.py");
        let strong_report = lower::lower_file_with_report(
            &strong_path,
            "pkg/strong",
            "src/pkg/strong.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();
        let strong_summary =
            mutate_module_report(&dafny_bin, &strong_report, 10, 15, &pool).unwrap();
        assert!(strong_summary.baseline_passed);
        assert!(
            strong_summary.results.iter().any(|r| {
                r.callable == "positives_strong"
                    && r.status == MutantStatus::Killed
                    && r.description.contains("empty sequence")
            }),
            "expected empty-return mutant to be KILLED by strong spec, got: {:?}",
            strong_summary.results
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}
