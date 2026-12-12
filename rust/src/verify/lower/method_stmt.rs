//! Imperative method statement lowering (`FnBody::Stmts`).

use super::*;

pub(super) type DirectMethodCall = (Option<Expr>, String, Vec<Expr>, Type);

#[path = "bucket_record.rs"]
mod bucket_record;
#[path = "bucket_relation.rs"]
mod bucket_relation;
#[path = "collection_hint.rs"]
mod collection_hint;

// Python's and/or return operands. Predicate lowering erases their original
// types, so require known boolean alternatives before using the result as a bit.
fn boolean_alternatives(expr: &py::Expr, env: &LocalEnv, operand: bool) -> bool {
    match expr {
        py::Expr::BoolOp(b) => b.values.iter().all(|v| boolean_alternatives(v, env, true)),
        py::Expr::If(i) => {
            boolean_alternatives(&i.body, env, operand)
                && boolean_alternatives(&i.orelse, env, operand)
        }
        _ if !operand => true, // Checked by the lowered RHS type.
        py::Expr::BooleanLiteral(_) | py::Expr::Compare(_) => true,
        py::Expr::UnaryOp(u) => u.op == py::UnaryOp::Not,
        py::Expr::Name(n) => matches!(env.vars.get(n.id.as_str()), Some((_, Type::Bool))),
        _ => false,
    }
}

fn bucket_key(lowerer: &Lowerer, ty: &Type) -> bool {
    match ty {
        Type::Bool
        | Type::Int
        | Type::Str
        | Type::Bytes
        | Type::Uuid
        | Type::Date
        | Type::DateTime
        | Type::Time
        | Type::TimeDelta
        | Type::NoneOnly => true,
        Type::Tuple(parts) => parts.iter().all(|t| bucket_key(lowerer, t)),
        Type::Option(inner) => bucket_key(lowerer, inner),
        Type::Dataclass(name) => bucket_record::valid(lowerer, name).is_some(),
        Type::Enum(name) => {
            // Exclude custom equality, hash implementations, and enum aliases.
            let Some(meta) = lowerer.enum_meta.get(name) else {
                return false;
            };
            let module = lowerer.loader.get(&meta.module);
            let py::Stmt::ClassDef(c) = &module.stmts[meta.class_stmt_idx] else {
                return false;
            };
            let [py::Expr::Name(base)] = c.bases() else {
                return false;
            };
            let base = base.id.as_str();
            let Some(import) = module.imports.get(base) else {
                return false;
            };
            if module.require_unique(base).is_err()
                || import.module != "enum"
                || !matches!(import.name.as_str(), "Enum" | "StrEnum" | "IntEnum")
                || !c.decorator_list.is_empty()
                || !c.keywords().is_empty()
            {
                return false;
            }
            for stmt in &c.body {
                if is_docstring_stmt(stmt) {
                    continue;
                }
                let py::Stmt::Assign(a) = stmt else {
                    return false;
                };
                if !matches!(a.targets.as_slice(), [py::Expr::Name(n)] if !n.id.as_str().starts_with('_'))
                {
                    return false;
                }
            }
            let mut values = HashSet::new();
            lowerer.enums[lowerer.enum_indices[name]]
                .members
                .iter()
                .all(|(_, value)| values.insert(value))
        }
        _ => false,
    }
}

// set.update consumes its generator incrementally. A sequence projection
// that cannot observe the destination or fail while hashing can be materialized
// before the union. Ownership is checked over the entire enclosing block.
fn set_projection(
    lowerer: &Lowerer,
    generator: &py::ExprGenerator,
    env: &LocalEnv,
    element: &Type,
) -> bool {
    let [comp] = generator.generators.as_slice() else {
        return false;
    };
    let (py::Expr::Name(item), py::Expr::Name(source)) = (&comp.target, &comp.iter) else {
        return false;
    };
    let Some((_, Type::Seq(input))) = env.vars.get(source.id.as_str()) else {
        return false;
    };
    if comp.is_async
        || !comp.ifs.is_empty()
        || env.vars.contains_key(item.id.as_str())
        || matches!(item.id.as_str(), "self" | "cls")
        || !matches!(
            element,
            Type::Int | Type::Str | Type::Bool | Type::Bytes | Type::Dataclass(_)
        )
        || !bucket_key(lowerer, element)
    {
        return false;
    }
    match (generator.elt.as_ref(), input.as_ref()) {
        (py::Expr::Name(n), ty) => n.id == item.id && ty == element,
        (py::Expr::Attribute(a), Type::Dataclass(name)) => {
            matches!(a.value.as_ref(), py::Expr::Name(n) if n.id == item.id)
                && bucket_record::projection(lowerer, name, a.attr.as_str()).is_some()
        }
        _ => false,
    }
}

// A conditional assignment may not run, and the next loop iteration may
// see any previous assignment. Forget facts that don't dominate those reads.
fn invalidate_sequences(env: &mut LocalEnv, stmt: &py::Stmt) {
    use ruff_python_ast::visitor::{self, Visitor};
    if env.sequences.is_empty() {
        return;
    }
    struct Bindings<'a>(&'a mut LocalEnv);
    impl<'a> Visitor<'a> for Bindings<'_> {
        fn visit_expr(&mut self, expr: &'a py::Expr) {
            if let py::Expr::Name(n) = expr
                && n.ctx != py::ExprContext::Load
            {
                self.0.sequences.remove(n.id.as_str());
            }
            visitor::walk_expr(self, expr);
        }
        fn visit_pattern(&mut self, p: &'a py::Pattern) {
            if let Some(binding) = match p {
                py::Pattern::MatchAs(p) => p.name.as_ref(),
                py::Pattern::MatchStar(p) => p.name.as_ref(),
                py::Pattern::MatchMapping(p) => p.rest.as_ref(),
                _ => None,
            } {
                self.0.sequences.remove(binding.as_str());
            }
            visitor::walk_pattern(self, p);
        }
    }
    Bindings(env).visit_stmt(stmt);
}

fn constant_tuples(module: &ParsedModule, env: &LocalEnv, iter: &py::Expr) -> bool {
    let py::Expr::Name(n) = iter else {
        return false;
    };
    let name = n.id.as_str();
    if env.vars.contains_key(name)
        || env.local_fns.contains_key(name)
        || module.require_unique(name).is_err()
    {
        return false;
    }
    let Some(idx) = module.constants.get(name) else {
        return false;
    };
    let value = match &module.stmts[*idx] {
        py::Stmt::AnnAssign(a) => a.value.as_deref(),
        py::Stmt::Assign(a) if a.targets.len() == 1 => Some(a.value.as_ref()),
        _ => None,
    };
    let Some(py::Expr::Tuple(items)) = value else {
        return false;
    };
    !items.elts.is_empty()
        && items
            .elts
            .iter()
            .all(|item| matches!(item, py::Expr::Tuple(_)))
}

fn assign_sequence(env: &mut LocalEnv, name: &str, class: Option<sequence_class::SequenceClass>) {
    env.sequences.remove(name);
    if let Some(class) = class
        && matches!(env.vars.get(name), Some((_, Type::Seq(_))))
    {
        env.sequences.insert(name.to_string(), class);
    }
}

fn bare(stmt: &Stmt) -> &Stmt {
    if let Stmt::Located(_, inner) = stmt {
        bare(inner)
    } else {
        stmt
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Step {
    Up,
    Down,
    Append,
}

struct Update {
    step: Step,
    conditional: bool,
}

// A second write (even in a different branch) invalidates the candidate.
// Keep the map ordered so proof output is deterministic.
type Updates<'a> = std::collections::BTreeMap<&'a str, Option<Update>>;

fn collect_updates<'a>(
    body: &'a [Stmt],
    conditional: bool,
    updates: &mut Updates<'a>,
) -> Option<()> {
    for stmt in body {
        match bare(stmt) {
            Stmt::Assign { var, val } => {
                let step = match val {
                    Expr::BinOp { op, left, right } if matches!(&**left, Expr::Var(v) if v == var) => {
                        match (op, &**right) {
                            (BinOp::Add, Expr::IntLit(1)) => Some(Step::Up),
                            (BinOp::Sub, Expr::IntLit(1)) => Some(Step::Down),
                            (BinOp::Add, Expr::SeqLit(items)) if items.len() == 1 => {
                                Some(Step::Append)
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                };
                updates
                    .entry(var)
                    .and_modify(|v| *v = None)
                    .or_insert_with(|| step.map(|step| Update { step, conditional }));
            }
            Stmt::VarDecl { var, .. } => {
                updates.insert(var, None);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_updates(then_body, true, updates)?;
                collect_updates(else_body, true, updates)?;
            }
            Stmt::Assert(_) => {}
            _ => return None,
        }
    }
    Some(())
}

// Only re-use initial values that are still in scope and unchanged.
fn stable_bound(expr: &Expr, changed: &HashSet<&str>) -> bool {
    match expr {
        Expr::IntLit(_) => true,
        Expr::Var(name) => !changed.contains(name.as_str()),
        Expr::Len(seq) => matches!(&**seq, Expr::Var(name) if !changed.contains(name.as_str())),
        Expr::UnaryOp {
            op: UnaryOp::Neg,
            expr,
        } => stable_bound(expr, changed),
        Expr::BinOp {
            op: BinOp::Add | BinOp::Sub,
            left,
            right,
        } => stable_bound(left, changed) && stable_bound(right, changed),
        _ => false,
    }
}

/// Rolling rows: a list initialized with range(len(xs) + k) and
/// replaced by a freshly built row after an inner loop. Dafny checks
/// both the initial length and preservation at each replacement.
fn row_length(before: &[Stmt], body: &[Stmt]) -> Option<String> {
    let [prefix @ .., inner, replace, advance] = body else {
        return None;
    };
    let Stmt::Assign {
        var: row,
        val: Expr::Var(next),
    } = bare(replace)
    else {
        return None;
    };
    let Stmt::While {
        body: inner_body, ..
    } = bare(inner)
    else {
        return None;
    };
    let Stmt::Assign { var: index, .. } = bare(advance) else {
        return None;
    };
    if row == index {
        return None;
    }
    let seed = prefix.iter().rev().find_map(|s| match bare(s) {
        Stmt::VarDecl {
            var,
            val: Expr::SeqLit(items),
            ..
        } if var == next => Some(items.len()),
        _ => None,
    })?;
    let mut updates = Updates::new();
    collect_updates(inner_body, false, &mut updates)?;
    if !matches!(
        updates.get(next.as_str()),
        Some(Some(Update {
            step: Step::Append,
            conditional: false
        }))
    ) {
        return None;
    }
    for stmt in before.iter().rev() {
        let Stmt::VarDecl { var, val, .. } = bare(stmt) else {
            break;
        };
        if var != row {
            continue;
        }
        let Expr::Call { callee, args } = val else {
            return None;
        };
        if callee == "PyRange"
            && let [Expr::IntLit(0), stop, Expr::IntLit(1)] = args.as_slice()
            && let Expr::BinOp {
                op: BinOp::Add,
                left,
                right,
            } = stop
            && matches!(&**left, Expr::Len(seq) if matches!(&**seq, Expr::Var(_)))
            && matches!(&**right, Expr::IntLit(k) if usize::try_from(*k) == Ok(seed))
        {
            return Some(format!("|{row}| == {}", format_expr_for_spec(stop)));
        }
        break;
    }
    None
}

/// For a graph walk that records each key once, try the finite input
/// domain minus the visited keys. The explicit membership obligation gives
/// Dafny a witness of strict decrease and checks that missing keys exit.
fn remaining_keys(cond: &Expr, body: &mut Vec<Stmt>, env: &LocalEnv) -> Option<String> {
    let Expr::BinOp {
        op: BinOp::NotIn,
        left,
        right,
    } = cond
    else {
        return None;
    };
    let (Expr::Var(key), Expr::Var(visited)) = (&**left, &**right) else {
        return None;
    };
    let mut source = None;
    for (i, stmt) in body.iter().enumerate() {
        match bare(stmt) {
            Stmt::VarDecl {
                val: Expr::MapGet { map, key: lookup },
                ..
            } if lookup == left && matches!(&**map, Expr::Var(_)) => {
                let Expr::Var(name) = &**map else {
                    unreachable!()
                };
                if name != visited && env.has_dafny_name(name) {
                    source = Some(name.clone());
                }
            }
            Stmt::Assign {
                var,
                val: Expr::MapUpdate {
                    map, key: write, ..
                },
            } if var == visited && map == right && write == left => {
                let source = source?;
                let measure = format!("{source}.Keys - {visited}.Keys");
                body.insert(i, Stmt::Assert(format!("{key} in {measure}")));
                return Some(measure);
            }
            _ => {}
        }
    }
    None
}

/// A loop may progress by consuming a finite input even if its condition
/// is unrelated to that input. A checked early exit bounds the remaining
/// iterations. Never assume that the other loop variables make progress.
fn remaining_input(body: &[Stmt], env: &LocalEnv) -> Option<String> {
    for (i, stmt) in body.iter().enumerate() {
        let Stmt::If {
            cond:
                Expr::BinOp {
                    op: BinOp::Ge,
                    left,
                    right,
                },
            then_body,
            else_body,
        } = bare(stmt)
        else {
            continue;
        };
        let (Expr::Var(counter), Expr::Len(seq)) = (&**left, &**right) else {
            continue;
        };
        let Expr::Var(input) = &**seq else { continue };
        if !else_body.is_empty()
            || !matches!(then_body.as_slice(), [exit] if matches!(bare(exit), Stmt::Return(_) | Stmt::Break))
            || !env.has_dafny_name(input)
            || !env
                .vars
                .values()
                .any(|(name, ty)| name == counter && *ty == Type::Int)
        {
            continue;
        }
        let mut writes = Updates::new();
        collect_updates(&body[..i], false, &mut writes)?;
        if writes.contains_key(counter.as_str()) {
            continue;
        }
        collect_updates(&body[i + 1..], false, &mut writes)?;
        if !writes.contains_key(input.as_str())
            && matches!(
                writes.get(counter.as_str()),
                Some(Some(Update {
                    step: Step::Up,
                    conditional: false
                }))
            )
        {
            return Some(format!("|{input}| - {counter}"));
        }
    }
    None
}

/// A repeated search either moves its cursor or returns -1. These are
/// candidates only: Dafny checks entry, bounds and progress on every path.
fn search_progress(body: &[Stmt], env: &LocalEnv) -> Option<(String, String)> {
    let Stmt::Assign {
        var,
        val: Expr::Let { val, body, .. },
    } = bare(body.last()?)
    else {
        return None;
    };
    let (Expr::Var(text), Expr::Call { callee, args }) = (val.as_ref(), body.as_ref()) else {
        return None;
    };
    if callee != "Py'Find" || !env.has_dafny_name(text) || !env.has_dafny_name(var) {
        return None;
    }
    let measure = match args.as_slice() {
        [_, _, _, Expr::Var(stop), Expr::BoolLit(true)] if stop == var => var.clone(),
        [
            _,
            _,
            Expr::BinOp {
                op: BinOp::Add,
                left,
                right,
            },
            _,
            Expr::BoolLit(false),
        ] if matches!(left.as_ref(), Expr::Var(start) if start == var)
            && matches!(right.as_ref(), Expr::IntLit(n) if *n > 0) =>
        {
            format!("if {var} < 0 then -1 else |{text}| - {var}")
        }
        _ => return None,
    };
    Some((format!("-1 <= {var} <= |{text}|"), measure))
}

/// A partition increments one measure per iteration. Only use zero-seeded
/// measures with one write site in the entire loop. Require both branches,
/// including every nested else-if, to contribute exactly one term.
fn partition_sum(stmt: &Stmt, measures: &HashMap<&str, String>) -> Option<String> {
    let arm = |body: &[Stmt]| {
        let mut terms = body.iter().filter_map(|s| partition_sum(s, measures));
        let term = terms.next()?;
        terms.next().is_none().then_some(term)
    };
    match bare(stmt) {
        Stmt::Assign { var, .. } => measures.get(var.as_str()).cloned(),
        Stmt::If {
            then_body,
            else_body,
            ..
        } => Some(format!("{} + {}", arm(then_body)?, arm(else_body)?)),
        _ => None,
    }
}

/// Whether every write to `var` in a loop body (including nested loops and
/// branches) appends a literal, and at least one does. Any other write or a
/// shadowing declaration rejects the candidate. `Some(false)`: not written.
fn appends_only(body: &[Stmt], var: &str) -> Option<bool> {
    let mut found = false;
    for stmt in body {
        match stmt {
            Stmt::Located(_, inner) => {
                found |= appends_only(std::slice::from_ref(inner.as_ref()), var)?
            }
            Stmt::Assign { var: v, val } if v == var => {
                let Expr::BinOp {
                    op: BinOp::Add,
                    left,
                    right,
                } = val
                else {
                    return None;
                };
                if !matches!(&**left, Expr::Var(l) if l == var)
                    || !matches!(&**right, Expr::SeqLit(_))
                {
                    return None;
                }
                found = true;
            }
            Stmt::VarDecl { var: v, .. }
            | Stmt::VarDeclUninit { var: v, .. }
            | Stmt::MethodCallAssign { var: v, .. }
                if v == var =>
            {
                return None;
            }
            Stmt::TupleUnpackDecl { vars, .. } if vars.iter().any(|v| v == var) => return None,
            Stmt::MethodCallUnpack { vars, .. } if vars.iter().any(|(v, _)| v == var) => {
                return None;
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                found |= appends_only(then_body, var)?;
                found |= appends_only(else_body, var)?;
            }
            Stmt::Match { arms, .. } => {
                for (_, arm) in arms {
                    found |= appends_only(arm, var)?;
                }
            }
            Stmt::While { body, .. } => found |= appends_only(body, var)?,
            _ => {}
        }
    }
    Some(found)
}

/// Derive candidate bounds from lowered unit steps. Dafny still checks every
/// invariant on entry and every back edge, including the empty-loop case.
fn inferred_invariants(before: &[Stmt], cond: &Expr, body: &[Stmt]) -> Option<Vec<String>> {
    let Expr::BinOp { op, left, right } = cond else {
        return None;
    };
    let Expr::Var(index) = &**left else {
        return None;
    };
    let mut updates = Updates::new();
    collect_updates(body, false, &mut updates)?;
    let counter = updates.get(index.as_str())?.as_ref()?;
    let ascending = match (op, counter.step) {
        (BinOp::Lt | BinOp::Le, Step::Up) => true,
        (BinOp::Gt | BinOp::Ge, Step::Down) => false,
        _ => return None,
    };
    let mut changed: HashSet<_> = updates.keys().copied().collect();
    if !stable_bound(right, &changed) {
        return None;
    }
    let mut initial = HashMap::new();
    for stmt in before.iter().rev() {
        match bare(stmt) {
            Stmt::VarDecl { var, val, .. } | Stmt::Assign { var, val } => {
                if var == index && !stable_bound(val, &changed) {
                    return None;
                }
                initial.entry(var.as_str()).or_insert(val);
                changed.insert(var);
            }
            Stmt::Assert(_) => {}
            _ => break,
        }
    }
    let start = *initial.get(index.as_str())?;
    let first = format_expr_for_spec(start);
    let bound = format_expr_for_spec(right);
    let stop = match op {
        BinOp::Le => format!("({bound} + 1)"),
        BinOp::Ge => format!("({bound} - 1)"),
        _ => bound,
    };
    // Empty ranges keep the initial counter, even when it lies past the stop.
    let bounds = if ascending {
        let upper = if *start == Expr::IntLit(0) && matches!(&**right, Expr::Len(_)) {
            stop
        } else {
            format!("(if {stop} < {first} then {first} else {stop})")
        };
        format!("{first} <= {index} <= {upper}")
    } else {
        let lower = if matches!(start, Expr::Len(_)) && stop == "0" {
            stop
        } else {
            format!("(if {first} < {stop} then {first} else {stop})")
        };
        format!("{lower} <= {index} <= {first}")
    };
    let mut predicates = vec![bounds];
    if counter.conditional {
        return Some(predicates);
    }
    let distance = if !ascending {
        format!("{first} - {index}")
    } else if *start == Expr::IntLit(0) {
        index.clone()
    } else {
        format!("{index} - ({first})")
    };
    let mut conditional = HashMap::new();
    for (name, update) in updates {
        if name == index {
            continue;
        }
        let Some(update) = update else { continue };
        let measure = match (update.step, initial.get(name)) {
            (Step::Up, Some(Expr::IntLit(0))) => name.to_owned(),
            (Step::Append, Some(Expr::SeqLit(items))) if items.is_empty() => format!("|{name}|"),
            (Step::Append, Some(Expr::SeqLit(items))) if !update.conditional => {
                predicates.push(format!("|{name}| == {} + ({distance})", items.len()));
                continue;
            }
            _ => continue,
        };
        if update.conditional {
            predicates.push(format!("0 <= {measure} <= {distance}"));
            conditional.insert(name, measure);
        } else {
            predicates.push(format!("{measure} == {distance}"));
        }
    }
    if conditional.len() >= 2 {
        for stmt in body {
            if matches!(bare(stmt), Stmt::If { .. })
                && let Some(sum) = partition_sum(stmt, &conditional)
            {
                predicates.push(format!("{sum} == {distance}"));
            }
        }
    }
    Some(predicates)
}

impl Lowerer {
    // -------------------------------------------------------------------------
    // Imperative method statement lowering (`FnBody::Stmts`)
    // -------------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_stmts(
        &mut self,
        module: &str,
        stmts: &[&py::Stmt],
        env: &mut LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        mut prev_line: usize,
        block_end_line: usize,
        in_loop: bool,
    ) -> Result<Vec<Stmt>, VerifyError> {
        let mut out = Vec::new();
        let mut idx = 0;

        while idx < stmts.len() {
            let stmt = stmts[idx];
            let rest = &stmts[idx + 1..];
            let stmt_line = self
                .loader
                .get(module)
                .line_index
                .line_of(stmt.range().start().to_usize());
            let stmt_end_line = self
                .loader
                .get(module)
                .line_index
                .line_of(stmt.range().end().to_usize());

            // Emit any leading `#@ assert` between `prev_line` and `stmt_line`.
            let assert_ctx = self.build_spec_ctx_from_env(env, ret_ty);
            for sp in inline_specs {
                if sp.kind == InlineSpecKind::Assert && sp.line > prev_line && sp.line < stmt_line {
                    out.push(Stmt::Located(
                        self.loc_at(module, sp.line),
                        Box::new(Stmt::Assert(self.desugar_inline_spec(
                            &sp.text,
                            env,
                            &assert_ctx,
                        ))),
                    ));
                }
            }

            let stmt_loc = self.loc_at(module, stmt_line);
            let start_len = out.len();

            if self.is_assert_never_stmt(module, stmt, env) {
                out.push(Stmt::Located(
                    stmt_loc,
                    Box::new(Stmt::Assert("false".into())),
                ));
                return Ok(out);
            }

            let split = self.split_walrus(module, stmt, env)?;
            let stmt = if let Some((assignment, branch)) = &split {
                out.extend(self.lower_method_stmts(
                    module,
                    &[assignment],
                    env,
                    ret_ty,
                    &[],
                    stmt_line,
                    stmt_line,
                    in_loop,
                )?);
                branch
            } else {
                stmt
            };
            let lifted = self.lift_nested_calls(module, stmt, env, &mut out)?;
            let stmt = lifted.as_ref().unwrap_or(stmt);
            if self.python_mode
                && matches!(
                    stmt,
                    py::Stmt::For(_) | py::Stmt::While(_) | py::Stmt::Try(_) | py::Stmt::Match(_)
                )
            {
                invalidate_sequences(env, stmt);
            }
            match stmt {
                py::Stmt::Assert(a) => {
                    let (condition, next) = self.lower_python_assert(module, &a.test, env)?;
                    *env = next;
                    let name = self.fresh_local_name(env, &format!("assert_test_{stmt_line}"));
                    env.declared_in_method.insert(name.clone());
                    out.push(Stmt::VarDecl {
                        var: name.clone(),
                        ty: Some(Type::Bool),
                        val: condition,
                    });
                    out.push(Stmt::Assert(name));
                }
                py::Stmt::Return(ret) => {
                    if let Some(value) = ret.value.as_deref()
                        && let Some((receiver, callee, args, call_ret_ty)) =
                            self.try_lower_direct_method_call(module, value, env, stmt_line)?
                    {
                        if &call_ret_ty != ret_ty {
                            let tmp = self.fresh_local_name(env, "res");
                            out.push(Stmt::MethodCallAssign {
                                var: tmp.clone(),
                                declare: true,
                                receiver: receiver.map(Box::new),
                                callee,
                                args,
                            });
                            let coerced =
                                self.coerce_expr(Expr::Var(tmp), &call_ret_ty, ret_ty, stmt_line)?;
                            out.push(Stmt::Return(coerced));
                        } else {
                            out.push(Stmt::ReturnMethodCall {
                                receiver: receiver.map(Box::new),
                                callee,
                                args,
                            });
                        }
                    } else {
                        let expr = self.lower_return_value(
                            module,
                            ret.value.as_deref(),
                            env,
                            ret_ty,
                            stmt_line,
                        )?;
                        out.push(Stmt::Return(expr));
                    }
                    wrap_stmts_located(&mut out, start_len, &stmt_loc);
                    return Ok(out);
                }
                py::Stmt::Raise(raise_stmt) => {
                    let err_expr =
                        self.lower_raise_expr(module, raise_stmt, env, ret_ty, stmt_line)?;
                    out.push(Stmt::Return(err_expr));
                    wrap_stmts_located(&mut out, start_len, &stmt_loc);
                    return Ok(out);
                }
                py::Stmt::Assign(assign) => {
                    let popped = self.pop_assignment(module, assign, env, &mut out, stmt_line)?;
                    let assign = popped.as_ref().unwrap_or(assign);
                    if assign.targets.len() != 1 {
                        return Err(VerifyError::new(format!(
                            "line {stmt_line}: chained assignments are not supported"
                        )));
                    }
                    match &assign.targets[0] {
                        py::Expr::Name(target_name) => {
                            let target_py = target_name.id.as_str();
                            if target_py == "_" {
                                if let Some((receiver, callee, args, call_ret_ty)) = self
                                    .try_lower_direct_method_call(
                                        module,
                                        &assign.value,
                                        env,
                                        stmt_line,
                                    )?
                                {
                                    let dafny_var = self.fresh_local_name(env, "discard");
                                    env.insert_method_var(
                                        dafny_var.clone(),
                                        dafny_var.clone(),
                                        call_ret_ty,
                                    );
                                    out.push(Stmt::MethodCallAssign {
                                        var: dafny_var,
                                        declare: true,
                                        receiver: receiver.map(Box::new),
                                        callee,
                                        args,
                                    });
                                } else {
                                    let (val_expr, val_ty) = self.lower_bound_value(
                                        module,
                                        &assign.value,
                                        env,
                                        None,
                                        None,
                                    )?;
                                    if !expr_is_total_trivial(&val_expr) {
                                        let dafny_var = self.fresh_local_name(env, "discard");
                                        env.insert_method_var(
                                            dafny_var.clone(),
                                            dafny_var.clone(),
                                            val_ty,
                                        );
                                        out.push(Stmt::VarDecl {
                                            var: dafny_var,
                                            ty: None,
                                            val: val_expr,
                                        });
                                    }
                                }
                            } else if let Some((receiver, callee, args, call_ret_ty)) = self
                                .try_lower_direct_method_call(
                                    module,
                                    &assign.value,
                                    env,
                                    stmt_line,
                                )?
                            {
                                let dafny_var = sanitize_ident(target_py);
                                let declare = !env.declared_in_method.contains(target_py);
                                env.insert_method_var(
                                    target_py.to_string(),
                                    dafny_var.clone(),
                                    call_ret_ty,
                                );
                                out.push(Stmt::MethodCallAssign {
                                    var: dafny_var,
                                    declare,
                                    receiver: receiver.map(Box::new),
                                    callee,
                                    args,
                                });
                            } else if self.try_lower_setdefault_assign(
                                module,
                                target_py,
                                &assign.value,
                                env,
                                &mut out,
                                stmt_line,
                            )? {
                                // lowered `x = d.setdefault(k, default)`
                            } else {
                                let expected =
                                    env.vars.get(target_py).map(|(_, t)| t.clone()).or_else(|| {
                                        collection_hint::infer(
                                            self,
                                            module,
                                            env,
                                            target_py,
                                            &assign.value,
                                            rest,
                                        )
                                    });
                                let (val_expr, val_ty) = self.lower_bound_value(
                                    module,
                                    &assign.value,
                                    env,
                                    expected.as_ref(),
                                    None,
                                )?;
                                let sequence = if self.python_mode
                                    && matches!(val_ty, Type::Seq(_) | Type::Tuple(_))
                                {
                                    self.sequence_class(module, env, &assign.value, &val_expr)
                                } else {
                                    None
                                };
                                let dafny_var = sanitize_ident(target_py);
                                if env.declared_in_method.contains(target_py) {
                                    let target_ty = expected.unwrap_or_else(|| val_ty.clone());
                                    let val_expr =
                                        self.coerce_expr(val_expr, &val_ty, &target_ty, stmt_line)?;
                                    env.clear_narrowing_for(target_py);
                                    out.push(Stmt::Assign {
                                        var: dafny_var,
                                        val: val_expr,
                                    });
                                } else {
                                    let explicit_ty =
                                        needs_explicit_var_type(&val_expr).then(|| val_ty.clone());
                                    env.insert_method_var(
                                        target_py.to_string(),
                                        dafny_var.clone(),
                                        val_ty,
                                    );
                                    out.push(Stmt::VarDecl {
                                        var: dafny_var,
                                        ty: explicit_ty,
                                        val: val_expr,
                                    });
                                }
                                if self.python_mode {
                                    assign_sequence(env, target_py, sequence);
                                }
                            }
                        }
                        py::Expr::Tuple(t) => {
                            if let Some((receiver, callee, args, call_ret_ty)) = self
                                .try_lower_direct_method_call(
                                    module,
                                    &assign.value,
                                    env,
                                    stmt_line,
                                )?
                            {
                                let Type::Tuple(elem_tys) = call_ret_ty else {
                                    return Err(VerifyError::new(format!(
                                        "line {stmt_line}: tuple unpacking requires a tuple return type"
                                    )));
                                };
                                if elem_tys.len() != t.elts.len() {
                                    return Err(VerifyError::new(format!(
                                        "line {stmt_line}: tuple unpacking arity mismatch"
                                    )));
                                }
                                let mut vars = Vec::with_capacity(t.elts.len());
                                for (i, elt) in t.elts.iter().enumerate() {
                                    let py::Expr::Name(n) = elt else {
                                        return Err(VerifyError::new(format!(
                                            "line {stmt_line}: nested tuple unpacking is not supported"
                                        )));
                                    };
                                    let py_n = n.id.as_str();
                                    let dafny_n = if py_n == "_" {
                                        self.fresh_local_name(env, "unused")
                                    } else {
                                        sanitize_ident(py_n)
                                    };
                                    let declare =
                                        py_n == "_" || !env.declared_in_method.contains(py_n);
                                    if py_n != "_" {
                                        env.insert_method_var(
                                            py_n.to_string(),
                                            dafny_n.clone(),
                                            elem_tys[i].clone(),
                                        );
                                    }
                                    vars.push((dafny_n, declare));
                                }
                                out.push(Stmt::MethodCallUnpack {
                                    vars,
                                    receiver: receiver.map(Box::new),
                                    callee,
                                    args,
                                });
                            } else {
                                let (val_expr, val_ty) =
                                    self.lower_expr(module, &assign.value, env, None)?;
                                let Type::Tuple(elem_tys) = val_ty else {
                                    return Err(VerifyError::new(format!(
                                        "line {stmt_line}: tuple unpacking requires a tuple value"
                                    )));
                                };
                                if elem_tys.len() != t.elts.len() {
                                    return Err(VerifyError::new(format!(
                                        "line {stmt_line}: tuple unpacking arity mismatch"
                                    )));
                                }
                                let mut all_fresh = true;
                                let mut names = Vec::with_capacity(t.elts.len());
                                for elt in &t.elts {
                                    let py::Expr::Name(n) = elt else {
                                        return Err(VerifyError::new(format!(
                                            "line {stmt_line}: nested tuple unpacking is not supported"
                                        )));
                                    };
                                    let py_n = n.id.as_str();
                                    if py_n != "_" && env.declared_in_method.contains(py_n) {
                                        all_fresh = false;
                                    }
                                    names.push(py_n);
                                }
                                if all_fresh {
                                    let mut dafny_names = Vec::with_capacity(names.len());
                                    for (i, py_n) in names.into_iter().enumerate() {
                                        let dn = if py_n == "_" {
                                            self.fresh_local_name(env, "unused")
                                        } else {
                                            let dn = sanitize_ident(py_n);
                                            env.insert_method_var(
                                                py_n.to_string(),
                                                dn.clone(),
                                                elem_tys[i].clone(),
                                            );
                                            dn
                                        };
                                        dafny_names.push(dn);
                                    }
                                    out.push(Stmt::TupleUnpackDecl {
                                        vars: dafny_names,
                                        val: val_expr,
                                    });
                                } else {
                                    let tmp = self.fresh_local_name(env, "tup");
                                    out.push(Stmt::VarDecl {
                                        var: tmp.clone(),
                                        ty: None,
                                        val: val_expr,
                                    });
                                    for (i, py_n) in names.into_iter().enumerate() {
                                        if py_n == "_" {
                                            continue;
                                        }
                                        let dn = sanitize_ident(py_n);
                                        let elem_expr = Expr::TupleIndex {
                                            target: Box::new(Expr::Var(tmp.clone())),
                                            index: i,
                                        };
                                        if env.declared_in_method.contains(py_n) {
                                            env.clear_narrowing_for(py_n);
                                            env.sequences.remove(py_n);
                                            out.push(Stmt::Assign {
                                                var: dn,
                                                val: elem_expr,
                                            });
                                        } else {
                                            env.insert_method_var(
                                                py_n.to_string(),
                                                dn.clone(),
                                                elem_tys[i].clone(),
                                            );
                                            out.push(Stmt::VarDecl {
                                                var: dn,
                                                ty: None,
                                                val: elem_expr,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        py::Expr::Subscript(sub) => {
                            let py::Expr::Name(target_name) = sub.value.as_ref() else {
                                return Err(VerifyError::new(format!(
                                    "line {stmt_line}: subscript assignment target must be a local dict or list variable"
                                )));
                            };
                            let target_py = target_name.id.as_str();
                            match env.vars.get(target_py).cloned() {
                                Some((dafny_map, Type::Map(k_ty, v_ty))) => {
                                    let (k_expr, k_actual) =
                                        self.lower_expr(module, &sub.slice, env, Some(&k_ty))?;
                                    let k_expr =
                                        self.coerce_expr(k_expr, &k_actual, &k_ty, stmt_line)?;
                                    let (v_expr, v_actual) = self.lower_bound_value(
                                        module,
                                        &assign.value,
                                        env,
                                        Some(&v_ty),
                                        None,
                                    )?;
                                    let v_expr =
                                        self.coerce_expr(v_expr, &v_actual, &v_ty, stmt_line)?;
                                    out.push(Stmt::Assign {
                                        var: dafny_map.clone(),
                                        val: Expr::MapUpdate {
                                            map: Box::new(Expr::Var(dafny_map)),
                                            key: Box::new(k_expr),
                                            val: Box::new(v_expr),
                                        },
                                    });
                                }
                                Some((dafny_seq, Type::Seq(elem_ty))) => {
                                    if self.python_mode && self.contains_dynamic_object(&elem_ty) {
                                        return Err(self.err_at(
                                            module,
                                            stmt_line,
                                            "cannot mutate a sequence containing opaque values",
                                        ));
                                    }
                                    let idx_expr = if let py::Expr::UnaryOp(u) = sub.slice.as_ref()
                                        && u.op == py::UnaryOp::USub
                                    {
                                        let (pos_e, pos_ty) = self.lower_expr(
                                            module,
                                            &u.operand,
                                            env,
                                            Some(&Type::Int),
                                        )?;
                                        let pos_e = self.coerce_expr(
                                            pos_e,
                                            &pos_ty,
                                            &Type::Int,
                                            stmt_line,
                                        )?;
                                        Expr::BinOp {
                                            op: BinOp::Sub,
                                            left: Box::new(Expr::Len(Box::new(Expr::Var(
                                                dafny_seq.clone(),
                                            )))),
                                            right: Box::new(pos_e),
                                        }
                                    } else {
                                        let (i_e, i_ty) = self.lower_expr(
                                            module,
                                            &sub.slice,
                                            env,
                                            Some(&Type::Int),
                                        )?;
                                        self.coerce_expr(i_e, &i_ty, &Type::Int, stmt_line)?
                                    };
                                    let (v_expr, v_actual) = self.lower_expr(
                                        module,
                                        &assign.value,
                                        env,
                                        Some(&elem_ty),
                                    )?;
                                    let v_expr =
                                        self.coerce_expr(v_expr, &v_actual, &elem_ty, stmt_line)?;
                                    out.push(Stmt::Assign {
                                        var: dafny_seq.clone(),
                                        val: Expr::SeqUpdate {
                                            seq: Box::new(Expr::Var(dafny_seq)),
                                            index: Box::new(idx_expr),
                                            val: Box::new(v_expr),
                                        },
                                    });
                                }
                                _ => {
                                    return Err(VerifyError::new(format!(
                                        "line {stmt_line}: subscript assignment target `{target_py}` must be a local dict or list"
                                    )));
                                }
                            }
                        }
                        _ => {
                            return Err(VerifyError::new(format!(
                                "line {stmt_line}: only simple variable, tuple, or dict-key assignments are supported"
                            )));
                        }
                    }
                }
                py::Stmt::AnnAssign(ann) => {
                    let py::Expr::Name(target_name) = ann.target.as_ref() else {
                        return Err(VerifyError::new(format!(
                            "line {stmt_line}: only simple annotated local bindings are supported"
                        )));
                    };
                    let decl_ty = self.lower_type(module, &ann.annotation)?;
                    let target_py = target_name.id.as_str();
                    if let Some(val_ast) = ann.value.as_deref() {
                        if target_py != "_"
                            && let Some((receiver, callee, args, call_ret_ty)) =
                                self.try_lower_direct_method_call(module, val_ast, env, stmt_line)?
                            && call_ret_ty == decl_ty
                        {
                            let dafny_var = sanitize_ident(target_py);
                            let declare = !env.declared_in_method.contains(target_py);
                            env.insert_method_var(
                                target_py.to_string(),
                                dafny_var.clone(),
                                decl_ty,
                            );
                            out.push(Stmt::MethodCallAssign {
                                var: dafny_var,
                                declare,
                                receiver: receiver.map(Box::new),
                                callee,
                                args,
                            });
                        } else if target_py != "_"
                            && self.try_lower_setdefault_assign(
                                module, target_py, val_ast, env, &mut out, stmt_line,
                            )?
                        {
                            // lowered `x: T = d.setdefault(k, default)`
                        } else {
                            let (val_expr, val_ty) =
                                self.lower_bound_value(module, val_ast, env, Some(&decl_ty), None)?;
                            let val_expr =
                                self.coerce_expr(val_expr, &val_ty, &decl_ty, stmt_line)?;
                            if target_py != "_" {
                                let sequence =
                                    if self.python_mode && matches!(decl_ty, Type::Seq(_)) {
                                        self.sequence_class(module, env, val_ast, &val_expr)
                                    } else {
                                        None
                                    };
                                let dafny_var = sanitize_ident(target_py);
                                if env.declared_in_method.contains(target_py) {
                                    env.clear_narrowing_for(target_py);
                                    out.push(Stmt::Assign {
                                        var: dafny_var,
                                        val: val_expr,
                                    });
                                } else {
                                    env.insert_method_var(
                                        target_py.to_string(),
                                        dafny_var.clone(),
                                        decl_ty.clone(),
                                    );
                                    out.push(Stmt::VarDecl {
                                        var: dafny_var,
                                        ty: Some(decl_ty),
                                        val: val_expr,
                                    });
                                }
                                if self.python_mode {
                                    assign_sequence(env, target_py, sequence);
                                }
                            } else if !expr_is_total_trivial(&val_expr) {
                                let dafny_var = self.fresh_local_name(env, "discard");
                                env.insert_method_var(
                                    dafny_var.clone(),
                                    dafny_var.clone(),
                                    decl_ty.clone(),
                                );
                                out.push(Stmt::VarDecl {
                                    var: dafny_var,
                                    ty: Some(decl_ty),
                                    val: val_expr,
                                });
                            }
                        }
                    } else if target_py != "_" && !env.declared_in_method.contains(target_py) {
                        let dafny_var = sanitize_ident(target_py);
                        env.insert_method_var(
                            target_py.to_string(),
                            dafny_var.clone(),
                            decl_ty.clone(),
                        );
                        out.push(Stmt::VarDeclUninit {
                            var: dafny_var,
                            ty: decl_ty,
                        });
                    }
                }
                py::Stmt::AugAssign(aug) => {
                    let py::Expr::Name(target_name) = aug.target.as_ref() else {
                        return Err(VerifyError::new(format!(
                            "line {stmt_line}: augmented assignment target must be a simple variable"
                        )));
                    };
                    let target_py = target_name.id.as_str();
                    let Some((dafny_var, target_ty)) = env.vars.get(target_py).cloned() else {
                        return Err(VerifyError::new(format!(
                            "line {stmt_line}: variable `{target_py}` used in augmented assignment before declaration"
                        )));
                    };
                    if self.python_mode && matches!(target_ty, Type::Seq(_) | Type::Set(_)) {
                        mutations::augmented(self, module, stmt.range(), &target_ty)?;
                    }
                    let boolean = self.python_mode && target_ty == Type::Bool;
                    let op = match aug.op {
                        py::Operator::BitOr if boolean => BinOp::Or,
                        py::Operator::BitAnd if boolean => BinOp::And,
                        py::Operator::BitXor if boolean => BinOp::Ne,
                        py::Operator::Add => BinOp::Add,
                        py::Operator::Sub => BinOp::Sub,
                        py::Operator::Mult => BinOp::Mul,
                        _ => {
                            return Err(VerifyError::new(format!(
                                "line {stmt_line}: unsupported augmented assignment operator"
                            )));
                        }
                    };
                    let rhs_expr = if matches!(op, BinOp::And | BinOp::Or | BinOp::Ne) {
                        let (rhs, ty) =
                            self.lower_bound_value(module, &aug.value, env, None, None)?;
                        if ty != Type::Bool || !boolean_alternatives(&aug.value, env, false) {
                            return Err(VerifyError::new(format!(
                                "line {stmt_line}: boolean augmented assignment requires boolean operands"
                            )));
                        }
                        // Unlike Dafny && and ||, Python bitwise operations always
                        // evaluate the RHS, including its proof obligations.
                        let name = self.fresh_local_name(env, &format!("bit_rhs_{stmt_line}"));
                        env.declared_in_method.insert(name.clone());
                        out.push(Stmt::VarDecl {
                            var: name.clone(),
                            ty: Some(Type::Bool),
                            val: rhs,
                        });
                        Expr::Var(name)
                    } else if target_ty == Type::Date
                        && matches!(aug.op, py::Operator::Add | py::Operator::Sub)
                    {
                        if let Some(td_expr) = self.try_lower_timedelta_for(
                            module, &aug.value, &target_ty, env, stmt_line,
                        )? {
                            td_expr
                        } else {
                            let (rhs_e, rhs_ty) =
                                self.lower_expr(module, &aug.value, env, Some(&Type::TimeDelta))?;
                            if rhs_ty == Type::TimeDelta {
                                Expr::TimeDeltaDays(Box::new(rhs_e))
                            } else {
                                self.coerce_expr(rhs_e, &rhs_ty, &target_ty, stmt_line)?
                            }
                        }
                    } else if target_ty == Type::DateTime
                        && matches!(aug.op, py::Operator::Add | py::Operator::Sub)
                    {
                        let (rhs_e, rhs_ty) =
                            self.lower_expr(module, &aug.value, env, Some(&Type::TimeDelta))?;
                        self.coerce_expr(rhs_e, &rhs_ty, &Type::TimeDelta, stmt_line)?
                    } else {
                        let (rhs_e, rhs_ty) =
                            self.lower_expr(module, &aug.value, env, Some(&target_ty))?;
                        self.coerce_expr(rhs_e, &rhs_ty, &target_ty, stmt_line)?
                    };
                    env.clear_narrowing_for(target_py);
                    out.push(Stmt::Assign {
                        var: dafny_var.clone(),
                        val: Expr::BinOp {
                            op,
                            left: Box::new(Expr::Var(dafny_var)),
                            right: Box::new(rhs_expr),
                        },
                    });
                }
                py::Stmt::Expr(e) => {
                    if matches!(e.value.as_ref(), py::Expr::StringLiteral(_)) {
                        // Skip docstring
                    } else if let py::Expr::Call(call) = e.value.as_ref()
                        && let py::Expr::Attribute(attr) = call.func.as_ref()
                        && matches!(attr.attr.as_str(), "append" | "extend")
                        && call.arguments.args.len() == 1
                        && call.arguments.keywords.is_empty()
                        && let py::Expr::Name(list_name) = attr.value.as_ref()
                    {
                        let list_py = list_name.id.as_str();
                        let Some((dafny_list, Type::Seq(elem_ty))) = env.vars.get(list_py).cloned()
                        else {
                            return Err(VerifyError::new(format!(
                                "line {stmt_line}: `.append(...)` target `{list_py}` must be a local sequence"
                            )));
                        };
                        let items = self.list_items(module, call, env, &elem_ty, stmt_line)?;
                        out.push(Stmt::Assign {
                            var: dafny_list.clone(),
                            val: Expr::BinOp {
                                op: BinOp::Add,
                                left: Box::new(Expr::Var(dafny_list)),
                                right: Box::new(items),
                            },
                        });
                    } else if let py::Expr::Call(call) = e.value.as_ref()
                        && let py::Expr::Attribute(attr) = call.func.as_ref()
                        && attr.attr.as_str() == "add"
                        && call.arguments.args.len() == 1
                        && call.arguments.keywords.is_empty()
                        && let py::Expr::Name(set_name) = attr.value.as_ref()
                    {
                        let set_py = set_name.id.as_str();
                        let Some((dafny_set, Type::Set(elem_ty))) = env.vars.get(set_py).cloned()
                        else {
                            return Err(VerifyError::new(format!(
                                "line {stmt_line}: `.add(...)` target `{set_py}` must be a local set"
                            )));
                        };
                        let (item_expr, item_ty) =
                            self.lower_expr(module, &call.arguments.args[0], env, Some(&elem_ty))?;
                        let item_expr =
                            self.coerce_expr(item_expr, &item_ty, &elem_ty, stmt_line)?;
                        out.push(Stmt::Assign {
                            var: dafny_set.clone(),
                            val: Expr::BinOp {
                                op: BinOp::SetUnion,
                                left: Box::new(Expr::Var(dafny_set)),
                                right: Box::new(Expr::SetLit(vec![item_expr])),
                            },
                        });
                    } else if let py::Expr::Call(call) = e.value.as_ref()
                        && let py::Expr::Attribute(attr) = call.func.as_ref()
                        && attr.attr.as_str() == "update"
                        && !call.arguments.args.is_empty()
                        && call.arguments.keywords.is_empty()
                        && let py::Expr::Name(set_name) = attr.value.as_ref()
                        && let Some((dafny_set, Type::Set(elem_ty))) =
                            env.vars.get(set_name.id.as_str()).cloned()
                    {
                        let mut acc = Expr::Var(dafny_set.clone());
                        for arg in &call.arguments.args {
                            let (raw, raw_ty) = if self.python_mode
                                && let py::Expr::Generator(g) = arg
                            {
                                if call.arguments.args.len() != 1
                                    || !set_projection(self, g, env, &elem_ty)
                                {
                                    return Err(self.err_at(
                                        module,
                                        stmt_line,
                                        "set.update requires a single hashable sequence projection",
                                    ));
                                }
                                self.generator_sequence(module, g, env, stmt_line)?
                            } else {
                                self.lower_expr(module, arg, env, None)?
                            };
                            let (other_expr, other_ty) =
                                self.coerce_tuple_to_seq_if_unifiable(raw, raw_ty, stmt_line)?;
                            let other_set = match other_ty {
                                Type::Set(ref o_elem) if o_elem == &elem_ty => other_expr,
                                Type::Seq(ref o_elem) if o_elem == &elem_ty => {
                                    Expr::SeqToSet(Box::new(other_expr))
                                }
                                Type::Map(ref k_ty, _) if k_ty == &elem_ty => {
                                    Expr::MapKeys(Box::new(other_expr))
                                }
                                _ if matches!(&other_expr, Expr::SeqLit(v) if v.is_empty())
                                    || matches!(&other_expr, Expr::SetLit(v) if v.is_empty()) =>
                                {
                                    Expr::SetLit(Vec::new())
                                }
                                _ => {
                                    return Err(self.err_at(
                                        module,
                                        stmt_line,
                                        format!(
                                            "`.update(...)` argument type `{}` is incompatible with `set<{}>`",
                                            other_ty.dafny_name(),
                                            elem_ty.dafny_name()
                                        ),
                                    ));
                                }
                            };
                            acc = Expr::BinOp {
                                op: BinOp::SetUnion,
                                left: Box::new(acc),
                                right: Box::new(other_set),
                            };
                        }
                        out.push(Stmt::Assign {
                            var: dafny_set,
                            val: acc,
                        });
                    } else if self
                        .try_lower_setdefault_stmt(module, &e.value, env, &mut out, stmt_line)?
                    {
                        // lowered `d.setdefault(k, default)[.append(v)|.add(v)]`
                    } else if let Some((receiver, callee, args, m_ret)) =
                        self.try_lower_direct_method_call(module, &e.value, env, stmt_line)?
                    {
                        match m_ret {
                            Type::Result(ref ok_ty, _) if **ok_ty == Type::Unit => {
                                let r_var = self.fresh_local_name(env, "guard_r");
                                env.declared_in_method.insert(r_var.clone());
                                out.push(Stmt::MethodCallAssign {
                                    var: r_var.clone(),
                                    declare: true,
                                    receiver: receiver.map(Box::new),
                                    callee,
                                    args,
                                });
                                out.push(Stmt::If {
                                    cond: Expr::FieldAccess {
                                        target: Box::new(Expr::Var(r_var.clone())),
                                        field: "Err?".into(),
                                    },
                                    then_body: vec![Stmt::Return(Expr::Err(Box::new(
                                        Expr::FieldAccess {
                                            target: Box::new(Expr::Var(r_var)),
                                            field: "error".into(),
                                        },
                                    )))],
                                    else_body: Vec::new(),
                                });
                            }
                            Type::Unit => {
                                let r_var = self.fresh_local_name(env, "unit_r");
                                env.declared_in_method.insert(r_var.clone());
                                out.push(Stmt::MethodCallAssign {
                                    var: r_var,
                                    declare: true,
                                    receiver: receiver.map(Box::new),
                                    callee,
                                    args,
                                });
                            }
                            other => {
                                return Err(self.err_node(
                                    module,
                                    stmt.range(),
                                    format!(
                                        "unsupported bare method call statement returning `{}`",
                                        other.dafny_name()
                                    ),
                                ));
                            }
                        }
                    } else if matches!(e.value.as_ref(), py::Expr::Call(_)) {
                        let (call_expr, call_ty) = self.lower_expr(module, &e.value, env, None)?;
                        match call_ty {
                            Type::Result(ref ok_ty, _) if **ok_ty == Type::Unit => {
                                let r_var = self.fresh_local_name(env, "guard_r");
                                env.declared_in_method.insert(r_var.clone());
                                out.push(Stmt::VarDecl {
                                    var: r_var.clone(),
                                    ty: None,
                                    val: call_expr,
                                });
                                out.push(Stmt::If {
                                    cond: Expr::FieldAccess {
                                        target: Box::new(Expr::Var(r_var.clone())),
                                        field: "Err?".into(),
                                    },
                                    then_body: vec![Stmt::Return(Expr::Err(Box::new(
                                        Expr::FieldAccess {
                                            target: Box::new(Expr::Var(r_var)),
                                            field: "error".into(),
                                        },
                                    )))],
                                    else_body: Vec::new(),
                                });
                            }
                            Type::Unit => {
                                // Calling a validator must discharge its preconditions.
                                let var = self.fresh_local_name(env, "unit_r");
                                env.declared_in_method.insert(var.clone());
                                out.push(Stmt::VarDecl {
                                    var,
                                    ty: None,
                                    val: call_expr,
                                });
                            }
                            other => {
                                return Err(self.err_node(
                                    module,
                                    stmt.range(),
                                    format!(
                                        "unsupported bare call expression statement returning `{}` in method lowering",
                                        other.dafny_name()
                                    ),
                                ));
                            }
                        }
                    } else {
                        return Err(self.err_node(
                            module,
                            stmt.range(),
                            "unsupported expression statement in method lowering",
                        ));
                    }
                }
                py::Stmt::If(if_stmt) => {
                    let consumed_rest = self.lower_method_if(
                        module,
                        if_stmt,
                        rest,
                        env,
                        ret_ty,
                        inline_specs,
                        stmt_line,
                        block_end_line,
                        in_loop,
                        &mut out,
                    )?;
                    if consumed_rest {
                        return Ok(out);
                    }
                    if self.python_mode {
                        invalidate_sequences(env, stmt);
                    }
                }
                py::Stmt::Try(try_stmt) => {
                    self.lower_method_try(
                        module,
                        try_stmt,
                        env,
                        ret_ty,
                        inline_specs,
                        stmt_line,
                        stmt_end_line,
                        in_loop,
                        &mut out,
                    )?;
                }
                py::Stmt::Match(match_stmt) => {
                    let stmt_node = self.lower_method_match(
                        module,
                        match_stmt,
                        env,
                        ret_ty,
                        inline_specs,
                        stmt_line,
                        in_loop,
                    )?;
                    out.extend(stmt_node);
                }
                py::Stmt::For(for_stmt) => {
                    self.lower_method_for(
                        module,
                        for_stmt,
                        env,
                        ret_ty,
                        inline_specs,
                        prev_line,
                        stmt_line,
                        stmt_end_line,
                        &mut out,
                    )?;
                }
                py::Stmt::While(while_stmt) => {
                    self.lower_method_while(
                        module,
                        while_stmt,
                        env,
                        ret_ty,
                        inline_specs,
                        prev_line,
                        stmt_line,
                        stmt_end_line,
                        &mut out,
                    )?;
                }
                py::Stmt::Break(_) => {
                    out.push(Stmt::Break);
                    return Ok(out);
                }
                py::Stmt::Continue(_) => {
                    // Handled by `lower_method_if` continuation; a bare trailing `continue`
                    // simply finishes the current loop iteration so `i := i + 1` runs.
                    return Ok(out);
                }
                py::Stmt::Pass(_) => {}
                _ => {
                    return Err(self.err_node(
                        module,
                        stmt.range(),
                        "unsupported Python statement in method lowering",
                    ));
                }
            }

            if let Some((
                Stmt::While {
                    cond,
                    body,
                    invariants,
                    invariant_locs,
                    ..
                },
                before,
            )) = out.split_last_mut()
                && matches!(stmt, py::Stmt::For(_) | py::Stmt::While(_))
            {
                let guard = match &*cond {
                    Expr::BinOp {
                        op: BinOp::And,
                        left,
                        ..
                    } if self.python_mode => left.as_ref(),
                    other => other,
                };
                let inferred = inferred_invariants(before, guard, body).unwrap_or_default();
                let row = row_length(before, body);
                let buckets = if self.python_mode {
                    let mut checks = mutations::map_invariants(stmt, env);
                    checks.extend(bucket_relation::infer(self, stmt, env));
                    checks
                } else {
                    Default::default()
                };
                // Accumulators that only grow by appends keep the same record
                // refinements the signature requires and ensures. These are
                // candidates: Dafny checks entry and preservation (each append
                // must establish them via the constructor's checked guard).
                let mut sequences: Vec<(String, Type)> = env
                    .vars
                    .values()
                    .filter(|(_, ty)| matches!(ty, Type::Seq(_)))
                    .cloned()
                    .collect();
                sequences.sort_by(|a, b| a.0.cmp(&b.0));
                sequences.dedup_by(|a, b| a.0 == b.0);
                let mut records = Vec::new();
                for (name, ty) in sequences {
                    if appends_only(body, &name) == Some(true) {
                        records.extend(self.record_refinements(&ty, &name, &mut HashSet::new())?);
                    }
                }
                for candidate in inferred
                    .into_iter()
                    .chain(row)
                    .chain(buckets)
                    .chain(records)
                {
                    if !invariants.iter().any(|inv| inv.trim() == candidate) {
                        invariants.push(candidate);
                        invariant_locs.push(Some(stmt_loc.clone()));
                    }
                }
            }
            wrap_stmts_located(&mut out, start_len, &stmt_loc);

            prev_line = stmt_end_line;
            idx += 1;
        }

        // Emit any trailing `#@ assert` inside this block after the last statement.
        let trailing_ctx = self.build_spec_ctx_from_env(env, ret_ty);
        for sp in inline_specs {
            if sp.kind == InlineSpecKind::Assert && sp.line > prev_line && sp.line <= block_end_line
            {
                out.push(Stmt::Located(
                    self.loc_at(module, sp.line),
                    Box::new(Stmt::Assert(self.desugar_inline_spec(
                        &sp.text,
                        env,
                        &trailing_ctx,
                    ))),
                ));
            }
        }

        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_if(
        &mut self,
        module: &str,
        if_stmt: &py::StmtIf,
        rest: &[&py::Stmt],
        env: &mut LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        stmt_line: usize,
        block_end_line: usize,
        in_loop: bool,
        out: &mut Vec<Stmt>,
    ) -> Result<bool, VerifyError> {
        let has_continue_branch = in_loop && if_has_top_level_continue(if_stmt) && !rest.is_empty();

        let cond_expr = self.lower_as_bool(module, &if_stmt.test, env)?;
        let pos_some = extract_positive_some(&if_stmt.test);
        let neg_some = extract_negative_some(&if_stmt.test);

        let mut then_env = env.with_narrowed(&pos_some);
        self.apply_isinstance_narrowing(module, &if_stmt.test, env, &mut then_env)?;
        let mut else_env = env.with_narrowed(&neg_some);
        self.apply_negative_isinstance_narrowing(module, &if_stmt.test, env, &mut else_env)?;

        let then_stmts: Vec<&py::Stmt> = if_stmt.body.iter().collect();
        let then_end = if_stmt
            .body
            .last()
            .map(|s| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(s.range().end().to_usize())
            })
            .unwrap_or(stmt_line);
        let then_continues = branch_ends_with_continue(&then_stmts);
        let then_returns = branch_definitely_returns(&then_stmts);
        let then_exits = then_returns || branch_ends_with_break(&then_stmts);

        let then_body = if has_continue_branch && !then_continues && !then_exits {
            let mut combined = then_stmts;
            combined.extend_from_slice(rest);
            self.lower_method_stmts(
                module,
                &combined,
                &mut then_env,
                ret_ty,
                inline_specs,
                stmt_line,
                block_end_line,
                in_loop,
            )?
        } else {
            self.lower_method_stmts(
                module,
                &then_stmts,
                &mut then_env,
                ret_ty,
                inline_specs,
                stmt_line,
                then_end,
                in_loop,
            )?
        };

        let else_body = self.lower_method_elif_else(
            module,
            &if_stmt.elif_else_clauses,
            if has_continue_branch { rest } else { &[] },
            &mut else_env,
            ret_ty,
            inline_specs,
            then_end,
            block_end_line,
            in_loop,
            has_continue_branch,
        )?;

        out.push(Stmt::If {
            cond: cond_expr,
            then_body,
            else_body,
        });

        // If `then` definitely returns/breaks and there are no elif/else clauses, propagate
        // `neg_some` & negative isinstance narrowing into `env` for remaining statements.
        if !has_continue_branch && then_exits && if_stmt.elif_else_clauses.is_empty() {
            let mut next_env = env.with_narrowed(&neg_some);
            self.apply_negative_isinstance_narrowing(module, &if_stmt.test, env, &mut next_env)?;
            *env = next_env;
        }

        Ok(has_continue_branch)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_elif_else(
        &mut self,
        module: &str,
        clauses: &[py::ElifElseClause],
        rest: &[&py::Stmt],
        env: &mut LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        prev_line: usize,
        block_end_line: usize,
        in_loop: bool,
        has_continue_branch: bool,
    ) -> Result<Vec<Stmt>, VerifyError> {
        let Some((first, tail)) = clauses.split_first() else {
            if has_continue_branch && !rest.is_empty() {
                return self.lower_method_stmts(
                    module,
                    rest,
                    env,
                    ret_ty,
                    inline_specs,
                    prev_line,
                    block_end_line,
                    in_loop,
                );
            }
            return Ok(Vec::new());
        };

        let clause_line = self
            .loader
            .get(module)
            .line_index
            .line_of(first.range().start().to_usize());
        let clause_end = first
            .body
            .last()
            .map(|s| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(s.range().end().to_usize())
            })
            .unwrap_or(clause_line);
        let body_stmts: Vec<&py::Stmt> = first.body.iter().collect();
        let body_continues = branch_ends_with_continue(&body_stmts);
        let body_returns = branch_definitely_returns(&body_stmts);

        if let Some(test) = &first.test {
            let cond_expr = self.lower_as_bool(module, test, env)?;
            let pos_some = extract_positive_some(test);
            let neg_some = extract_negative_some(test);
            let mut then_env = env.with_narrowed(&pos_some);
            self.apply_isinstance_narrowing(module, test, env, &mut then_env)?;
            let mut next_env = env.with_narrowed(&neg_some);

            let then_body = if has_continue_branch && !body_continues && !body_returns {
                let mut combined = body_stmts;
                combined.extend_from_slice(rest);
                self.lower_method_stmts(
                    module,
                    &combined,
                    &mut then_env,
                    ret_ty,
                    inline_specs,
                    clause_line,
                    block_end_line,
                    in_loop,
                )?
            } else {
                self.lower_method_stmts(
                    module,
                    &body_stmts,
                    &mut then_env,
                    ret_ty,
                    inline_specs,
                    clause_line,
                    clause_end,
                    in_loop,
                )?
            };

            let else_body = self.lower_method_elif_else(
                module,
                tail,
                rest,
                &mut next_env,
                ret_ty,
                inline_specs,
                clause_end,
                block_end_line,
                in_loop,
                has_continue_branch,
            )?;

            Ok(vec![Stmt::If {
                cond: cond_expr,
                then_body,
                else_body,
            }])
        } else {
            let mut branch_env = env.clone();
            if has_continue_branch && !body_continues && !body_returns {
                let mut combined = body_stmts;
                combined.extend_from_slice(rest);
                self.lower_method_stmts(
                    module,
                    &combined,
                    &mut branch_env,
                    ret_ty,
                    inline_specs,
                    clause_line,
                    block_end_line,
                    in_loop,
                )
            } else {
                self.lower_method_stmts(
                    module,
                    &body_stmts,
                    &mut branch_env,
                    ret_ty,
                    inline_specs,
                    clause_line,
                    clause_end,
                    in_loop,
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_match(
        &mut self,
        module: &str,
        match_stmt: &py::StmtMatch,
        env: &LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        stmt_line: usize,
        in_loop: bool,
    ) -> Result<Vec<Stmt>, VerifyError> {
        let (subj_expr, subj_ty) =
            self.lower_bound_value(module, &match_stmt.subject, env, None, None)?;
        let subj_path = expr_path(&match_stmt.subject);

        if let Type::Enum(ref enum_name) = subj_ty
            && self.can_lower_as_enum_match(module, enum_name, &match_stmt.cases)?
        {
            let mut arms = Vec::new();
            for case in &match_stmt.cases {
                let case_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(case.range().start().to_usize());
                let case_end = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(case.range().end().to_usize());
                let body_stmts: Vec<&py::Stmt> = case.body.iter().collect();
                // Dafny checks exhaustiveness of native matches and rejects
                // redundant wildcards. Retain the obligation for partial matches.
                if is_wildcard_pattern(&case.pattern)
                    && body_stmts.len() == 1
                    && self.is_assert_never_stmt(module, body_stmts[0], env)
                    && arms.len() == self.enums[self.enum_indices[enum_name]].members.len()
                {
                    continue;
                }
                let pats = self.lower_enum_match_patterns(enum_name, &case.pattern)?;
                let mut arm_env = env.clone();
                let body = self.lower_method_stmts(
                    module,
                    &body_stmts,
                    &mut arm_env,
                    ret_ty,
                    inline_specs,
                    case_line,
                    case_end,
                    in_loop,
                )?;
                for pat in pats {
                    arms.push((pat, body.clone()));
                }
            }
            return Ok(vec![Stmt::Match {
                scrutinee: subj_expr,
                arms,
            }]);
        }

        if let Type::Option(ref inner) = subj_ty
            && let Type::Enum(ref enum_name) = **inner
            && self.can_lower_as_option_enum_match(module, enum_name, &match_stmt.cases)?
        {
            let mut arms = Vec::new();
            for case in &match_stmt.cases {
                let case_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(case.range().start().to_usize());
                let case_end = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(case.range().end().to_usize());
                let body_stmts: Vec<&py::Stmt> = case.body.iter().collect();
                // Dafny checks exhaustiveness of native matches and rejects
                // redundant wildcards. Retain the obligation for partial matches.
                if is_wildcard_pattern(&case.pattern)
                    && body_stmts.len() == 1
                    && self.is_assert_never_stmt(module, body_stmts[0], env)
                    && arms.len() == self.enums[self.enum_indices[enum_name]].members.len() + 1
                {
                    continue;
                }
                let pats = self.lower_option_enum_match_patterns(enum_name, &case.pattern)?;
                let all_some = !pats.is_empty()
                    && pats
                        .iter()
                        .all(|p| matches!(p, MatchPattern::CtorBind(c, _) if c == "Some"));
                let mut arm_env = if all_some && let Some(ref p) = subj_path {
                    let mut s = HashSet::new();
                    s.insert(p.clone());
                    env.with_narrowed(&s)
                } else {
                    env.clone()
                };
                let body = self.lower_method_stmts(
                    module,
                    &body_stmts,
                    &mut arm_env,
                    ret_ty,
                    inline_specs,
                    case_line,
                    case_end,
                    in_loop,
                )?;
                for pat in pats {
                    arms.push((pat, body.clone()));
                }
            }
            return Ok(vec![Stmt::Match {
                scrutinee: subj_expr,
                arms,
            }]);
        }

        let mut prefix = Vec::new();
        let scrut_expr = if is_cheap_scrutinee(&subj_expr) {
            subj_expr
        } else {
            let tmp = self.fresh_local_name(env, "scrut");
            prefix.push(Stmt::VarDecl {
                var: tmp.clone(),
                ty: None,
                val: subj_expr,
            });
            Expr::Var(tmp)
        };

        let exhaustive_union = if let Type::Union(ref u_name) = subj_ty
            && let Some(&uidx) = self.union_indices.get(u_name)
        {
            let mut covered: HashSet<String> = HashSet::new();
            for c in &match_stmt.cases {
                if c.guard.is_none() {
                    collect_unconstrained_class_patterns(&c.pattern, &mut covered);
                }
            }
            self.unions[uidx]
                .member_types
                .iter()
                .all(|m| matches!(m, Type::Dataclass(dc) if covered.contains(dc)))
        } else {
            false
        };

        let stmts = self.lower_method_match_cases(
            module,
            &scrut_expr,
            &subj_ty,
            subj_path.as_deref(),
            &match_stmt.cases,
            env,
            ret_ty,
            inline_specs,
            stmt_line,
            in_loop,
            exhaustive_union,
        )?;
        prefix.extend(stmts);
        Ok(prefix)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_try(
        &mut self,
        module: &str,
        try_stmt: &py::StmtTry,
        env: &mut LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        stmt_line: usize,
        stmt_end_line: usize,
        in_loop: bool,
        out: &mut Vec<Stmt>,
    ) -> Result<(), VerifyError> {
        self.check_value_handler(module, try_stmt, env, stmt_line)?;
        if !try_stmt.finalbody.is_empty() {
            return Err(VerifyError::new(format!(
                "line {stmt_line}: `try ... finally` is not supported"
            )));
        }
        if !try_stmt.orelse.is_empty() {
            return Err(VerifyError::new(format!(
                "line {stmt_line}: `try ... else` is not supported"
            )));
        }
        if try_stmt.body.len() == 1 && try_stmt.handlers.len() == 1 {
            let uuid_pattern: Option<(Option<String>, &py::Expr)> = match &try_stmt.body[0] {
                py::Stmt::Return(py::StmtReturn {
                    value: Some(ret_val),
                    ..
                }) => match ret_val.as_ref() {
                    py::Expr::Call(call) if self.is_uuid_ctor_call(module, call, env)? => {
                        Some((None, &call.arguments.args[0]))
                    }
                    _ => None,
                },
                py::Stmt::Assign(a) if a.targets.len() == 1 => {
                    match (&a.targets[0], a.value.as_ref()) {
                        (py::Expr::Name(tn), py::Expr::Call(call))
                            if self.is_uuid_ctor_call(module, call, env)? =>
                        {
                            Some((Some(tn.id.as_str().to_string()), &call.arguments.args[0]))
                        }
                        _ => None,
                    }
                }
                py::Stmt::AnnAssign(a) => match (a.target.as_ref(), a.value.as_deref()) {
                    (py::Expr::Name(tn), Some(py::Expr::Call(call)))
                        if self.is_uuid_ctor_call(module, call, env)? =>
                    {
                        Some((Some(tn.id.as_str().to_string()), &call.arguments.args[0]))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((bind_py_name, arg_ast)) = uuid_pattern {
                let (arg_e, arg_ty) = self.lower_expr(module, arg_ast, env, None)?;
                let parse_expr = if arg_ty == Type::Uuid {
                    Expr::Some(Box::new(arg_e))
                } else {
                    let arg_s = self.coerce_expr(arg_e, &arg_ty, &Type::Str, stmt_line)?;
                    Expr::ParseUuid(Box::new(arg_s))
                };
                let py::ExceptHandler::ExceptHandler(handler) = &try_stmt.handlers[0];
                let handler_line = self
                    .loader
                    .get(module)
                    .line_index
                    .line_of(handler.range().start().to_usize());
                let handler_stmts: Vec<&py::Stmt> = handler.body.iter().collect();
                let mut handler_env = env.clone();
                let lowered_handler = self.lower_method_stmts(
                    module,
                    &handler_stmts,
                    &mut handler_env,
                    ret_ty,
                    inline_specs,
                    handler_line,
                    stmt_end_line,
                    in_loop,
                )?;
                let tmp = self.fresh_local_name(env, "parsed_uuid");
                out.push(Stmt::VarDecl {
                    var: tmp.clone(),
                    ty: None,
                    val: parse_expr,
                });
                let none_cond = Expr::OptionIsNone(Box::new(Expr::Var(tmp.clone())));
                match bind_py_name {
                    None => {
                        let ok_ret = self.coerce_expr(
                            Expr::OptionValue(Box::new(Expr::Var(tmp))),
                            &Type::Uuid,
                            ret_ty,
                            stmt_line,
                        )?;
                        out.push(Stmt::If {
                            cond: none_cond,
                            then_body: lowered_handler,
                            else_body: vec![Stmt::Return(ok_ret)],
                        });
                    }
                    Some(py_var) => {
                        out.push(Stmt::If {
                            cond: none_cond,
                            then_body: lowered_handler,
                            else_body: Vec::new(),
                        });
                        if py_var != "_" {
                            let val_expr = Expr::OptionValue(Box::new(Expr::Var(tmp)));
                            if let Some((existing_dafny, _)) = env.vars.get(&py_var).cloned() {
                                env.insert_method_var(py_var, existing_dafny.clone(), Type::Uuid);
                                out.push(Stmt::Assign {
                                    var: existing_dafny,
                                    val: val_expr,
                                });
                            } else {
                                let dafny_var = sanitize_ident(&py_var);
                                env.insert_method_var(py_var, dafny_var.clone(), Type::Uuid);
                                out.push(Stmt::VarDecl {
                                    var: dafny_var,
                                    ty: None,
                                    val: val_expr,
                                });
                            }
                        }
                    }
                }
                return Ok(());
            }
        }
        Err(VerifyError::new(format!(
            "line {stmt_line}: unsupported `try`/`except` pattern in imperative method lowering"
        )))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_match_cases(
        &mut self,
        module: &str,
        scrut_expr: &Expr,
        subj_ty: &Type,
        subj_path: Option<&str>,
        cases: &[py::MatchCase],
        env: &LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        _prev_line: usize,
        in_loop: bool,
        exhaustive_union: bool,
    ) -> Result<Vec<Stmt>, VerifyError> {
        let Some((first, tail)) = cases.split_first() else {
            if self.verified_profile {
                return Ok(vec![Stmt::Assert("false".into())]);
            }
            return Ok(Vec::new());
        };
        let case_line = self
            .loader
            .get(module)
            .line_index
            .line_of(first.range().start().to_usize());
        let case_end = self
            .loader
            .get(module)
            .line_index
            .line_of(first.range().end().to_usize());

        let (pat_cond, mut branch_env, pat_bindings) = self.lower_match_pattern(
            module,
            &first.pattern,
            scrut_expr,
            subj_ty,
            subj_path,
            env,
            case_line,
        )?;
        let full_cond = if let Some(guard) = &first.guard {
            let mut guard_expr = self.lower_as_bool(module, guard, &branch_env)?;
            for (var, val) in pat_bindings.iter().rev() {
                guard_expr = subst_expr(&guard_expr, var, val);
            }
            match pat_cond {
                Some(pc) => Some(Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(pc),
                    right: Box::new(guard_expr),
                }),
                None => Some(guard_expr),
            }
        } else {
            pat_cond
        };

        let mut arm_stmts = Vec::new();
        for (var, val) in pat_bindings {
            branch_env.declared_in_method.insert(var.clone());
            arm_stmts.push(Stmt::VarDecl { var, ty: None, val });
        }
        let body_stmts: Vec<&py::Stmt> = first.body.iter().collect();
        let lowered_body = self.lower_method_stmts(
            module,
            &body_stmts,
            &mut branch_env,
            ret_ty,
            inline_specs,
            case_line,
            case_end,
            in_loop,
        )?;
        arm_stmts.extend(lowered_body);

        let tail_is_unreachable = tail.is_empty() && exhaustive_union;

        if full_cond.is_none() || (tail_is_unreachable && first.guard.is_none()) {
            return Ok(arm_stmts);
        }

        let else_body = self.lower_method_match_cases(
            module,
            scrut_expr,
            subj_ty,
            subj_path,
            tail,
            env,
            ret_ty,
            inline_specs,
            case_end,
            in_loop,
            exhaustive_union,
        )?;
        Ok(vec![Stmt::If {
            cond: full_cond.unwrap(),
            then_body: arm_stmts,
            else_body,
        }])
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_for(
        &mut self,
        module: &str,
        for_stmt: &py::StmtFor,
        env: &mut LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        prev_line: usize,
        stmt_line: usize,
        stmt_end_line: usize,
        out: &mut Vec<Stmt>,
    ) -> Result<(), VerifyError> {
        let first_body_line = for_stmt
            .body
            .first()
            .map(|s| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(s.range().start().to_usize())
            })
            .unwrap_or(stmt_end_line + 1);

        // Collect `#@ invariant` and `#@ decreases` placed immediately before `for`
        // or at the top of the `for` body before the first body statement.
        let mut user_invariants = Vec::new();
        let mut user_inv_locs = Vec::new();
        let mut user_decreases = Vec::new();
        let mut user_dec_locs = Vec::new();
        let loop_spec_ctx = self.build_spec_ctx_from_env(env, ret_ty);
        for sp in inline_specs {
            let in_header = (sp.line > prev_line && sp.line < stmt_line)
                || (sp.line > stmt_line && sp.line < first_body_line);
            if !in_header {
                continue;
            }
            match sp.kind {
                InlineSpecKind::Invariant => {
                    user_invariants.push(self.desugar_inline_spec(&sp.text, env, &loop_spec_ctx));
                    user_inv_locs.push(Some(self.loc_at(module, sp.line)));
                }
                InlineSpecKind::Decreases => {
                    user_decreases.push(self.desugar_inline_spec(&sp.text, env, &loop_spec_ctx));
                    user_dec_locs.push(Some(self.loc_at(module, sp.line)));
                }
                InlineSpecKind::Assert => {}
            }
        }

        // Special case 1: `for a, b in zip(xs, ys[, strict=True]):` -> direct index loop.
        if let py::Expr::Call(zip_call) = for_stmt.iter.as_ref()
            && let py::Expr::Name(fn_n) = zip_call.func.as_ref()
            && fn_n.id.as_str() == "zip"
            && !env.vars.contains_key("zip")
            && zip_call.arguments.args.len() >= 2
            && zip_call
                .arguments
                .keywords
                .iter()
                .all(|k| k.arg.as_deref() == Some("strict"))
        {
            let mut seq_exprs = Vec::with_capacity(zip_call.arguments.args.len());
            let mut elem_tys = Vec::with_capacity(zip_call.arguments.args.len());
            for (k, arg) in zip_call.arguments.args.iter().enumerate() {
                let (raw_e, raw_ty) = self.lower_expr(module, arg, env, None)?;
                let (iter_e, iter_ty) =
                    self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_ty, stmt_line)?;
                let Type::Seq(elem_ty) = iter_ty else {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        format!(
                            "`zip(...)` argument {} must be a sequence, got `{}`",
                            k + 1,
                            iter_ty.dafny_name()
                        ),
                    ));
                };
                let seq_e = if is_cheap_scrutinee(&iter_e) {
                    iter_e
                } else {
                    let tmp = self.fresh_local_name(env, &format!("zip_seq_{k}"));
                    out.push(Stmt::VarDecl {
                        var: tmp.clone(),
                        ty: None,
                        val: iter_e,
                    });
                    Expr::Var(tmp)
                };
                seq_exprs.push(seq_e);
                elem_tys.push(*elem_ty);
            }

            let strict_cond = self.lower_zip_strict_cond(module, zip_call, env)?;
            if let Some(strict_assert) = build_zip_strict_assert(&seq_exprs, strict_cond) {
                out.push(Stmt::Assert(strict_assert));
            }

            let idx_var = self.fresh_index_name(env);
            env.declared_in_method.insert(idx_var.clone());
            out.push(Stmt::VarDecl {
                var: idx_var.clone(),
                ty: None,
                val: Expr::IntLit(0),
            });

            let mut invariants = Vec::new();
            let mut invariant_locs = Vec::new();
            for seq_e in &seq_exprs {
                let seq_str = format_expr_for_spec(seq_e);
                let bounds_inv = format!("0 <= {idx_var} <= |{seq_str}|");
                if !user_invariants.iter().any(|inv| inv.trim() == bounds_inv) {
                    invariants.push(bounds_inv);
                    invariant_locs.push(Some(self.loc_at(module, stmt_line)));
                }
            }
            invariants.extend(user_invariants);
            invariant_locs.extend(user_inv_locs);

            let mut loop_env = env.clone();
            loop_env
                .vars
                .insert(idx_var.clone(), (idx_var.clone(), Type::Int));
            loop_env.declared_in_method.insert(idx_var.clone());

            let mut body = Vec::new();
            match for_stmt.target.as_ref() {
                py::Expr::Tuple(t) => {
                    if t.elts.len() != seq_exprs.len() {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            format!(
                                "`zip(...)` unpacking arity mismatch: {} targets for {} iterables",
                                t.elts.len(),
                                seq_exprs.len()
                            ),
                        ));
                    }
                    for (k, elt) in t.elts.iter().enumerate() {
                        let py::Expr::Name(n) = elt else {
                            return Err(self.err_at(
                                module,
                                stmt_line,
                                "nested tuple unpacking in `for ... in zip(...)` is not supported",
                            ));
                        };
                        let py_n = n.id.as_str();
                        if py_n != "_" {
                            let dn = sanitize_ident(py_n);
                            loop_env.insert_method_var(
                                py_n.to_string(),
                                dn.clone(),
                                elem_tys[k].clone(),
                            );
                            body.push(Stmt::VarDecl {
                                var: dn,
                                ty: None,
                                val: Expr::Index {
                                    target: Box::new(seq_exprs[k].clone()),
                                    index: Box::new(Expr::Var(idx_var.clone())),
                                },
                            });
                        }
                    }
                }
                py::Expr::Name(n) => {
                    let py_n = n.id.as_str();
                    if py_n != "_" {
                        let dn = sanitize_ident(py_n);
                        let tup_elts: Vec<Expr> = seq_exprs
                            .iter()
                            .map(|s| Expr::Index {
                                target: Box::new(s.clone()),
                                index: Box::new(Expr::Var(idx_var.clone())),
                            })
                            .collect();
                        loop_env.insert_method_var(
                            py_n.to_string(),
                            dn.clone(),
                            Type::Tuple(elem_tys),
                        );
                        body.push(Stmt::VarDecl {
                            var: dn,
                            ty: None,
                            val: Expr::TupleLit(tup_elts),
                        });
                    }
                }
                _ => {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "unsupported `for ... in zip(...)` loop target",
                    ));
                }
            }

            let body_stmts: Vec<&py::Stmt> = for_stmt.body.iter().collect();
            let lowered_body = self.lower_method_stmts(
                module,
                &body_stmts,
                &mut loop_env,
                ret_ty,
                inline_specs,
                stmt_line,
                stmt_end_line,
                true,
            )?;
            body.extend(lowered_body);
            body.push(Stmt::Assign {
                var: idx_var.clone(),
                val: Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(Expr::Var(idx_var.clone())),
                    right: Box::new(Expr::IntLit(1)),
                },
            });

            let mut cond = Expr::BinOp {
                op: BinOp::Lt,
                left: Box::new(Expr::Var(idx_var.clone())),
                right: Box::new(Expr::Len(Box::new(seq_exprs[0].clone()))),
            };
            for s in &seq_exprs[1..] {
                cond = Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(cond),
                    right: Box::new(Expr::BinOp {
                        op: BinOp::Lt,
                        left: Box::new(Expr::Var(idx_var.clone())),
                        right: Box::new(Expr::Len(Box::new(s.clone()))),
                    }),
                };
            }

            out.push(Stmt::While {
                cond,
                invariants,
                invariant_locs,
                decreases: user_decreases,
                decreases_locs: user_dec_locs,
                body,
            });
            return Ok(());
        }

        // Special case 2: range(stop), range(start, stop), range(start, stop, -1)
        if let py::Expr::Call(range_call) = for_stmt.iter.as_ref()
            && let py::Expr::Name(fn_n) = range_call.func.as_ref()
            && fn_n.id.as_str() == "range"
            && !env.vars.contains_key("range")
            && range_call.arguments.keywords.is_empty()
            && (matches!(range_call.arguments.args.len(), 1 | 2)
                || matches!(range_call.arguments.args.as_slice(), [_, _, py::Expr::UnaryOp(step)]
                    if step.op == py::UnaryOp::USub
                    && matches!(step.operand.as_ref(), py::Expr::NumberLiteral(n)
                        if matches!(&n.value, py::Number::Int(v) if *v == 1))))
        {
            let descending = range_call.arguments.args.len() == 3;
            let pm = self.loader.get(module);
            if pm.imports.contains_key("range")
                || pm.module_imports.contains_key("range")
                || pm.classes.contains_key("range")
                || pm.functions.contains_key("range")
                || pm.constants.contains_key("range")
                || pm.type_aliases.contains_key("range")
            {
                return Err(self.err_at(module, stmt_line, "cannot lower shadowed range"));
            }
            // The reverse iterator must be distinct from both the target and
            // the captured stop, even if Python reassigns the target in the body.
            let mut reserved = env.clone();
            if descending {
                let py::Expr::Name(n) = for_stmt.target.as_ref() else {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "descending range requires a simple target",
                    ));
                };
                let name = sanitize_ident(n.id.as_str());
                if env.has_dafny_name(&name) {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "descending range requires a fresh target",
                    ));
                }
                reserved.declared_in_method.insert(name);
            }
            let (start_expr, stop_expr) = if range_call.arguments.args.len() == 1 {
                let (e, ty) =
                    self.lower_expr(module, &range_call.arguments.args[0], env, Some(&Type::Int))?;
                let stop = self.coerce_expr(e, &ty, &Type::Int, stmt_line)?;
                (Expr::IntLit(0), stop)
            } else {
                let (e0, ty0) =
                    self.lower_expr(module, &range_call.arguments.args[0], env, Some(&Type::Int))?;
                let start = self.coerce_expr(e0, &ty0, &Type::Int, stmt_line)?;
                let (e1, ty1) =
                    self.lower_expr(module, &range_call.arguments.args[1], env, Some(&Type::Int))?;
                let stop = self.coerce_expr(e1, &ty1, &Type::Int, stmt_line)?;
                (start, stop)
            };

            let stop_bound = if !descending && is_cheap_scrutinee(&stop_expr) {
                stop_expr
            } else {
                let tmp = self.fresh_local_name(&reserved, "range_stop");
                out.push(Stmt::VarDecl {
                    var: tmp.clone(),
                    ty: None,
                    val: stop_expr,
                });
                Expr::Var(tmp)
            };

            let idx_var = match for_stmt.target.as_ref() {
                _ if descending => self.fresh_index_name(&reserved),
                py::Expr::Name(n) if n.id.as_str() != "_" => {
                    let dn = sanitize_ident(n.id.as_str());
                    if env.has_dafny_name(&dn) {
                        self.fresh_index_name(env)
                    } else {
                        dn
                    }
                }
                _ => self.fresh_index_name(env),
            };
            out.push(Stmt::VarDecl {
                var: idx_var.clone(),
                ty: None,
                val: start_expr.clone(),
            });

            let mut loop_env = env.clone();
            loop_env
                .vars
                .insert(idx_var.clone(), (idx_var.clone(), Type::Int));
            loop_env.declared_in_method.insert(idx_var.clone());

            let mut body = Vec::new();
            if let py::Expr::Name(n) = for_stmt.target.as_ref()
                && n.id.as_str() != "_"
            {
                let py_n = n.id.as_str();
                let dn = sanitize_ident(py_n);
                if dn != idx_var {
                    loop_env.insert_method_var(py_n.to_string(), dn.clone(), Type::Int);
                    body.push(Stmt::VarDecl {
                        var: dn,
                        ty: None,
                        val: Expr::Var(idx_var.clone()),
                    });
                } else {
                    loop_env.insert_method_var(py_n.to_string(), idx_var.clone(), Type::Int);
                }
            }

            let body_stmts: Vec<&py::Stmt> = for_stmt.body.iter().collect();
            let lowered_body = self.lower_method_stmts(
                module,
                &body_stmts,
                &mut loop_env,
                ret_ty,
                inline_specs,
                stmt_line,
                stmt_end_line,
                true,
            )?;
            body.extend(lowered_body);
            body.push(Stmt::Assign {
                var: idx_var.clone(),
                val: Expr::BinOp {
                    op: if descending { BinOp::Sub } else { BinOp::Add },
                    left: Box::new(Expr::Var(idx_var.clone())),
                    right: Box::new(Expr::IntLit(1)),
                },
            });

            let stop_str = format_expr_for_spec(&stop_bound);
            let mut decreases = user_decreases;
            let mut decreases_locs = user_dec_locs;
            if decreases.is_empty() {
                decreases.push(if descending {
                    format!("{idx_var} - {stop_str}")
                } else {
                    format!("{stop_str} - {idx_var}")
                });
                decreases_locs.push(Some(self.loc_at(module, stmt_line)));
            }

            let cond = Expr::BinOp {
                op: if descending { BinOp::Gt } else { BinOp::Lt },
                left: Box::new(Expr::Var(idx_var)),
                right: Box::new(stop_bound),
            };
            out.push(Stmt::While {
                cond,
                invariants: user_invariants,
                invariant_locs: user_inv_locs,
                decreases,
                decreases_locs,
                body,
            });
            return Ok(());
        }

        // Special case 3: `for idx, item in enumerate(iterable[, start=0]):`
        if let py::Expr::Call(enum_call) = for_stmt.iter.as_ref()
            && let py::Expr::Name(fn_n) = enum_call.func.as_ref()
            && fn_n.id.as_str() == "enumerate"
            && !env.vars.contains_key("enumerate")
            && (enum_call.arguments.args.len() == 1 || enum_call.arguments.args.len() == 2)
            && enum_call
                .arguments
                .keywords
                .iter()
                .all(|k| k.arg.as_deref() == Some("start"))
            && let py::Expr::Tuple(target_tup) = for_stmt.target.as_ref()
            && target_tup.elts.len() == 2
        {
            if self.python_mode {
                self.check_builtin(module, "enumerate", env, stmt_line)?;
                if enum_call.arguments.args.len() + enum_call.arguments.keywords.len() > 2 {
                    return Err(self.err_at(module, stmt_line, "duplicate enumerate start"));
                }
            }
            let (raw_iter, raw_ty) = if let Some((receiver, callee, args, m_ret)) = self
                .try_lower_direct_method_call(
                    module,
                    &enum_call.arguments.args[0],
                    env,
                    stmt_line,
                )? {
                let tmp = self.fresh_local_name(env, "enum_seq");
                out.push(Stmt::MethodCallAssign {
                    var: tmp.clone(),
                    declare: true,
                    receiver: receiver.map(Box::new),
                    callee,
                    args,
                });
                (Expr::Var(tmp), m_ret)
            } else {
                self.lower_iterable_expr(module, &enum_call.arguments.args[0], env, None)?
            };
            let (iter_expr, iter_ty) = self.coerce_iterable(raw_iter, raw_ty, env, stmt_line)?;
            let (iter_expr, elem_ty) = match iter_ty {
                Type::Seq(inner) => (iter_expr, *inner),
                Type::Set(inner) => (Expr::SetToSeq(Box::new(iter_expr)), *inner),
                other => {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        format!(
                            "`enumerate(...)` iterable must be a sequence or set, got `{}`",
                            other.dafny_name()
                        ),
                    ));
                }
            };
            let start_ast = enum_call.arguments.args.get(1).or_else(|| {
                enum_call
                    .arguments
                    .keywords
                    .iter()
                    .find(|k| k.arg.as_deref() == Some("start"))
                    .map(|k| &k.value)
            });
            let start_expr = if let Some(sa) = start_ast {
                let (se, st) = self.lower_expr(module, sa, env, Some(&Type::Int))?;
                self.coerce_expr(se, &st, &Type::Int, stmt_line)?
            } else {
                Expr::IntLit(0)
            };

            let seq_expr = if is_cheap_scrutinee(&iter_expr) {
                iter_expr
            } else {
                let tmp = self.fresh_local_name(env, "iter_seq");
                env.declared_in_method.insert(tmp.clone());
                out.push(Stmt::VarDecl {
                    var: tmp.clone(),
                    ty: None,
                    val: iter_expr,
                });
                Expr::Var(tmp)
            };
            let start_val = if matches!(start_expr, Expr::IntLit(_))
                || (!self.python_mode && is_cheap_scrutinee(&start_expr))
            {
                start_expr
            } else {
                let tmp = self.fresh_local_name(env, "enum_start");
                env.declared_in_method.insert(tmp.clone());
                out.push(Stmt::VarDecl {
                    var: tmp.clone(),
                    ty: None,
                    val: start_expr,
                });
                Expr::Var(tmp)
            };

            let idx_var = self.loop_index_avoiding_target(env, &for_stmt.target);
            env.declared_in_method.insert(idx_var.clone());
            out.push(Stmt::VarDecl {
                var: idx_var.clone(),
                ty: None,
                val: Expr::IntLit(0),
            });

            let seq_str = format_expr_for_spec(&seq_expr);
            let bounds_inv = format!("0 <= {idx_var} <= |{seq_str}|");
            let mut invariants = Vec::with_capacity(user_invariants.len() + 1);
            let mut invariant_locs = Vec::with_capacity(user_inv_locs.len() + 1);
            if !user_invariants.iter().any(|inv| inv.trim() == bounds_inv) {
                invariants.push(bounds_inv);
                invariant_locs.push(Some(self.loc_at(module, stmt_line)));
            }
            invariants.extend(user_invariants);
            invariant_locs.extend(user_inv_locs);

            let mut loop_env = env.clone();
            loop_env
                .vars
                .insert(idx_var.clone(), (idx_var.clone(), Type::Int));
            loop_env.declared_in_method.insert(idx_var.clone());

            let mut body = Vec::new();
            // Bind index target (target_tup.elts[0])
            match &target_tup.elts[0] {
                py::Expr::Name(n) => {
                    let py_n = n.id.as_str();
                    if py_n != "_" {
                        let dn = sanitize_ident(py_n);
                        let index_val = if matches!(start_val, Expr::IntLit(0)) {
                            Expr::Var(idx_var.clone())
                        } else {
                            Expr::BinOp {
                                op: BinOp::Add,
                                left: Box::new(start_val.clone()),
                                right: Box::new(Expr::Var(idx_var.clone())),
                            }
                        };
                        if dn != idx_var || !matches!(start_val, Expr::IntLit(0)) {
                            let bind_name = if dn == idx_var {
                                self.fresh_local_name(&loop_env, &dn)
                            } else {
                                dn
                            };
                            loop_env.insert_method_var(
                                py_n.to_string(),
                                bind_name.clone(),
                                Type::Int,
                            );
                            body.push(Stmt::VarDecl {
                                var: bind_name,
                                ty: None,
                                val: index_val,
                            });
                        } else {
                            loop_env.insert_method_var(
                                py_n.to_string(),
                                idx_var.clone(),
                                Type::Int,
                            );
                        }
                    }
                }
                _ => {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "`enumerate(...)` index target must be a simple variable name",
                    ));
                }
            }
            // Bind element target (target_tup.elts[1])
            let elem_access = Expr::Index {
                target: Box::new(seq_expr.clone()),
                index: Box::new(Expr::Var(idx_var.clone())),
            };
            match &target_tup.elts[1] {
                py::Expr::Name(n) => {
                    let py_n = n.id.as_str();
                    if py_n != "_" {
                        let dn = sanitize_ident(py_n);
                        loop_env.insert_method_var(py_n.to_string(), dn.clone(), elem_ty);
                        body.push(Stmt::VarDecl {
                            var: dn,
                            ty: None,
                            val: elem_access,
                        });
                    }
                }
                py::Expr::Tuple(inner_tup) => {
                    let Type::Tuple(inner_tys) = &elem_ty else {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            format!(
                                "`enumerate(...)` tuple unpacking requires tuple elements, got `{}`",
                                elem_ty.dafny_name()
                            ),
                        ));
                    };
                    if inner_tys.len() != inner_tup.elts.len() {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            format!(
                                "`enumerate(...)` unpacking arity mismatch: {} targets for {}-tuple",
                                inner_tup.elts.len(),
                                inner_tys.len()
                            ),
                        ));
                    }
                    let pair_tmp = self.fresh_local_name(&loop_env, "elem");
                    body.push(Stmt::VarDecl {
                        var: pair_tmp.clone(),
                        ty: None,
                        val: elem_access,
                    });
                    for (k, elt) in inner_tup.elts.iter().enumerate() {
                        let py::Expr::Name(n) = elt else {
                            return Err(self.err_at(
                                module,
                                stmt_line,
                                "nested tuple unpacking in `enumerate(...)` is not supported",
                            ));
                        };
                        let py_n = n.id.as_str();
                        if py_n != "_" {
                            let dn = sanitize_ident(py_n);
                            loop_env.insert_method_var(
                                py_n.to_string(),
                                dn.clone(),
                                inner_tys[k].clone(),
                            );
                            body.push(Stmt::VarDecl {
                                var: dn,
                                ty: None,
                                val: Expr::TupleIndex {
                                    target: Box::new(Expr::Var(pair_tmp.clone())),
                                    index: k,
                                },
                            });
                        }
                    }
                }
                _ => {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "unsupported `enumerate(...)` element target",
                    ));
                }
            }

            let body_stmts: Vec<&py::Stmt> = for_stmt.body.iter().collect();
            let lowered_body = self.lower_method_stmts(
                module,
                &body_stmts,
                &mut loop_env,
                ret_ty,
                inline_specs,
                stmt_line,
                stmt_end_line,
                true,
            )?;
            body.extend(lowered_body);
            body.push(Stmt::Assign {
                var: idx_var.clone(),
                val: Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(Expr::Var(idx_var.clone())),
                    right: Box::new(Expr::IntLit(1)),
                },
            });

            out.push(Stmt::While {
                cond: Expr::BinOp {
                    op: BinOp::Lt,
                    left: Box::new(Expr::Var(idx_var)),
                    right: Box::new(Expr::Len(Box::new(seq_expr))),
                },
                invariants,
                invariant_locs,
                decreases: user_decreases,
                decreases_locs: user_dec_locs,
                body,
            });
            return Ok(());
        }

        // Special case 4: `for k, v in d.items():` / `for k in d.keys():` / `for v in d.values():`
        if let py::Expr::Call(mcall) = for_stmt.iter.as_ref()
            && let py::Expr::Attribute(mattr) = mcall.func.as_ref()
            && matches!(mattr.attr.as_str(), "items" | "keys" | "values")
            && mcall.arguments.args.is_empty()
            && mcall.arguments.keywords.is_empty()
        {
            let m_kind = mattr.attr.as_str();
            let (map_raw, map_ty) = if let Some((receiver, callee, args, m_ret)) =
                self.try_lower_direct_method_call(module, &mattr.value, env, stmt_line)?
            {
                let tmp = self.fresh_local_name(env, "iter_map");
                out.push(Stmt::MethodCallAssign {
                    var: tmp.clone(),
                    declare: true,
                    receiver: receiver.map(Box::new),
                    callee,
                    args,
                });
                (Expr::Var(tmp), m_ret)
            } else {
                self.lower_bound_value(module, &mattr.value, env, None, None)?
            };
            let Type::Map(mk_ty, mv_ty) = map_ty else {
                return Err(self.err_at(
                    module,
                    stmt_line,
                    format!(
                        "`.{m_kind}()` requires a mapping, got `{}`",
                        map_ty.dafny_name()
                    ),
                ));
            };
            let map_expr = if is_cheap_scrutinee(&map_raw) {
                map_raw
            } else {
                let tmp = self.fresh_local_name(env, "iter_map");
                out.push(Stmt::VarDecl {
                    var: tmp.clone(),
                    ty: None,
                    val: map_raw,
                });
                Expr::Var(tmp)
            };
            let keys_var = self.fresh_local_name(env, "map_keys");
            env.declared_in_method.insert(keys_var.clone());
            out.push(Stmt::VarDecl {
                var: keys_var.clone(),
                ty: None,
                val: Expr::MapKeysSeq(Box::new(map_expr.clone())),
            });
            let idx_var = self.fresh_index_name(env);
            env.declared_in_method.insert(idx_var.clone());
            out.push(Stmt::VarDecl {
                var: idx_var.clone(),
                ty: None,
                val: Expr::IntLit(0),
            });

            let bounds_inv = format!("0 <= {idx_var} <= |{keys_var}|");
            let mut invariants = Vec::with_capacity(user_invariants.len() + 1);
            let mut invariant_locs = Vec::with_capacity(user_inv_locs.len() + 1);
            if !user_invariants.iter().any(|inv| inv.trim() == bounds_inv) {
                invariants.push(bounds_inv);
                invariant_locs.push(Some(self.loc_at(module, stmt_line)));
            }
            invariants.extend(user_invariants);
            invariant_locs.extend(user_inv_locs);

            let mut loop_env = env.clone();
            loop_env
                .vars
                .insert(idx_var.clone(), (idx_var.clone(), Type::Int));
            loop_env.declared_in_method.insert(idx_var.clone());

            let key_access = Expr::Index {
                target: Box::new(Expr::Var(keys_var.clone())),
                index: Box::new(Expr::Var(idx_var.clone())),
            };
            let mut body = Vec::new();
            match m_kind {
                "items" => {
                    let py::Expr::Tuple(t) = for_stmt.target.as_ref() else {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            "`for ... in d.items():` requires a 2-tuple target `k, v`",
                        ));
                    };
                    if t.elts.len() != 2 {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            "`for ... in d.items():` requires exactly 2 target variables",
                        ));
                    }
                    let (py::Expr::Name(kn), py::Expr::Name(vn)) = (&t.elts[0], &t.elts[1]) else {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            "`for ... in d.items():` targets must be simple variable names",
                        ));
                    };
                    let k_py = kn.id.as_str();
                    let k_bind = if k_py != "_" {
                        let dn = sanitize_ident(k_py);
                        loop_env.insert_method_var(k_py.to_string(), dn.clone(), (*mk_ty).clone());
                        dn
                    } else {
                        self.fresh_local_name(&loop_env, "map_k")
                    };
                    body.push(Stmt::VarDecl {
                        var: k_bind.clone(),
                        ty: None,
                        val: key_access,
                    });
                    let v_py = vn.id.as_str();
                    if v_py != "_" {
                        let dn = sanitize_ident(v_py);
                        loop_env.insert_method_var(v_py.to_string(), dn.clone(), (*mv_ty).clone());
                        body.push(Stmt::VarDecl {
                            var: dn,
                            ty: None,
                            val: Expr::Index {
                                target: Box::new(map_expr),
                                index: Box::new(Expr::Var(k_bind)),
                            },
                        });
                    }
                }
                "keys" => {
                    let py::Expr::Name(kn) = for_stmt.target.as_ref() else {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            "`for ... in d.keys():` target must be a simple variable name",
                        ));
                    };
                    let k_py = kn.id.as_str();
                    if k_py != "_" {
                        let dn = sanitize_ident(k_py);
                        loop_env.insert_method_var(k_py.to_string(), dn.clone(), (*mk_ty).clone());
                        body.push(Stmt::VarDecl {
                            var: dn,
                            ty: None,
                            val: key_access,
                        });
                    }
                }
                "values" => {
                    let py::Expr::Name(vn) = for_stmt.target.as_ref() else {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            "`for ... in d.values():` target must be a simple variable name",
                        ));
                    };
                    let v_py = vn.id.as_str();
                    if v_py != "_" {
                        let dn = sanitize_ident(v_py);
                        loop_env.insert_method_var(v_py.to_string(), dn.clone(), (*mv_ty).clone());
                        body.push(Stmt::VarDecl {
                            var: dn,
                            ty: None,
                            val: Expr::Index {
                                target: Box::new(map_expr),
                                index: Box::new(key_access),
                            },
                        });
                    }
                }
                _ => unreachable!(),
            }

            let body_stmts: Vec<&py::Stmt> = for_stmt.body.iter().collect();
            let lowered_body = self.lower_method_stmts(
                module,
                &body_stmts,
                &mut loop_env,
                ret_ty,
                inline_specs,
                stmt_line,
                stmt_end_line,
                true,
            )?;
            body.extend(lowered_body);
            body.push(Stmt::Assign {
                var: idx_var.clone(),
                val: Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(Expr::Var(idx_var.clone())),
                    right: Box::new(Expr::IntLit(1)),
                },
            });

            out.push(Stmt::While {
                cond: Expr::BinOp {
                    op: BinOp::Lt,
                    left: Box::new(Expr::Var(idx_var)),
                    right: Box::new(Expr::Len(Box::new(Expr::Var(keys_var)))),
                },
                invariants,
                invariant_locs,
                decreases: user_decreases,
                decreases_locs: user_dec_locs,
                body,
            });
            return Ok(());
        }

        let (raw_iter_expr, raw_iter_ty) = if let Some((receiver, callee, args, m_ret)) =
            self.try_lower_direct_method_call(module, &for_stmt.iter, env, stmt_line)?
        {
            let tmp = self.fresh_local_name(env, "iter_seq");
            env.declared_in_method.insert(tmp.clone());
            out.push(Stmt::MethodCallAssign {
                var: tmp.clone(),
                declare: true,
                receiver: receiver.map(Box::new),
                callee,
                args,
            });
            (Expr::Var(tmp), m_ret)
        } else {
            self.lower_iterable_expr(module, &for_stmt.iter, env, None)?
        };
        let (iter_expr, iter_ty) =
            self.coerce_tuple_to_seq_if_unifiable(raw_iter_expr, raw_iter_ty, stmt_line)?;
        let (iter_expr, elem_ty) = match iter_ty {
            Type::Seq(inner) => (iter_expr, inner),
            Type::Set(inner) => (Expr::SetToSeq(Box::new(iter_expr)), inner),
            Type::Map(mk, _) => (Expr::MapKeysSeq(Box::new(iter_expr)), mk),
            other => {
                return Err(self.err_at(
                    module,
                    stmt_line,
                    format!(
                        "`for` loop iterable must be a sequence, set, or mapping, got `{}`",
                        other.dafny_name()
                    ),
                ));
            }
        };

        // Keep simple Var/FieldAccess chains directly (so user invariants like
        // `0 <= i <= |requested.values|` work naturally); bind complex iterables once.
        let seq_expr = if is_cheap_scrutinee(&iter_expr) {
            iter_expr
        } else {
            let tmp = self.fresh_local_name(env, "iter_seq");
            env.declared_in_method.insert(tmp.clone());
            out.push(Stmt::VarDecl {
                var: tmp.clone(),
                ty: None,
                val: iter_expr,
            });
            Expr::Var(tmp)
        };

        let idx_var = self.loop_index_avoiding_target(env, &for_stmt.target);
        env.declared_in_method.insert(idx_var.clone());
        out.push(Stmt::VarDecl {
            var: idx_var.clone(),
            ty: None,
            val: Expr::IntLit(0),
        });

        let seq_str = format_expr_for_spec(&seq_expr);
        let bounds_inv = format!("0 <= {idx_var} <= |{seq_str}|");
        let mut invariants = Vec::with_capacity(user_invariants.len() + 1);
        let mut invariant_locs = Vec::with_capacity(user_inv_locs.len() + 1);
        if !user_invariants.iter().any(|inv| inv.trim() == bounds_inv) {
            invariants.push(bounds_inv);
            invariant_locs.push(Some(self.loc_at(module, stmt_line)));
        }
        invariants.extend(user_invariants);
        invariant_locs.extend(user_inv_locs);

        // Build loop body: bind target variable(s) from `seq_expr[idx_var]`.
        let mut loop_env = env.clone();
        loop_env
            .vars
            .insert(idx_var.clone(), (idx_var.clone(), Type::Int));
        loop_env.declared_in_method.insert(idx_var.clone());

        let elem_access = Expr::Index {
            target: Box::new(seq_expr.clone()),
            index: Box::new(Expr::Var(idx_var.clone())),
        };
        let mut body = Vec::new();
        match for_stmt.target.as_ref() {
            py::Expr::Name(n) => {
                let py_n = n.id.as_str();
                if py_n != "_" {
                    let dn = sanitize_ident(py_n);
                    loop_env.insert_method_var(py_n.to_string(), dn.clone(), (*elem_ty).clone());
                    if self.python_mode
                        && matches!(elem_ty.as_ref(), Type::Seq(_))
                        && constant_tuples(self.loader.get(module), env, &for_stmt.iter)
                    {
                        loop_env
                            .sequences
                            .insert(py_n.to_owned(), sequence_class::SequenceClass::Tuple);
                    }
                    body.push(Stmt::VarDecl {
                        var: dn,
                        ty: None,
                        val: elem_access,
                    });
                }
            }
            py::Expr::Tuple(t) => {
                let Type::Tuple(elem_tys) = elem_ty.as_ref() else {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "tuple unpacking in `for` loop requires sequence of tuples",
                    ));
                };
                if elem_tys.len() != t.elts.len() {
                    return Err(self.err_at(
                        module,
                        stmt_line,
                        "tuple unpacking arity mismatch in `for` loop",
                    ));
                }
                let mut dafny_names = Vec::with_capacity(t.elts.len());
                for (k, elt) in t.elts.iter().enumerate() {
                    let py::Expr::Name(n) = elt else {
                        return Err(self.err_at(
                            module,
                            stmt_line,
                            "nested tuple unpacking in `for` loop is not supported",
                        ));
                    };
                    let py_n = n.id.as_str();
                    let dn = if py_n == "_" {
                        self.fresh_local_name(&loop_env, "unused")
                    } else {
                        let dn = sanitize_ident(py_n);
                        loop_env.insert_method_var(
                            py_n.to_string(),
                            dn.clone(),
                            elem_tys[k].clone(),
                        );
                        dn
                    };
                    dafny_names.push(dn);
                }
                body.push(Stmt::TupleUnpackDecl {
                    vars: dafny_names,
                    val: elem_access,
                });
            }
            _ => {
                return Err(self.err_at(module, stmt_line, "unsupported `for` loop target"));
            }
        }

        let body_stmts: Vec<&py::Stmt> = for_stmt.body.iter().collect();
        let lowered_body = self.lower_method_stmts(
            module,
            &body_stmts,
            &mut loop_env,
            ret_ty,
            inline_specs,
            stmt_line,
            stmt_end_line,
            true,
        )?;
        body.extend(lowered_body);

        // Increment index at bottom of loop body.
        body.push(Stmt::Assign {
            var: idx_var.clone(),
            val: Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(Expr::Var(idx_var.clone())),
                right: Box::new(Expr::IntLit(1)),
            },
        });

        out.push(Stmt::While {
            cond: Expr::BinOp {
                op: BinOp::Lt,
                left: Box::new(Expr::Var(idx_var)),
                right: Box::new(Expr::Len(Box::new(seq_expr))),
            },
            invariants,
            invariant_locs,
            decreases: user_decreases,
            decreases_locs: user_dec_locs,
            body,
        });

        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_method_while(
        &mut self,
        module: &str,
        while_stmt: &py::StmtWhile,
        env: &mut LocalEnv,
        ret_ty: &Type,
        inline_specs: &[InlineSpec],
        prev_line: usize,
        stmt_line: usize,
        stmt_end_line: usize,
        out: &mut Vec<Stmt>,
    ) -> Result<(), VerifyError> {
        let cond = self.lower_as_bool(module, &while_stmt.test, env)?;
        let first_body_line = while_stmt
            .body
            .first()
            .map(|s| {
                self.loader
                    .get(module)
                    .line_index
                    .line_of(s.range().start().to_usize())
            })
            .unwrap_or(stmt_end_line + 1);

        let mut invariants = Vec::new();
        let mut invariant_locs = Vec::new();
        let mut decreases = Vec::new();
        let mut decreases_locs = Vec::new();
        let loop_spec_ctx = self.build_spec_ctx_from_env(env, ret_ty);
        for sp in inline_specs {
            let in_header = (sp.line > prev_line && sp.line < stmt_line)
                || (sp.line > stmt_line && sp.line < first_body_line);
            if !in_header {
                continue;
            }
            match sp.kind {
                InlineSpecKind::Invariant => {
                    invariants.push(self.desugar_inline_spec(&sp.text, env, &loop_spec_ctx));
                    invariant_locs.push(Some(self.loc_at(module, sp.line)));
                }
                InlineSpecKind::Decreases => {
                    decreases.push(self.desugar_inline_spec(&sp.text, env, &loop_spec_ctx));
                    decreases_locs.push(Some(self.loc_at(module, sp.line)));
                }
                InlineSpecKind::Assert => {}
            }
        }

        let mut loop_env = env.clone();
        let body_stmts: Vec<&py::Stmt> = while_stmt.body.iter().collect();
        let mut body = self.lower_method_stmts(
            module,
            &body_stmts,
            &mut loop_env,
            ret_ty,
            inline_specs,
            stmt_line,
            stmt_end_line,
            true,
        )?;
        if self.python_mode
            && decreases.is_empty()
            && let Some((bound, measure)) = search_progress(&body, env)
        {
            invariants.push(bound);
            invariant_locs.push(Some(self.loc_at(module, stmt_line)));
            decreases.push(measure);
            decreases_locs.push(Some(self.loc_at(module, stmt_line)));
        }
        if self.python_mode
            && decreases.is_empty()
            && let Some(measure) =
                remaining_input(&body, env).or_else(|| remaining_keys(&cond, &mut body, env))
        {
            decreases.push(measure);
            decreases_locs.push(Some(self.loc_at(module, stmt_line)));
        }
        out.push(Stmt::While {
            cond,
            invariants,
            invariant_locs,
            decreases,
            decreases_locs,
            body,
        });
        Ok(())
    }

    /// Lower `d.setdefault(k, default).append(v)`, `d.setdefault(k, default).add(v)`,
    /// or bare `d.setdefault(k, default)` in imperative method bodies.
    pub(super) fn try_lower_setdefault_stmt(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &mut LocalEnv,
        out: &mut Vec<Stmt>,
        line: usize,
    ) -> Result<bool, VerifyError> {
        let py::Expr::Call(outer_call) = expr else {
            return Ok(false);
        };
        let py::Expr::Attribute(outer_attr) = outer_call.func.as_ref() else {
            return Ok(false);
        };
        let outer_method = outer_attr.attr.as_str();

        // Case 1: `d.setdefault(k, default).append(v)` or `.add(v)`
        if matches!(outer_method, "append" | "add")
            && outer_call.arguments.args.len() == 1
            && outer_call.arguments.keywords.is_empty()
            && let py::Expr::Call(sd_call) = outer_attr.value.as_ref()
            && let py::Expr::Attribute(sd_attr) = sd_call.func.as_ref()
            && sd_attr.attr.as_str() == "setdefault"
            && sd_call.arguments.args.len() == 2
            && sd_call.arguments.keywords.is_empty()
            && let py::Expr::Name(map_name) = sd_attr.value.as_ref()
        {
            let map_py = map_name.id.as_str();
            let Some((dafny_map, Type::Map(k_ty, v_ty))) = env.vars.get(map_py).cloned() else {
                return Err(VerifyError::new(format!(
                    "line {line}: `.setdefault(...)` target `{map_py}` must be a local dict"
                )));
            };
            let (k_expr, k_actual) =
                self.lower_expr(module, &sd_call.arguments.args[0], env, Some(&k_ty))?;
            if self.python_mode {
                // Only the literal [] default is total on both the hit and
                // miss paths. Ownership is checked over the enclosing block.
                if outer_method != "append"
                    || !matches!(&sd_call.arguments.args[1],py::Expr::List(xs) if xs.elts.is_empty())
                    || !bucket_key(self, &k_actual)
                    || !bucket_key(self, &k_ty)
                {
                    return Err(self.err_at(
                        module,
                        line,
                        "unsupported bucket default or unhashable key",
                    ));
                }
            }
            let k_expr = self.coerce_expr(k_expr, &k_actual, &k_ty, line)?;
            let (def_expr, def_actual) =
                self.lower_expr(module, &sd_call.arguments.args[1], env, Some(&v_ty))?;
            let def_expr = self.coerce_expr(def_expr, &def_actual, &v_ty, line)?;

            let k_ref = if !self.python_mode && is_cheap_scrutinee(&k_expr) {
                k_expr
            } else {
                let k_tmp =
                    self.fresh_local_name(env, if self.python_mode { "sd'key" } else { "sd_key" });
                env.declared_in_method.insert(k_tmp.clone());
                out.push(Stmt::VarDecl {
                    var: k_tmp.clone(),
                    ty: None,
                    val: k_expr,
                });
                Expr::Var(k_tmp)
            };

            out.push(Stmt::If {
                cond: Expr::BinOp {
                    op: BinOp::NotIn,
                    left: Box::new(k_ref.clone()),
                    right: Box::new(Expr::Var(dafny_map.clone())),
                },
                then_body: vec![Stmt::Assign {
                    var: dafny_map.clone(),
                    val: Expr::MapUpdate {
                        map: Box::new(Expr::Var(dafny_map.clone())),
                        key: Box::new(k_ref.clone()),
                        val: Box::new(def_expr),
                    },
                }],
                else_body: Vec::new(),
            });

            match (outer_method, v_ty.as_ref()) {
                ("append", Type::Seq(elem_ty)) => {
                    let (item_expr, item_ty) =
                        self.lower_expr(module, &outer_call.arguments.args[0], env, Some(elem_ty))?;
                    let item_expr = self.coerce_expr(item_expr, &item_ty, elem_ty, line)?;
                    out.push(Stmt::Assign {
                        var: dafny_map.clone(),
                        val: Expr::MapUpdate {
                            map: Box::new(Expr::Var(dafny_map.clone())),
                            key: Box::new(k_ref.clone()),
                            val: Box::new(Expr::BinOp {
                                op: BinOp::Add,
                                left: Box::new(Expr::Index {
                                    target: Box::new(Expr::Var(dafny_map)),
                                    index: Box::new(k_ref),
                                }),
                                right: Box::new(Expr::SeqLit(vec![item_expr])),
                            }),
                        },
                    });
                    return Ok(true);
                }
                ("add", Type::Set(elem_ty)) => {
                    let (item_expr, item_ty) =
                        self.lower_expr(module, &outer_call.arguments.args[0], env, Some(elem_ty))?;
                    let item_expr = self.coerce_expr(item_expr, &item_ty, elem_ty, line)?;
                    out.push(Stmt::Assign {
                        var: dafny_map.clone(),
                        val: Expr::MapUpdate {
                            map: Box::new(Expr::Var(dafny_map.clone())),
                            key: Box::new(k_ref.clone()),
                            val: Box::new(Expr::BinOp {
                                op: BinOp::SetUnion,
                                left: Box::new(Expr::Index {
                                    target: Box::new(Expr::Var(dafny_map)),
                                    index: Box::new(k_ref),
                                }),
                                right: Box::new(Expr::SetLit(vec![item_expr])),
                            }),
                        },
                    });
                    return Ok(true);
                }
                _ => {
                    return Err(VerifyError::new(format!(
                        "line {line}: `.setdefault(...).{outer_method}(...)` incompatible with value type `{}`",
                        v_ty.dafny_name()
                    )));
                }
            }
        }

        // Case 2: bare `d.setdefault(k, default)`
        if outer_method == "setdefault"
            && outer_call.arguments.args.len() == 2
            && outer_call.arguments.keywords.is_empty()
            && let py::Expr::Name(map_name) = outer_attr.value.as_ref()
        {
            let map_py = map_name.id.as_str();
            let Some((dafny_map, Type::Map(k_ty, v_ty))) = env.vars.get(map_py).cloned() else {
                return Err(VerifyError::new(format!(
                    "line {line}: `.setdefault(...)` target `{map_py}` must be a local dict"
                )));
            };
            let (k_expr, k_actual) =
                self.lower_expr(module, &outer_call.arguments.args[0], env, Some(&k_ty))?;
            let k_expr = self.coerce_expr(k_expr, &k_actual, &k_ty, line)?;
            let (def_expr, def_actual) =
                self.lower_expr(module, &outer_call.arguments.args[1], env, Some(&v_ty))?;
            let def_expr = self.coerce_expr(def_expr, &def_actual, &v_ty, line)?;
            let k_ref = if is_cheap_scrutinee(&k_expr) {
                k_expr
            } else {
                let k_tmp = self.fresh_local_name(env, "sd_key");
                env.declared_in_method.insert(k_tmp.clone());
                out.push(Stmt::VarDecl {
                    var: k_tmp.clone(),
                    ty: None,
                    val: k_expr,
                });
                Expr::Var(k_tmp)
            };
            out.push(Stmt::If {
                cond: Expr::BinOp {
                    op: BinOp::NotIn,
                    left: Box::new(k_ref.clone()),
                    right: Box::new(Expr::Var(dafny_map.clone())),
                },
                then_body: vec![Stmt::Assign {
                    var: dafny_map.clone(),
                    val: Expr::MapUpdate {
                        map: Box::new(Expr::Var(dafny_map)),
                        key: Box::new(k_ref),
                        val: Box::new(def_expr),
                    },
                }],
                else_body: Vec::new(),
            });
            return Ok(true);
        }

        Ok(false)
    }

    /// Lower `x = d.setdefault(k, default)` in imperative method bodies.
    pub(super) fn try_lower_setdefault_assign(
        &mut self,
        module: &str,
        target_py: &str,
        val_ast: &py::Expr,
        env: &mut LocalEnv,
        out: &mut Vec<Stmt>,
        line: usize,
    ) -> Result<bool, VerifyError> {
        let py::Expr::Call(sd_call) = val_ast else {
            return Ok(false);
        };
        let py::Expr::Attribute(sd_attr) = sd_call.func.as_ref() else {
            return Ok(false);
        };
        if sd_attr.attr.as_str() != "setdefault"
            || sd_call.arguments.args.len() != 2
            || !sd_call.arguments.keywords.is_empty()
        {
            return Ok(false);
        }
        let py::Expr::Name(map_name) = sd_attr.value.as_ref() else {
            return Ok(false);
        };
        let map_py = map_name.id.as_str();
        let Some((dafny_map, Type::Map(k_ty, v_ty))) = env.vars.get(map_py).cloned() else {
            return Err(VerifyError::new(format!(
                "line {line}: `.setdefault(...)` target `{map_py}` must be a local dict"
            )));
        };
        let (k_expr, k_actual) =
            self.lower_expr(module, &sd_call.arguments.args[0], env, Some(&k_ty))?;
        let k_expr = self.coerce_expr(k_expr, &k_actual, &k_ty, line)?;
        let (def_expr, def_actual) =
            self.lower_expr(module, &sd_call.arguments.args[1], env, Some(&v_ty))?;
        let def_expr = self.coerce_expr(def_expr, &def_actual, &v_ty, line)?;
        let k_ref = if is_cheap_scrutinee(&k_expr) {
            k_expr
        } else {
            let k_tmp = self.fresh_local_name(env, "sd_key");
            env.declared_in_method.insert(k_tmp.clone());
            out.push(Stmt::VarDecl {
                var: k_tmp.clone(),
                ty: None,
                val: k_expr,
            });
            Expr::Var(k_tmp)
        };
        out.push(Stmt::If {
            cond: Expr::BinOp {
                op: BinOp::NotIn,
                left: Box::new(k_ref.clone()),
                right: Box::new(Expr::Var(dafny_map.clone())),
            },
            then_body: vec![Stmt::Assign {
                var: dafny_map.clone(),
                val: Expr::MapUpdate {
                    map: Box::new(Expr::Var(dafny_map.clone())),
                    key: Box::new(k_ref.clone()),
                    val: Box::new(def_expr),
                },
            }],
            else_body: Vec::new(),
        });
        let lookup = Expr::Index {
            target: Box::new(Expr::Var(dafny_map)),
            index: Box::new(k_ref),
        };
        let dafny_var = sanitize_ident(target_py);
        if env.declared_in_method.contains(target_py) {
            env.clear_narrowing_for(target_py);
            env.sequences.remove(target_py);
            out.push(Stmt::Assign {
                var: dafny_var,
                val: lookup,
            });
        } else {
            env.insert_method_var(target_py.to_string(), dafny_var.clone(), (*v_ty).clone());
            out.push(Stmt::VarDecl {
                var: dafny_var,
                ty: None,
                val: lookup,
            });
        }
        Ok(true)
    }

    pub(super) fn try_lower_direct_method_call(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<DirectMethodCall>, VerifyError> {
        let py::Expr::Call(call) = expr else {
            return Ok(None);
        };
        if self.python_mode && self.can_lower_choice(module, call, env)? {
            return Ok(None);
        }
        if let py::Expr::Attribute(attr) = call.func.as_ref() {
            let method = attr.attr.as_str();
            // `cls.<classmethod|staticmethod>(...)` inside a `@classmethod`
            if let py::Expr::Name(base) = attr.value.as_ref()
                && base.id.as_str() == "cls"
                && let Some(ref dc_name) = env.current_cls
                && self.dataclass_meta.get(dc_name).is_some_and(|m| {
                    m.methods
                        .get(method)
                        .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod)
                })
            {
                let dc_mod = self.dataclass_meta[dc_name].module.clone();
                let (dafny_m, param_metas, ret_ty) =
                    self.ensure_dataclass_method(dc_name, method)?;
                if self
                    .dataclass_method_is_method
                    .get(&(dc_name.clone(), method.to_string()))
                    .copied()
                    .unwrap_or(false)
                {
                    let args = self.lower_bound_call_args(
                        module,
                        &dc_mod,
                        &format!("{dc_name}.{method}"),
                        &param_metas
                            .iter()
                            .map(|p| {
                                (
                                    p.py_name.clone(),
                                    p.ty.clone(),
                                    p.default_expr.clone(),
                                    true,
                                )
                            })
                            .collect::<Vec<_>>(),
                        &call.arguments,
                        env,
                        line,
                    )?;
                    return Ok(Some((None, format!("{dc_name}.{dafny_m}"), args, ret_ty)));
                }
            }
            // `ClassName.<classmethod|staticmethod>(...)` when target is a Dafny `method`
            if let py::Expr::Name(base) = attr.value.as_ref()
                && !env.vars.contains_key(base.id.as_str())
                && base.id.as_str() != "self"
                && base.id.as_str() != "cls"
                && let Some(ResolvedSymbol::Class {
                    module: def_mod,
                    stmt_idx,
                }) = self.loader.resolve_symbol(module, base.id.as_str())?
            {
                if let Some((class_py_name, body_idx)) =
                    self.find_standalone_staticmethod(&def_mod, stmt_idx, method)
                {
                    let meta = self.register_static_class_method(
                        &def_mod,
                        stmt_idx,
                        body_idx,
                        &class_py_name,
                        method,
                    )?;
                    self.enqueue_fn((def_mod.clone(), format!("{class_py_name}.{method}")));
                    if meta.is_method {
                        let args = self.lower_bound_call_args(
                            module,
                            &def_mod,
                            &format!("{class_py_name}.{method}"),
                            &meta
                                .params
                                .iter()
                                .map(|p| {
                                    (
                                        p.py_name.clone(),
                                        p.ty.clone(),
                                        p.default_expr.clone(),
                                        true,
                                    )
                                })
                                .collect::<Vec<_>>(),
                            &call.arguments,
                            env,
                            line,
                        )?;
                        return Ok(Some((None, meta.name, args, meta.ret_ty)));
                    }
                    return Ok(None);
                }
                let ty = self.register_class_type(&def_mod, stmt_idx)?;
                if let Type::Dataclass(dc_name) = ty
                    && self.dataclass_meta.get(&dc_name).is_some_and(|m| {
                        m.methods
                            .get(method)
                            .is_some_and(|mm| mm.is_classmethod || mm.is_staticmethod)
                    })
                {
                    let dc_mod = self.dataclass_meta[&dc_name].module.clone();
                    let (dafny_m, param_metas, ret_ty) =
                        self.ensure_dataclass_method(&dc_name, method)?;
                    if self
                        .dataclass_method_is_method
                        .get(&(dc_name.clone(), method.to_string()))
                        .copied()
                        .unwrap_or(false)
                    {
                        let args = self.lower_bound_call_args(
                            module,
                            &dc_mod,
                            &format!("{dc_name}.{method}"),
                            &param_metas
                                .iter()
                                .map(|p| {
                                    (
                                        p.py_name.clone(),
                                        p.ty.clone(),
                                        p.default_expr.clone(),
                                        true,
                                    )
                                })
                                .collect::<Vec<_>>(),
                            &call.arguments,
                            env,
                            line,
                        )?;
                        return Ok(Some((None, format!("{dc_name}.{dafny_m}"), args, ret_ty)));
                    }
                }
                return Ok(None);
            }
            // Skip module-qualified stdlib calls (`math.ceil`, `uuid.uuid5`, etc.)
            if let py::Expr::Name(mod_alias) = attr.value.as_ref()
                && !env.vars.contains_key(mod_alias.id.as_str())
                && mod_alias.id.as_str() != "self"
                && mod_alias.id.as_str() != "cls"
                && self
                    .loader
                    .get(module)
                    .module_imports
                    .contains_key(mod_alias.id.as_str())
            {
                return Ok(None);
            }
            // Instance method call `obj.method(...)` when target is a Dafny `method`
            if let Ok((recv_expr, recv_ty)) = self.lower_expr(module, &attr.value, env, None) {
                if let Type::Dataclass(ref dc_name) = recv_ty
                    && self
                        .dataclass_meta
                        .get(dc_name)
                        .is_some_and(|m| m.methods.get(method).is_some_and(|mm| !mm.is_classmethod))
                {
                    let dc_mod = self.dataclass_meta[dc_name].module.clone();
                    let (dafny_m, param_metas, ret_ty) =
                        self.ensure_dataclass_method(dc_name, method)?;
                    if self
                        .dataclass_method_is_method
                        .get(&(dc_name.clone(), method.to_string()))
                        .copied()
                        .unwrap_or(false)
                    {
                        let args = self.lower_bound_call_args(
                            module,
                            &dc_mod,
                            &format!("{dc_name}.{method}"),
                            &param_metas
                                .iter()
                                .map(|p| {
                                    (
                                        p.py_name.clone(),
                                        p.ty.clone(),
                                        p.default_expr.clone(),
                                        true,
                                    )
                                })
                                .collect::<Vec<_>>(),
                            &call.arguments,
                            env,
                            line,
                        )?;
                        return Ok(Some((Some(recv_expr), dafny_m, args, ret_ty)));
                    }
                }
                if let Type::Enum(ref enum_name) = recv_ty
                    && self
                        .enum_meta
                        .get(enum_name)
                        .is_some_and(|m| m.methods.get(method).is_some_and(|mm| !mm.is_classmethod))
                {
                    let enum_mod = self.enum_meta[enum_name].module.clone();
                    let (dafny_m, param_metas, ret_ty) =
                        self.ensure_enum_method(enum_name, method)?;
                    if self
                        .enum_method_is_method
                        .get(&(enum_name.clone(), method.to_string()))
                        .copied()
                        .unwrap_or(false)
                    {
                        let args = self.lower_bound_call_args(
                            module,
                            &enum_mod,
                            &format!("{enum_name}.{method}"),
                            &param_metas
                                .iter()
                                .map(|p| {
                                    (
                                        p.py_name.clone(),
                                        p.ty.clone(),
                                        p.default_expr.clone(),
                                        true,
                                    )
                                })
                                .collect::<Vec<_>>(),
                            &call.arguments,
                            env,
                            line,
                        )?;
                        return Ok(Some((Some(recv_expr), dafny_m, args, ret_ty)));
                    }
                }
            }
            return Ok(None);
        }
        let py::Expr::Name(callee) = call.func.as_ref() else {
            return Ok(None);
        };
        let callee_name = callee.id.as_str();
        let Some(ResolvedSymbol::Function {
            module: def_mod,
            stmt_idx,
        }) = self.loader.resolve_symbol(module, callee_name)?
        else {
            return Ok(None);
        };
        let meta = self.register_fn_sig(&def_mod, callee_name, stmt_idx)?;
        if !meta.is_method {
            return Ok(None);
        }
        let (meta, args) = self.bind_helper(module, callee_name, meta, call, env, line)?;
        Ok(Some((None, meta.name, args, meta.ret_ty)))
    }

    pub(super) fn fresh_local_name(&self, env: &LocalEnv, base: &str) -> String {
        if !env.has_dafny_name(base) {
            return base.to_string();
        }
        let mut n = 0;
        loop {
            let cand = format!("{base}_{n}");
            if !env.has_dafny_name(&cand) {
                return cand;
            }
            n += 1;
        }
    }

    // A user target named i must not shadow the counter that advances the loop.
    fn loop_index_avoiding_target(&self, env: &LocalEnv, target: &py::Expr) -> String {
        if !self.python_mode {
            return self.fresh_index_name(env);
        }
        let targets = match target {
            py::Expr::Tuple(t) => t.elts.as_slice(),
            _ => std::slice::from_ref(target),
        };
        let names = targets
            .iter()
            .filter_map(py::Expr::as_name_expr)
            .map(|n| sanitize_ident(n.id.as_str()))
            .collect();
        self.fresh_index_name_avoiding(env, &names)
    }

    pub(super) fn fresh_index_name(&self, env: &LocalEnv) -> String {
        if !env.has_dafny_name("i") {
            return "i".to_string();
        }
        let mut n = 1;
        loop {
            let cand = format!("i_{n}");
            if !env.has_dafny_name(&cand) {
                return cand;
            }
            n += 1;
        }
    }
}

/// Python assignments rebind parameter names locally. A Dafny method input
/// itself is immutable, and its contract must still see the original value.
pub(super) fn localize_rebound_params(function: &mut FunctionDecl) {
    fn writes(stmts: &[Stmt], name: &str) -> bool {
        stmts.iter().any(|stmt| match bare(stmt) {
            Stmt::Assign { var, .. }
            | Stmt::MethodCallAssign {
                var,
                declare: false,
                ..
            } => var == name,
            Stmt::MethodCallUnpack { vars, .. } => {
                vars.iter().any(|(var, declare)| !declare && var == name)
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => writes(then_body, name) || writes(else_body, name),
            Stmt::Match { arms, .. } => arms.iter().any(|(_, body)| writes(body, name)),
            Stmt::While { body, .. } => writes(body, name),
            _ => false,
        })
    }

    let Some(FnBody::Stmts(stmts)) = &mut function.body else {
        return;
    };
    for p in function.params.iter().rev() {
        if writes(stmts, &p.name) {
            stmts.insert(
                0,
                Stmt::VarDecl {
                    var: p.name.clone(),
                    ty: Some(p.ty.clone()),
                    val: Expr::Var(p.name.clone()),
                },
            );
        }
    }
}
