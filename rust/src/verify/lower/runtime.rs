//! Extract predicates from the same Python source used at runtime. Never
//! import an application module or evaluate a decorator during verification.
use super::*;

pub(super) const SOURCE: &str = include_str!("../../../../leesh-core/src/leesh_core/__init__.py");

#[derive(Default)]
pub(super) struct Contracts {
    pub(super) records: HashMap<usize, Vec<py::Expr>>,
    pub(super) functions: HashMap<usize, Vec<(String, py::ExprLambda)>>,
}

fn role<'a>(pm: &'a ParsedModule, expr: &py::Expr) -> Option<&'a str> {
    let id = expr.as_name_expr()?.id.as_str();
    pm.require_unique(id).ok()?;
    let imp = pm.imports.get(id)?;
    (imp.module == "leesh_core"
        || (pm.module_name == "leesh_core"
            && pm.source == SOURCE
            && imp.module == "leesh_core.contracts"))
        .then_some(imp.name.as_str())
}

pub(super) fn collection(pm: &ParsedModule, expr: &py::Expr) -> Option<&'static str> {
    match role(pm, expr)? {
        "FrozenMap" => Some("FrozenMap"),
        "SortedTuple" => Some("SortedTuple"),
        "UniqueTuple" => Some("UniqueTuple"),
        _ => None,
    }
}

pub(super) fn sequence_check(kind: &str, ty: &Type, x: &str) -> Result<String, VerifyError> {
    match (kind, ty) {
        ("SortedTuple", Type::Int) => Ok(format!(
            "(forall i' :: 0 < i' < |{x}| ==> {x}[i'-1] <= {x}[i'])"
        )),
        ("UniqueTuple", Type::Int | Type::Str | Type::Bool) => Ok(format!(
            "(forall i', j' :: 0 <= i' < j' < |{x}| ==> {x}[i'] != {x}[j'])"
        )),
        _ => Err(VerifyError::new(
            "unsupported collection element type or constructor",
        )),
    }
}

pub(super) fn prepare(pm: &mut ParsedModule) -> Result<(), VerifyError> {
    for idx in 0..pm.stmts.len() {
        match &pm.stmts[idx] {
            py::Stmt::ClassDef(c) if matches!(c.decorator_list.as_slice(),[d] if role(pm,&d.expression)==Some("record")) =>
            {
                let invalid = || {
                    VerifyError::new(format!(
                        "{}: expected a plain @record with typed fields and single-return @invariant predicates",
                        c.name
                    ))
                };
                if c.arguments.is_some() || c.type_params.is_some() {
                    return Err(invalid());
                }
                let mut checks = Vec::new();
                let mut names = HashSet::new();
                for stmt in &c.body {
                    let name = match stmt {
                        py::Stmt::AnnAssign(a) if a.value.is_none() => {
                            a.target.as_name_expr().ok_or_else(invalid)?.id.as_str()
                        }
                        py::Stmt::FunctionDef(f)
                            if matches!(f.decorator_list.as_slice(),[d] if role(pm,&d.expression)==Some("invariant"))
                                && !f.is_async
                                && f.parameters.len() == 1
                                && f.parameters.args.len() == 1
                                && f.parameters.args[0].parameter.name.as_str() == "self"
                                && f.parameters.args[0].default.is_none()
                                && f.type_params.is_none() =>
                        {
                            let [py::Stmt::Return(r)] = f.body.as_slice() else {
                                return Err(invalid());
                            };
                            checks.push(r.value.as_deref().ok_or_else(invalid)?.clone());
                            f.name.as_str()
                        }
                        _ if is_docstring_stmt(stmt) => continue,
                        _ => return Err(invalid()),
                    };
                    if name.starts_with("__") || !names.insert(name) {
                        return Err(invalid());
                    }
                }
                let py::Stmt::ClassDef(c) = &mut pm.stmts[idx] else {
                    unreachable!()
                };
                // The runtime uses dataclass(frozen=True, slots=True).
                c.decorator_list[0].expression =
                    *ruff_python_parser::parse_expression("dataclass(frozen=True, slots=True)")
                        .unwrap()
                        .into_syntax()
                        .body;
                c.body
                    .retain(|stmt| !matches!(stmt, py::Stmt::FunctionDef(_)));
                pm.runtime.records.insert(idx, checks);
            }
            py::Stmt::FunctionDef(f) if !f.decorator_list.is_empty() => {
                let mut contracts = vec![];
                for dec in &f.decorator_list {
                    let Some(c) = dec.expression.as_call_expr() else {
                        break;
                    };
                    let Some(kind @ ("requires" | "ensures" | "transition")) = role(pm, &c.func)
                    else {
                        break;
                    };
                    let [py::Expr::Lambda(l)] = c.arguments.args.as_slice() else {
                        break;
                    };
                    if !c.arguments.keywords.is_empty() {
                        break;
                    }
                    contracts.push((kind.to_owned(), l.clone()));
                }
                if contracts.len() == f.decorator_list.len() {
                    if f.parameters.vararg.is_some() || f.parameters.kwarg.is_some() {
                        return Err(VerifyError::new("variadic contracts are unsupported"));
                    }
                    let py::Stmt::FunctionDef(f) = &mut pm.stmts[idx] else {
                        unreachable!()
                    };
                    f.decorator_list.clear();
                    pm.runtime.functions.insert(idx, contracts);
                }
            }
            _ => (),
        }
    }
    Ok(())
}

impl Lowerer {
    fn runtime_predicate(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
    ) -> Result<String, VerifyError> {
        // Restrict calls to the pure builtin len. Other calls may have
        // preconditions or effects that must not become assumptions.
        if py::helpers::any_over_expr(expr, |e| match e {
            py::Expr::Call(c) => !c
                .func
                .as_name_expr()
                .is_some_and(|n| n.id.as_str() == "len" && !env.vars.contains_key("len")),
            py::Expr::Name(n) => n.id.as_str() != "len" && !env.vars.contains_key(n.id.as_str()),
            py::Expr::Named(_) | py::Expr::Lambda(_) | py::Expr::Generator(_) => true,
            _ => false,
        }) {
            return Err(self.err_node(
                module,
                expr.range(),
                "unsupported runtime predicate binding or call",
            ));
        }
        if py::helpers::any_over_expr(expr, |e| matches!(e, py::Expr::Call(_))) {
            let line = self
                .loader
                .get(module)
                .line_index
                .line_of(expr.range().start().to_usize());
            self.check_builtin(module, "len", env, line)?;
        }
        let (e, t) = self.lower_expr(module, expr, env, Some(&Type::Bool))?;
        if t != Type::Bool {
            return Err(self.err_node(module, expr.range(), "contract predicate must return bool"));
        }
        Ok(format_expr_for_spec(&e))
    }

    pub(super) fn runtime_invariants(
        &mut self,
        dc: &str,
        name: &str,
    ) -> Result<Vec<String>, VerifyError> {
        let meta = &self.dataclass_meta[dc];
        let module = meta.module.clone();
        let Some(checks) = self
            .loader
            .get(&module)
            .runtime
            .records
            .get(&meta.class_stmt_idx)
            .cloned()
        else {
            return Ok(vec![]);
        };
        let mut env = LocalEnv::default();
        env.insert("self".into(), name.into(), Type::Dataclass(dc.into()));
        checks
            .iter()
            .map(|expr| self.runtime_predicate(&module, expr, &env))
            .collect()
    }

    pub(super) fn runtime_contracts(
        &mut self,
        meta: &FnMeta,
        spec: &mut FnSpec,
        line: usize,
    ) -> Result<(), VerifyError> {
        let pm = self.loader.get(&meta.module);
        let f = Self::get_fn_def_stmt(pm, meta.stmt_idx, meta.class_body_idx);
        let predicate = |annotation: Option<&py::Expr>,
                         ty: &Type,
                         name: &str|
         -> Result<Option<String>, VerifyError> {
            if let Some(py::Expr::Subscript(s)) = annotation
                && let Some(kind) = collection(pm, &s.value)
                && let Type::Seq(inner) = ty
            {
                return sequence_check(kind, inner, name).map(Some);
            }
            Ok(None)
        };
        for param in f.parameters.iter() {
            if let Some(p) = meta
                .params
                .iter()
                .find(|p| p.py_name == param.name().as_str())
                && let Some(check) = predicate(param.annotation(), &p.ty, &p.name)?
            {
                spec.requires.push(check);
                spec.requires_lines.push(line);
            }
        }
        if let Some(check) = predicate(f.returns.as_deref(), &meta.ret_ty, "result")? {
            spec.ensures.push(check);
            spec.ensures_lines.push(line);
        }
        for p in &meta.params {
            if let Type::Dataclass(dc) = &p.ty {
                for predicate in self.runtime_invariants(dc, &p.name)? {
                    spec.requires.push(predicate);
                    spec.requires_lines.push(line);
                }
            }
        }
        let Some(contracts) = self
            .loader
            .get(&meta.module)
            .runtime
            .functions
            .get(&meta.stmt_idx)
            .cloned()
        else {
            return Ok(());
        };
        // Outer wrappers check inputs first and outputs last. Preserve
        // short-circuit guards for the definedness of later predicates.
        let (pre, post): (Vec<_>, Vec<_>) = contracts
            .into_iter()
            .partition(|(kind, _)| kind == "requires");
        for (kind, lambda) in pre.into_iter().chain(post.into_iter().rev()) {
            let error =
                || VerifyError::new(format!("line {line}: invalid @{kind} predicate signature"));
            let Some(parameters) = lambda.parameters.as_ref() else {
                return Err(error());
            };
            let mut env = LocalEnv::default();
            let mut bindings = Vec::new();
            if kind == "requires" {
                for p in &meta.params {
                    bindings.push((p.name.clone(), p.ty.clone()));
                }
            } else {
                if matches!(meta.ret_ty, Type::Result(..)) {
                    return Err(error());
                }
                if kind == "transition" {
                    let p = meta.params.first().ok_or_else(error)?;
                    if p.ty != meta.ret_ty {
                        return Err(error());
                    }
                    bindings.push((p.name.clone(), p.ty.clone()));
                }
                bindings.push(("result".into(), meta.ret_ty.clone()));
            }
            if parameters.args.len() != bindings.len() || parameters.len() != bindings.len() {
                return Err(error());
            }
            for (p, (name, ty)) in parameters.args.iter().zip(bindings) {
                if p.default.is_some() {
                    return Err(error());
                }
                env.insert(p.parameter.name.to_string(), name, ty);
            }
            let predicate = self.runtime_predicate(&meta.module, &lambda.body, &env)?;
            let loc = self
                .loader
                .get(&meta.module)
                .line_index
                .line_of(lambda.range.start().to_usize());
            if kind == "requires" {
                spec.requires.push(predicate);
                spec.requires_lines.push(loc);
            } else {
                spec.ensures.push(predicate);
                spec.ensures_lines.push(loc);
            }
        }
        Ok(())
    }
}
