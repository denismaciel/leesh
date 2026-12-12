//! Lift a captureless callback into a total, independently verified function.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};
use ruff_text_size::TextRange;
use std::collections::BTreeSet;

// An enclosing assignment after the call still makes a name local in
// Python. Starting with an empty environment alone could silently turn that
// capture into a reference to a module constant, function or builtin.
struct Scope<'a> {
    lambda: TextRange,
    outer: HashSet<&'a str>,
    reads: BTreeSet<&'a str>,
    calls: HashSet<&'a str>,
    invalid: bool,
}

impl<'a> Visitor<'a> for Scope<'a> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        let binding = match stmt {
            py::Stmt::FunctionDef(f) => Some(f.name.as_str()),
            py::Stmt::ClassDef(c) => Some(c.name.as_str()),
            _ => None,
        };
        if let Some(name) = binding {
            self.outer.insert(name);
            if !stmt.range().contains_range(self.lambda) {
                return;
            }
        }
        visitor::walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if self.lambda.contains_range(expr.range()) {
            match expr {
                py::Expr::Name(n) if n.ctx == py::ExprContext::Load => {
                    self.reads.insert(n.id.as_str());
                }
                py::Expr::Call(call) if let py::Expr::Name(n) = call.func.as_ref() => {
                    self.calls.insert(n.id.as_str());
                }
                py::Expr::Named(_)
                | py::Expr::Yield(_)
                | py::Expr::YieldFrom(_)
                | py::Expr::Await(_) => self.invalid = true,
                py::Expr::Lambda(l) if l.range != self.lambda => self.invalid = true,
                _ => (),
            }
        } else if matches!(expr, py::Expr::Lambda(l) if !l.range.contains_range(self.lambda)) {
            return;
        } else if let py::Expr::Name(n) = expr
            && n.ctx != py::ExprContext::Load
        {
            self.outer.insert(n.id.as_str());
        }
        visitor::walk_expr(self, expr);
    }

    fn visit_parameter(&mut self, param: &'a py::Parameter) {
        if !self.lambda.contains_range(param.range()) {
            self.outer.insert(param.name.as_str());
        }
        visitor::walk_parameter(self, param);
    }

    fn visit_alias(&mut self, a: &'a py::Alias) {
        let name = a.asname.as_ref().unwrap_or(&a.name).as_str();
        self.outer.insert(name.split('.').next().unwrap_or(name));
    }

    fn visit_except_handler(&mut self, handler: &'a py::ExceptHandler) {
        let py::ExceptHandler::ExceptHandler(h) = handler;
        if let Some(n) = &h.name {
            self.outer.insert(n.as_str());
        }
        visitor::walk_except_handler(self, handler);
    }

    fn visit_pattern(&mut self, p: &'a py::Pattern) {
        if let Some(n) = match p {
            py::Pattern::MatchAs(p) => p.name.as_ref(),
            py::Pattern::MatchStar(p) => p.name.as_ref(),
            py::Pattern::MatchMapping(p) => p.rest.as_ref(),
            _ => None,
        } {
            self.outer.insert(n.as_str());
        }
        visitor::walk_pattern(self, p);
    }
}

fn concrete(ty: &Type) -> bool {
    match ty {
        Type::Result(..) | Type::Callable { .. } | Type::NoneOnly | Type::Unit => false,
        Type::Opaque(n) => n == "PyObject",
        Type::Option(t) | Type::Seq(t) | Type::Set(t) => concrete(t),
        Type::Map(k, v) => concrete(k) && concrete(v),
        Type::Tuple(ts) => ts.iter().all(concrete),
        _ => true,
    }
}

impl Lowerer {
    fn callback_scope(&self, module: &str, range: TextRange) -> Result<Scope<'_>, VerifyError> {
        let pm = self.loader.get(module);
        let mut scope = Scope {
            lambda: range,
            outer: HashSet::new(),
            reads: BTreeSet::new(),
            calls: HashSet::new(),
            invalid: false,
        };
        let Some(owner) = pm
            .stmts
            .iter()
            .find(|stmt| stmt.range().contains_range(range))
        else {
            return Err(self.err_node(module, range, "unresolved callback scope"));
        };
        // The enclosing top-level name is a module binding. Walk its
        // contents to collect only the bindings introduced inside it.
        visitor::walk_stmt(&mut scope, owner);
        Ok(scope)
    }

    pub(super) fn check_helper_name(
        &self,
        module: &str,
        id: &str,
        range: TextRange,
    ) -> Result<(), VerifyError> {
        self.loader.get(module).require_unique(id)?;
        if self.callback_scope(module, range)?.outer.contains(id) {
            return Err(self.err_node(
                module,
                range,
                format!("helper `{id}` is shadowed by a local binding"),
            ));
        }
        Ok(())
    }

    pub(super) fn lambda_scope(
        &self,
        module: &str,
        lambda: &py::ExprLambda,
        env: &LocalEnv,
        params: &[Type],
    ) -> Result<(LocalEnv, Vec<Param>), VerifyError> {
        let args = lambda.parameters.as_deref();
        if args.is_some_and(|p| {
            p.vararg.is_some()
                || p.kwarg.is_some()
                || !p.kwonlyargs.is_empty()
                || p.iter_non_variadic_params().any(|a| a.default.is_some())
        }) || args.map_or(0, |p| p.args.len() + p.posonlyargs.len()) != params.len()
            || !params.iter().all(concrete)
        {
            return Err(self.err_node(
                module,
                lambda.range,
                "lambda callback requires a concrete positional signature without defaults",
            ));
        }
        let mut local = LocalEnv::default();
        let mut formals = Vec::new();
        for (i, (arg, ty)) in args
            .into_iter()
            .flat_map(|p| p.iter())
            .zip(params)
            .enumerate()
        {
            let py_name = arg.name().to_string();
            let name = format!("lambda'arg'{}'{i}", lambda.range.start().to_usize());
            local.insert(py_name.clone(), name.clone(), ty.clone());
            formals.push(Param {
                name,
                py_name,
                ty: ty.clone(),
                default: None,
            });
        }
        let pm = self.loader.get(module);
        let scope = self.callback_scope(module, lambda.range)?;
        if scope.invalid {
            return Err(self.err_node(
                module,
                lambda.range,
                "lambda callback requires a pure expression",
            ));
        }
        for id in scope.reads {
            if local.vars.contains_key(id) {
                // A positional value cannot call a builtin or module function
                // with the same spelling.
                if scope.calls.contains(id) {
                    return Err(self.err_node(
                        module,
                        lambda.range,
                        "non-callable lambda parameter",
                    ));
                }
                continue;
            }
            if scope.outer.contains(id)
                || env.vars.contains_key(id)
                || env.local_fns.contains_key(id)
                || matches!(id, "self" | "cls")
            {
                return Err(self.err_node(
                    module,
                    lambda.range,
                    format!("lambda callback captures `{id}`"),
                ));
            }
            pm.require_unique(id)?;
        }
        Ok((local, formals))
    }

    pub(super) fn bind_lambda(
        &mut self,
        module: &str,
        lambda: &py::ExprLambda,
        env: &LocalEnv,
        params: &[Type],
        expected: Option<&Type>,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let (local, formals) = self.lambda_scope(module, lambda, env, params)?;
        let (body, actual) = self.lower_expr(module, &lambda.body, &local, expected)?;
        let result = expected.unwrap_or(&actual);
        if !concrete(result)
            || matches!(
                actual,
                Type::Result(..) | Type::Unit | Type::Callable { .. }
            )
            || (result != &actual
                && !matches!(result, Type::Option(t) if **t == actual || actual == Type::NoneOnly)
                && !matches!(result, Type::Opaque(n) if n == "PyObject"))
        {
            return Err(self.err_node(
                module,
                lambda.range,
                "lambda callback result must have a concrete, matching, non-raising type",
            ));
        }
        let body = self.coerce_expr(body, &actual, result, line)?;
        // No preconditions from the caller: the callback must be defined
        // for its entire declared domain, even if a caller only uses a subset.
        let name = self.alloc_helper_name("lambda'fn");
        self.helper_functions.push(FunctionDecl {
            name: name.clone(),
            params: formals,
            ret_ty: result.clone(),
            requires: vec![],
            requires_locs: vec![],
            ensures: vec![],
            ensures_locs: vec![],
            decreases: vec![],
            decreases_locs: vec![],
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });
        Ok((Expr::Var(name), result.clone()))
    }
}
