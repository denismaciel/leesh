//! Inline a hook in its defining module, with a private receiver binding.
//! Normal return yields the current record. A raise must be unreachable.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};

struct HookScope<'a, 'm> {
    ctx: &'a GuardContext<'m>,
    lowerer: &'a Lowerer,
    invalid: bool,
    branches: usize,
}

impl<'a> Visitor<'a> for HookScope<'_, '_> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        match stmt {
            py::Stmt::If(i) => self.branches += 1 + i.elif_else_clauses.len(),
            py::Stmt::Return(_)
            | py::Stmt::Raise(_)
            | py::Stmt::Expr(_)
            | py::Stmt::Assign(_)
            | py::Stmt::AnnAssign(_)
            | py::Stmt::Assert(_) => (),
            _ => self.invalid = true,
        }
        visitor::walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        match expr {
            // The object is under construction. Do not let an alias escape
            // and then read an obsolete snapshot after a field write.
            py::Expr::Attribute(a)
                if a.value
                    .as_name_expr()
                    .is_some_and(|n| n.id.as_str() == "self") =>
            {
                self.invalid |=
                    a.ctx != py::ExprContext::Load || self.ctx.data_field(expr).is_none();
                return;
            }
            py::Expr::Call(c)
                if let Some(a) = c.func.as_attribute_expr()
                    && a.value
                        .as_name_expr()
                        .is_some_and(|n| n.id.as_str() == "self") =>
            {
                self.invalid |= !self
                    .ctx
                    .helper(a.attr.as_str())
                    .is_some_and(|f| f.decorator_list.is_empty() && !f.is_async);
                self.visit_arguments(&c.arguments);
                return;
            }
            py::Expr::Call(c) if let Some(n) = c.func.as_name_expr() => {
                let name = n.id.as_str();
                self.invalid |= self
                    .lowerer
                    .check_helper_name(&self.ctx.meta.module, name, n.range())
                    .is_err()
                    || matches!(
                        name,
                        "len"
                            | "bool"
                            | "int"
                            | "str"
                            | "float"
                            | "min"
                            | "max"
                            | "sum"
                            | "any"
                            | "all"
                            | "abs"
                            | "isinstance"
                            | "tuple"
                            | "list"
                            | "set"
                            | "frozenset"
                            | "dict"
                            | "sorted"
                    ) && !self.ctx.unshadowed(name);
            }
            py::Expr::Call(c)
                if c.func
                    .as_attribute_expr()
                    .is_some_and(|a| a.attr.as_str() == "__setattr__")
                    && let [_, _, rhs] = c.arguments.args.as_slice() =>
            {
                self.visit_expr(rhs);
                return;
            }
            py::Expr::Name(n) if n.id.as_str() == "self" => self.invalid = true,
            py::Expr::Lambda(_) | py::Expr::Yield(_) | py::Expr::YieldFrom(_) => {
                self.invalid = true
            }
            _ => (),
        }
        visitor::walk_expr(self, expr);
    }
}

pub(super) fn supported(
    lowerer: &Lowerer,
    ctx: &GuardContext<'_>,
    hook: &py::StmtFunctionDef,
) -> bool {
    let mut scope = HookScope {
        ctx,
        lowerer,
        invalid: false,
        branches: 0,
    };
    scope.visit_body(&hook.body);
    // Each non-returning branch can duplicate its continuation.
    plain_method(hook) && !scope.invalid && scope.branches <= 10
}

impl Lowerer {
    pub(super) fn lower_hook_body(
        &mut self,
        module: &str,
        dc: &str,
        hook: &py::StmtFunctionDef,
        record: &str,
    ) -> Result<Expr, VerifyError> {
        let pm = self.loader.get(module);
        let start = pm.line_index.line_of(hook.name.range().start().to_usize());
        let end = pm.line_index.line_of(hook.range().end().to_usize());
        if pm.specs.fn_specs.contains_key(&start)
            || pm
                .specs
                .inline_specs
                .iter()
                .any(|s| (start..=end).contains(&s.line))
        {
            return Err(self.err_at(
                module,
                start,
                "unsupported post-init scope or specification",
            ));
        }
        mutations::validate(self, module, hook, None)?;
        if !self.active_hooks.insert(dc.into()) {
            return Err(self.err_at(module, start, "recursive post-init construction"));
        }
        let ty = Type::Dataclass(dc.into());
        let mut env = LocalEnv {
            post_init: true,
            ..Default::default()
        };
        env.insert("self".into(), record.into(), ty.clone());
        let result = self.lower_stmts(
            module,
            &hook.body.iter().collect::<Vec<_>>(),
            &env,
            &ty,
            &[],
            start,
        );
        self.active_hooks.remove(dc);
        result
    }

    pub(in crate::verify::lower) fn hook_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        source: &py::Expr,
        env: &mut LocalEnv,
        line: usize,
    ) -> Result<(String, Expr), VerifyError> {
        if let Some(a) = call.func.as_attribute_expr()
            && a.attr.as_str() == "__setattr__"
        {
            let invalid = || {
                self.err_at(
                    module,
                    line,
                    "expected object.__setattr__ on a known scalar or record field",
                )
            };
            let [py::Expr::Name(target), py::Expr::StringLiteral(key), rhs] =
                call.arguments.args.as_slice()
            else {
                return Err(invalid());
            };
            let (old, ty) = &env.vars["self"];
            let Type::Dataclass(dc) = ty else {
                return Err(invalid());
            };
            if !call.arguments.keywords.is_empty()
                || target.id.as_str() != "self"
                || !a
                    .value
                    .as_name_expr()
                    .is_some_and(|n| n.id.as_str() == "object")
            {
                return Err(invalid());
            }
            self.check_builtin(module, "object", env, line)?;
            self.check_helper_name(module, "object", a.range())?;
            let meta = &self.dataclass_meta[dc];
            let field = meta
                .fields
                .iter()
                .find(|f| f.py_name == key.value.to_str())
                .ok_or_else(invalid)?;
            let inner = match &field.ty {
                Type::Option(inner) => inner.as_ref(),
                t => t,
            };
            if meta.methods.contains_key(&field.py_name)
                || !matches!(
                    inner,
                    Type::Bool
                        | Type::Int
                        | Type::Real
                        | Type::Str
                        | Type::Dataclass(_)
                        | Type::Enum(_)
                )
            {
                return Err(invalid());
            }
            let (name, expected) = (field.name.clone(), field.ty.clone());
            let (e, t) = self.lower_bound_value(module, rhs, env, Some(&expected), None)?;
            let update = Expr::DatatypeUpdate {
                target: Box::new(Expr::Var(old.clone())),
                updates: vec![(name, self.coerce_expr(e, &t, &expected, line)?)],
            };
            let var = self.fresh_local_name(env, "updated_record");
            env.insert("self".into(), var.clone(), ty.clone());
            return Ok((var, update));
        }
        let (e, _) = self.lower_bound_value(module, source, env, None, None)?;
        Ok((self.fresh_local_name(env, "post_init_check"), e))
    }
}
