//! Eager pop defaults on a private, string-keyed dictionary.
use super::*;

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

fn pop(expr: &py::Expr) -> Option<(&str, &py::Expr, &py::Expr)> {
    let py::Expr::Call(c) = expr else { return None };
    let py::Expr::Attribute(a) = c.func.as_ref() else {
        return None;
    };
    let [key, default] = c.arguments.args.as_slice() else {
        return None;
    };
    if a.attr.as_str() != "pop" || !c.arguments.keywords.is_empty() {
        return None;
    }
    Some((name(&a.value)?, key, default))
}

fn parser(expr: &py::Expr) -> Option<(&py::ExprCall, &py::Expr)> {
    let py::Expr::Call(c) = expr else { return None };
    let [arg] = c.arguments.args.as_slice() else {
        return None;
    };
    if !c.arguments.keywords.is_empty() || name(&c.func).is_none() {
        return None;
    }
    Some((c, arg))
}

pub(super) fn candidate(expr: &py::Expr) -> bool {
    pop(expr).is_some() || parser(expr).is_some_and(|(_, arg)| pop(arg).is_some())
}

fn fresh_return(f: &py::StmtFunctionDef) -> bool {
    let mut body = f.body.as_slice();
    if body.first().is_some_and(is_docstring_stmt) {
        body = &body[1..];
    }
    let Some((py::Stmt::Return(r), guards)) = body.split_last() else {
        return false;
    };
    let raises_only = |stmt: &py::Stmt| {
        matches!(stmt, py::Stmt::If(i) if i.elif_else_clauses.is_empty()
            && matches!(i.body.as_slice(), [py::Stmt::Raise(_)]))
    };
    !f.is_async
        && f.decorator_list.is_empty()
        && matches!(
            r.value.as_deref(),
            Some(py::Expr::Dict(_) | py::Expr::DictComp(_))
        )
        && guards.iter().all(raises_only)
        && !py::helpers::any_over_body(body, |e| {
            matches!(e, py::Expr::Yield(_) | py::Expr::YieldFrom(_))
        })
}

// A method updates the owned variable in place. A pure function
// keeps a new lexical binding for each intermediate map instead.
pub(super) enum Bindings<'a> {
    Method(&'a mut Vec<Stmt>),
    Function(&'a mut Vec<(String, Expr)>),
}

impl Bindings<'_> {
    fn declare(&mut self, var: String, ty: &Type, val: Expr) {
        match self {
            Self::Method(out) => out.push(Stmt::VarDecl {
                var,
                ty: Some(ty.clone()),
                val,
            }),
            Self::Function(lets) => lets.push((var, val)),
        }
    }
}

impl Lowerer {
    fn fresh_dictionary(&mut self, module: &str, init: &py::Expr) -> Result<bool, VerifyError> {
        if matches!(init, py::Expr::Dict(_) | py::Expr::DictComp(_)) {
            return Ok(true);
        }
        let py::Expr::Call(call) = init else {
            return Ok(false);
        };
        let Some(id) = name(&call.func) else {
            return Ok(false);
        };
        self.check_helper_name(module, id, call.func.range())?;
        let Some(ResolvedSymbol::Function {
            module: owner,
            stmt_idx,
        }) = self.loader.resolve_symbol(module, id)?
        else {
            return Ok(false);
        };
        let pm = self.loader.get(&owner);
        let py::Stmt::FunctionDef(f) = &pm.stmts[stmt_idx] else {
            return Ok(false);
        };
        pm.require_unique(f.name.as_str())?;
        Ok(fresh_return(f)
            && self
                .fn_meta
                .values()
                .any(|m| m.module == owner && m.stmt_idx == stmt_idx && !m.is_method))
    }

    pub(super) fn pop_assignment(
        &mut self,
        module: &str,
        assignment: &py::StmtAssign,
        env: &mut LocalEnv,
        out: &mut Vec<Stmt>,
        line: usize,
    ) -> Result<Option<py::StmtAssign>, VerifyError> {
        self.lower_pop(module, assignment, env, Bindings::Method(out), line)
    }

    pub(super) fn lower_pop(
        &mut self,
        module: &str,
        assignment: &py::StmtAssign,
        env: &mut LocalEnv,
        mut bindings: Bindings<'_>,
        line: usize,
    ) -> Result<Option<py::StmtAssign>, VerifyError> {
        if !self.python_mode || !candidate(&assignment.value) {
            return Ok(None);
        }
        let wrapper = parser(&assignment.value);
        let mut current = wrapper.map_or(assignment.value.as_ref(), |(_, arg)| arg);
        let Some((container, _, _)) = pop(current) else {
            return Ok(None);
        };
        let invalid = || {
            self.err_node(
                module,
                assignment.range,
                "expected a fresh dictionary with literal string pop keys and None default",
            )
        };
        let [target] = assignment.targets.as_slice() else {
            return Err(invalid());
        };
        if name(target).is_none_or(|n| n == container) {
            return Err(invalid());
        }
        let Some((mut map, Type::Map(key, value))) = env.vars.get(container).cloned() else {
            return Err(invalid());
        };
        let dynamic = matches!(&*value, Type::Opaque(n) if n == "PyObject");
        if *key != Type::Str || !(dynamic || matches!(*value, Type::Str | Type::Int | Type::Bool)) {
            return Err(invalid());
        }
        let mut keys = Vec::new();
        while let Some((receiver, key, default)) = pop(current) {
            let py::Expr::StringLiteral(key) = key else {
                return Err(invalid());
            };
            if receiver != container {
                return Err(invalid());
            }
            keys.push((key.range, key.value.to_str().to_owned()));
            current = default;
        }
        if !matches!(current, py::Expr::NoneLiteral(_)) {
            return Err(invalid());
        }
        let init = mutations::pop_initializer(self, module, assignment.range, container)?;
        if !self.fresh_dictionary(module, &init)? {
            return Err(self.err_node(
                module,
                init.range(),
                "pop requires a fresh local dictionary",
            ));
        }

        // All receivers and keys above are simple local reads and literals.
        // Evaluate each default first, then look up and remove on the updated map.
        let map_ty = Type::Map(key, value.clone());
        let ty = if dynamic {
            (*value).clone()
        } else {
            Type::Option(value)
        };
        let mut fallback = if dynamic {
            self.coerce_expr(Expr::NoneLit, &Type::NoneOnly, &ty, line)?
        } else {
            Expr::NoneLit
        };
        let mut last = String::new();
        for (range, key) in keys.into_iter().rev() {
            let key = Expr::StrLit(key);
            let source = Expr::Var(map.clone());
            let hit = Expr::Index {
                target: Box::new(source.clone()),
                index: Box::new(key.clone()),
            };
            let var = format!("popped'{}", range.start().to_usize());
            bindings.declare(
                var.clone(),
                &ty,
                Expr::If {
                    cond: Box::new(Expr::BinOp {
                        op: BinOp::In,
                        left: Box::new(key.clone()),
                        right: Box::new(source.clone()),
                    }),
                    then_br: Box::new(if dynamic {
                        hit
                    } else {
                        Expr::Some(Box::new(hit))
                    }),
                    else_br: Box::new(fallback),
                },
            );
            let remaining = Expr::BinOp {
                op: BinOp::Sub,
                left: Box::new(source),
                right: Box::new(Expr::SetLit(vec![key])),
            };
            match &mut bindings {
                Bindings::Method(out) => out.push(Stmt::Assign {
                    var: map.clone(),
                    val: remaining,
                }),
                Bindings::Function(lets) => {
                    map = format!("remaining'{}", range.start().to_usize());
                    lets.push((map.clone(), remaining));
                }
            }
            fallback = Expr::Var(var.clone());
            last = var;
        }
        // Inline #@ assertions refer to the original local by name. Shadow it
        // only after every lookup has consumed its own intermediate map.
        if let Bindings::Function(lets) = &mut bindings {
            let original = env.vars[container].0.clone();
            lets.push((original.clone(), Expr::Var(map)));
            map = original;
        }
        env.insert(container.to_owned(), map, map_ty);
        env.insert_method_var(last.clone(), last.clone(), ty);
        let mut rewritten = assignment.clone();
        let read = |id: String| {
            py::Expr::Name(py::ExprName {
                node_index: Default::default(),
                range: assignment.value.range(),
                id: id.into(),
                ctx: py::ExprContext::Load,
            })
        };
        if let Some((call, _)) = wrapper {
            let id = name(&call.func).unwrap();
            self.check_helper_name(module, id, call.func.range())?;
            if !matches!(
                self.loader.resolve_symbol(module, id)?,
                Some(ResolvedSymbol::Function { .. })
            ) || env.vars.contains_key(id)
                || env.local_fns.contains_key(id)
            {
                return Err(self.err_node(
                    module,
                    call.func.range(),
                    "expected a workspace parser after pop",
                ));
            }
            let mut call = call.clone();
            call.arguments.args[0] = read(last);
            let invoke = py::Expr::Call(call);
            let (val, ty) = self.lower_bound_value(module, &invoke, env, None, None)?;
            parser::check_callback(self, module, &invoke, &val)?;
            if !matches!(ty, Type::Str | Type::Int | Type::Bool) {
                return Err(self.err_node(
                    module,
                    invoke.range(),
                    "expected scalar pop parser result",
                ));
            }
            last = format!("parsed'{}", assignment.range.start().to_usize());
            bindings.declare(last.clone(), &ty, val);
            env.insert_method_var(last.clone(), last.clone(), ty);
        }
        *rewritten.value = read(last);
        Ok(Some(rewritten))
    }
}
