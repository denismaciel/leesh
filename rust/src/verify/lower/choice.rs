//! At a bound call, a linear search returning the matching string is
//! equivalent to the input string once membership has been proved. Keep
//! the original raising method when verifying the helper itself.
use super::*;

fn identifier(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

pub(super) fn search(f: &py::StmtFunctionDef) -> bool {
    let params = &f.parameters;
    let [raw, options] = params.args.as_slice() else {
        return false;
    };
    if f.is_async
        || !f.decorator_list.is_empty()
        || !params.posonlyargs.is_empty()
        || !params.kwonlyargs.is_empty()
        || params.vararg.is_some()
        || params.kwarg.is_some()
        || raw.default.is_some()
        || options.default.is_some()
    {
        return false;
    }
    let item_type = match f.type_params.as_ref().map(|tp| tp.type_params.as_slice()) {
        None => "str",
        Some([py::TypeParam::TypeVar(t)]) if t.bound.is_none() && t.default.is_none() => {
            t.name.as_str()
        }
        _ => return false,
    };
    let Some(py::Expr::Subscript(annotation)) = options.parameter.annotation.as_deref() else {
        return false;
    };
    let args = unpack_subscript_tuple(&annotation.slice);
    let item = match (identifier(&annotation.value), args.as_slice()) {
        (Some("tuple"), [item, py::Expr::EllipsisLiteral(_)]) | (Some("list"), [item]) => *item,
        _ => return false,
    };
    if identifier(item) != Some(item_type)
        || f.returns.as_deref().and_then(identifier) != Some(item_type)
        || !matches!(
            raw.parameter.annotation.as_deref().and_then(identifier),
            Some("object" | "str")
        )
    {
        return false;
    }
    let mut body = f.body.as_slice();
    if body.first().is_some_and(is_docstring_stmt) {
        body = &body[1..];
    }
    let [py::Stmt::For(scan), py::Stmt::Raise(failure)] = body else {
        return false;
    };
    let [py::Stmt::If(test)] = scan.body.as_slice() else {
        return false;
    };
    let [py::Stmt::Return(hit)] = test.body.as_slice() else {
        return false;
    };
    let py::Expr::Compare(compare) = test.test.as_ref() else {
        return false;
    };
    let Some(item) = identifier(&scan.target) else {
        return false;
    };
    let Some(py::Expr::Call(error)) = failure.exc.as_deref() else {
        return false;
    };
    // A yield in the unreachable exception payload still makes the
    // helper a generator, so calling it would never run this search.
    if identifier(&error.func) != Some("ValueError")
        || py::helpers::any_over_body(&body[1..], |expr| {
            matches!(expr, py::Expr::Yield(_) | py::Expr::YieldFrom(_))
        })
    {
        return false;
    }
    let raw = raw.parameter.name.as_str();
    let options = options.parameter.name.as_str();
    // In particular, "for raw in options" would compare the item to itself.
    raw != options
        && item != raw
        && item != options
        && !scan.is_async
        && scan.orelse.is_empty()
        && test.elif_else_clauses.is_empty()
        && identifier(&scan.iter) == Some(options)
        && compare.ops.as_ref() == [py::CmpOp::Eq]
        && identifier(&compare.operands[0]) == Some(raw)
        && identifier(&compare.operands[1]) == Some(item)
        && hit.value.as_deref().and_then(identifier) == Some(item)
        && failure.cause.is_none()
}

impl Lowerer {
    pub(super) fn can_lower_choice(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
    ) -> Result<bool, VerifyError> {
        let Some(name) = identifier(&call.func) else {
            return Ok(false);
        };
        if !self.python_mode
            || call.arguments.args.len() != 2
            || !call.arguments.keywords.is_empty()
            || env.vars.contains_key(name)
            || env.local_fns.contains_key(name)
        {
            return Ok(false);
        }
        let Some(ResolvedSymbol::Function {
            module: owner,
            stmt_idx,
        }) = self.loader.resolve_symbol(module, name)?
        else {
            return Ok(false);
        };
        let pm = self.loader.get(&owner);
        let py::Stmt::FunctionDef(f) = &pm.stmts[stmt_idx] else {
            return Ok(false);
        };
        if !search(f) {
            return Ok(false);
        }
        let first = pm.line_index.line_of(f.name.range().start().to_usize());
        let last = pm.line_index.line_of(f.range.end().to_usize());
        if pm.specs.fn_specs.contains_key(&first)
            || pm
                .specs
                .inline_specs
                .iter()
                .any(|s| (first..=last).contains(&s.line))
        {
            return Ok(false);
        }
        self.check_helper_name(module, name, call.func.range())?;
        pm.require_unique(f.name.as_str())?;
        for builtin in ["object", "str", "tuple", "list", "ValueError"] {
            self.check_builtin(&owner, builtin, &LocalEnv::default(), first)?;
        }
        Ok(true)
    }

    pub(super) fn choice_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        // Only lower_bound_value sets this exact range, including for
        // constructor arguments. No rewriting inside arbitrary subexpressions
        // whose assertions might disappear during simplification.
        if env.bound_arguments != Some(call.arguments.range())
            || !self.can_lower_choice(module, call, env)?
        {
            return Ok(None);
        }
        let (raw, raw_ty) =
            self.lower_bound_value(module, &call.arguments.args[0], env, None, None)?;
        let (options, ty) =
            self.lower_bound_value(module, &call.arguments.args[1], env, None, None)?;
        let (options, ty) = self.coerce_tuple_to_seq_if_unifiable(options, ty, line)?;
        if !matches!(ty, Type::Seq(inner) if *inner == Type::Str) {
            return Err(self.err_at(module, line, "choice helper requires a sequence of strings"));
        }
        let start = call.range().start().to_usize();
        let value = format!("candidate'{start}");
        let choices = format!("choices'{start}");
        let (check, selected) = match raw_ty {
            Type::Str => (format!("{value} in {choices}"), Expr::Var(value.clone())),
            // Restrict success to the actual text tag. Unknown objects
            // could implement arbitrary __eq__, so never infer inequality.
            Type::Opaque(n) if n == "PyObject" => (
                format!("{value}.PyText? && {value}.py_text in {choices}"),
                Expr::FieldAccess {
                    target: Box::new(Expr::Var(value.clone())),
                    field: "py_text".into(),
                },
            ),
            _ => {
                return Err(self.err_at(
                    module,
                    line,
                    "choice helper requires text or a checked object",
                ));
            }
        };
        Ok(Some((
            Expr::Let {
                var: value,
                val: Box::new(raw),
                body: Box::new(Expr::Let {
                    var: choices,
                    val: Box::new(options),
                    body: Box::new(Expr::Assert {
                        expr: check,
                        loc: Some(self.loc_at(module, line)),
                        body: Box::new(selected),
                    }),
                }),
            },
            Type::Str,
        )))
    }
}
