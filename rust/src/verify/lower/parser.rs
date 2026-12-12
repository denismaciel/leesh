//! Inline a source-checked optional or sequence map. A total callback
//! would incorrectly require success even on inputs skipped by the helper.
use super::sequence_class::SequenceClass;
use super::sequence_parser::Inputs;
use super::*;

fn name(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

fn optional_map(pm: &ParsedModule, f: &py::StmtFunctionDef) -> bool {
    let params = &f.parameters;
    let [value, callback] = params.args.as_slice() else {
        return false;
    };
    let start = pm.line_index.line_of(f.name.range().start().to_usize());
    let end = pm.line_index.line_of(f.range().end().to_usize());
    if f.is_async
        || !f.decorator_list.is_empty()
        || !params.posonlyargs.is_empty()
        || !params.kwonlyargs.is_empty()
        || params.vararg.is_some()
        || params.kwarg.is_some()
        || value.default.is_some()
        || callback.default.is_some()
        || pm.specs.fn_specs.contains_key(&start)
        || pm
            .specs
            .inline_specs
            .iter()
            .any(|s| (start..=end).contains(&s.line))
    {
        return false;
    }
    let mut body = f.body.as_slice();
    if body.first().is_some_and(is_docstring_stmt) {
        body = &body[1..];
    }
    let [py::Stmt::Return(r)] = body else {
        return false;
    };
    let Some(py::Expr::If(branch)) = r.value.as_deref() else {
        return false;
    };
    let py::Expr::Compare(test) = branch.test.as_ref() else {
        return false;
    };
    let (skip, invoke) = match test.ops.as_ref() {
        [py::CmpOp::Is] => (&branch.body, &branch.orelse),
        [py::CmpOp::IsNot] => (&branch.orelse, &branch.body),
        _ => return false,
    };
    let py::Expr::Call(call) = invoke.as_ref() else {
        return false;
    };
    let raw = value.parameter.name.as_str();
    matches!(skip.as_ref(), py::Expr::NoneLiteral(_))
        && matches!(test.operands.as_ref(), [subject, py::Expr::NoneLiteral(_)] if name(subject)==Some(raw))
        && name(&call.func) == Some(callback.parameter.name.as_str())
        && call.arguments.keywords.is_empty()
        && matches!(call.arguments.args.as_ref(), [arg] if name(arg)==Some(raw))
}

impl Lowerer {
    pub(super) fn parser_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let [raw, callback] = call.arguments.args.as_ref() else {
            return Ok(None);
        };
        let Some(id) = name(&call.func) else {
            return Ok(None);
        };
        if !matches!(
            callback,
            py::Expr::Lambda(_) | py::Expr::Name(_) | py::Expr::Attribute(_)
        ) || env.bound_arguments != Some(call.arguments.range())
            || !call.arguments.keywords.is_empty()
            || env.vars.contains_key(id)
            || env.local_fns.contains_key(id)
        {
            return Ok(None);
        }
        let Some(ResolvedSymbol::Function {
            module: owner,
            stmt_idx,
        }) = self.loader.resolve_symbol(module, id)?
        else {
            return Ok(None);
        };
        let pm = self.loader.get(&owner);
        let py::Stmt::FunctionDef(f) = &pm.stmts[stmt_idx] else {
            return Ok(None);
        };
        let sequence = if optional_map(pm, f) {
            None
        } else if let Some(inputs) = sequence_parser::recognizes(self, &owner, f)? {
            Some(inputs)
        } else {
            return Ok(None);
        };
        self.check_helper_name(module, id, call.func.range())?;
        pm.require_unique(f.name.as_str())?;
        if let py::Expr::Name(n) = callback {
            let target = n.id.as_str();
            if env.vars.contains_key(target)
                || env.local_fns.contains_key(target)
                || !matches!(
                    self.loader.resolve_symbol(module, target)?,
                    Some(ResolvedSymbol::Function { .. })
                )
            {
                return Ok(None);
            }
            self.check_helper_name(module, target, callback.range())?;
        }
        if let py::Expr::Attribute(attr) = callback {
            let Some(base) = name(&attr.value) else {
                return Ok(None);
            };
            if base == "cls" && env.current_cls.is_some() {
                // Class method resolution below uses the enclosing class.
            } else if !env.vars.contains_key(base)
                && !env.local_fns.contains_key(base)
                && matches!(
                    self.loader.resolve_symbol(module, base)?,
                    Some(ResolvedSymbol::Class { .. })
                )
            {
                self.check_helper_name(module, base, attr.value.range())?;
            } else {
                return Ok(None);
            }
        }
        // A missing key selects the empty default. A present key whose
        // value is None must still fail the parser's list guard.
        let empty_default = if let Some(inputs) = sequence
            && let py::Expr::Call(get) = raw
            && let py::Expr::Attribute(attr) = get.func.as_ref()
            && attr.attr.as_str() == "get"
            && let Some(base) = name(&attr.value)
            && matches!(env.vars.get(base), Some((_, Type::Map(_, v))) if matches!(v.as_ref(), Type::Opaque(n) if n == "PyObject"))
            && get.arguments.keywords.is_empty()
            && let [_, default] = get.arguments.args.as_slice()
            && (matches!(default, py::Expr::List(l) if l.elts.is_empty())
                || matches!(default, py::Expr::Tuple(t) if t.elts.is_empty() && inputs == Inputs::ListsAndTuples))
        {
            let mut lookup = get.clone();
            lookup.arguments.args.pop();
            Some(py::Expr::Call(lookup))
        } else {
            None
        };
        let (source, ty) = self.lower_bound_value(
            module,
            empty_default.as_ref().unwrap_or(raw),
            env,
            None,
            None,
        )?;
        if let Some(inputs) = sequence {
            let kind = self.sequence_class(module, env, raw, &source);
            let (source, ty) = self.coerce_tuple_to_seq_if_unifiable(source, ty, line)?;
            let var = format!("items'{}", call.range().start().to_usize());
            let mut items = Expr::Var(var.clone());
            let mut guards = Vec::new();
            let (ty, path) = match ty {
                Type::Option(t) => {
                    if empty_default.is_none() {
                        guards.push(format!("{var}.Some?"));
                    }
                    items = Expr::OptionValue(Box::new(items));
                    (*t, format!("{var}.value"))
                }
                ty => (ty, var.clone()),
            };
            let element = match ty {
                Type::Opaque(n) if n == "PyObject" => {
                    guards.push(format!("{path}.PyList?"));
                    items = Expr::FieldAccess {
                        target: Box::new(items),
                        field: "py_list".into(),
                    };
                    Type::Opaque(n)
                }
                Type::Seq(inner)
                    if matches!(kind, Some(SequenceClass::List))
                        || (matches!(inputs, Inputs::ListsAndTuples)
                            && matches!(kind, Some(SequenceClass::Tuple))) =>
                {
                    *inner
                }
                _ => {
                    return Err(self.err_at(
                        module,
                        line,
                        "sequence parser requires a known ordered input accepted by its guard",
                    ));
                }
            };
            let (arg, body, result) = self.parser_body(module, call, env, element)?;
            if matches!(
                result,
                Type::Result(..) | Type::Unit | Type::NoneOnly | Type::Callable { .. }
            ) {
                return Err(self.err_at(module, line, "unsupported sequence callback result"));
            }
            let idx = format!("index'{var}");
            let mut mapped = Expr::SeqMap {
                idx_var: idx.clone(),
                len: Box::new(Expr::Len(Box::new(items.clone()))),
                body: Box::new(Expr::Let {
                    var: arg,
                    val: Box::new(Expr::Index {
                        target: Box::new(items),
                        index: Box::new(Expr::Var(idx)),
                    }),
                    body: Box::new(body),
                }),
            };
            for expr in guards.into_iter().rev() {
                mapped = Expr::Assert {
                    expr,
                    loc: Some(self.loc_at(module, line)),
                    body: Box::new(mapped),
                };
            }
            if empty_default.is_some() {
                mapped = Expr::If {
                    cond: Box::new(Expr::OptionIsNone(Box::new(Expr::Var(var.clone())))),
                    then_br: Box::new(Expr::SeqLit(Vec::new())),
                    else_br: Box::new(mapped),
                };
            }
            self.tuple_parser_calls
                .insert((module.to_owned(), call.range()));
            return Ok(Some((
                Expr::Let {
                    var,
                    val: Box::new(source),
                    body: Box::new(mapped),
                },
                Type::Seq(Box::new(result)),
            )));
        }
        if matches!(ty, Type::NoneOnly)
            && let py::Expr::Lambda(lambda) = callback
        {
            self.lambda_scope(module, lambda, env, &[Type::Opaque("PyObject".into())])?;
            if matches!(source, Expr::NoneLit) {
                return Ok(Some((source, ty)));
            }
        }
        if matches!(
            ty,
            Type::Unit | Type::NoneOnly | Type::Result(..) | Type::Callable { .. }
        ) {
            return Err(self.err_at(module, line, "unsupported optional map input"));
        }
        let var = format!("optional'{}", call.range().start().to_usize());
        let value = Expr::Var(var.clone());
        let test = self.build_isinstance_check(&value, &ty, &Type::NoneOnly, line)?;
        let (input, arg_ty) = match ty {
            Type::Option(inner) => (Expr::OptionValue(Box::new(value)), *inner),
            _ => (value, ty),
        };
        let (arg, body, actual) = self.parser_body(module, call, env, arg_ty)?;
        let (mapped, result) = match actual {
            Type::Result(..) | Type::Unit | Type::NoneOnly | Type::Callable { .. } => {
                return Err(self.err_at(module, line, "unsupported optional callback result"));
            }
            Type::Option(_) => (body, actual),
            _ => (Expr::Some(Box::new(body)), Type::Option(Box::new(actual))),
        };
        let present = Expr::Let {
            var: arg,
            val: Box::new(input),
            body: Box::new(mapped),
        };
        Ok(Some((
            Expr::Let {
                var,
                val: Box::new(source),
                body: Box::new(Expr::If {
                    cond: Box::new(test),
                    then_br: Box::new(Expr::NoneLit),
                    else_br: Box::new(present),
                }),
            },
            result,
        )))
    }

    fn parser_body(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        arg_ty: Type,
    ) -> Result<(String, Expr, Type), VerifyError> {
        let raw = &call.arguments.args[0];
        let callback = &call.arguments.args[1];
        let var = format!("parser'{}", call.range().start().to_usize());
        let bound = if let py::Expr::Lambda(lambda) = callback {
            let (scope, params) = self.lambda_scope(module, lambda, env, &[arg_ty])?;
            let (body, actual) =
                self.lower_bound_value(module, &lambda.body, &scope, None, None)?;
            (params[0].name.clone(), body, actual)
        } else {
            // Call the resolved workspace helper with a fresh bound local.
            let arg = format!("input'{var}");
            let mut scope = env.clone();
            scope.insert(arg.clone(), arg.clone(), arg_ty);
            let mut invoke = call.clone();
            invoke.func = Box::new(callback.clone());
            invoke.arguments.args = vec![py::Expr::Name(py::ExprName {
                node_index: Default::default(),
                range: raw.range(),
                id: arg.clone().into(),
                ctx: py::ExprContext::Load,
            })]
            .into();
            let source = py::Expr::Call(invoke);
            let (body, actual) = self.lower_bound_value(module, &source, &scope, None, None)?;
            check_callback(self, module, &source, &body)?;
            (arg, body, actual)
        };
        Ok(bound)
    }
}

// A workspace parser named like a builtin must not silently lower to
// that builtin. Check the actual call, including specialized functions.
pub(super) fn check_callback(
    lowerer: &mut Lowerer,
    module: &str,
    source: &py::Expr,
    value: &Expr,
) -> Result<(), VerifyError> {
    let py::Expr::Call(call) = source else {
        return Ok(());
    };
    let Some(helper) = name(&call.func) else {
        return Ok(());
    };
    let invoked = match value {
        Expr::Let { val, .. } => val.as_ref(), // checked Result binding
        other => other,
    };
    if let Expr::Call { callee, .. } = invoked
        && let Some(ResolvedSymbol::Function {
            module: owner,
            stmt_idx,
        }) = lowerer.loader.resolve_symbol(module, helper)?
        && lowerer
            .fn_meta
            .values()
            .any(|m| m.module == owner && m.stmt_idx == stmt_idx && m.name == *callee)
    {
        return Ok(());
    }
    Err(lowerer.err_node(
        module,
        source.range(),
        "expected a checked workspace parser",
    ))
}
