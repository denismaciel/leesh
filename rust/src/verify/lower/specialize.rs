//! Keep a selected root's full domain. At a call site only, instantiate
//! object parameters from the actual typed arguments and verify that body.
use super::*;

pub(super) enum Binding {
    Declared,
    Specialize { variable: Option<String> },
}

// Keep erased collection classes and unchecked callbacks out of synthetic
// projections, which have no source annotation for the binder to consult.
fn unpackable_field(ty: &Type) -> bool {
    match ty {
        Type::Option(inner) => unpackable_field(inner),
        Type::Bool
        | Type::Int
        | Type::Str
        | Type::Bytes
        | Type::Uuid
        | Type::Date
        | Type::DateTime
        | Type::Time
        | Type::TimeDelta
        | Type::Dataclass(_)
        | Type::Enum(_) => true,
        _ => false,
    }
}

impl Lowerer {
    // Expand only reads of already bound tuples. Repeating a call, a field
    // access or a computed expression could duplicate or drop obligations.
    // Keep positional and keyword checks in the normal workspace binder.
    fn expand_tuple_args(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<py::ExprCall>, VerifyError> {
        if !self.python_mode
            || !call
                .arguments
                .args
                .iter()
                .any(|a| matches!(a, py::Expr::Starred(_)))
        {
            return Ok(None);
        }
        let unsupported = || {
            VerifyError::new(format!(
                "line {line}: positional unpacking requires a local fixed tuple of supported values"
            ))
        };
        let mut args = Vec::new();
        for arg in &call.arguments.args {
            let py::Expr::Starred(star) = arg else {
                args.push(arg.clone());
                continue;
            };
            let Some(name) = star.value.as_name_expr() else {
                return Err(unsupported());
            };
            if !env.vars.contains_key(name.id.as_str()) {
                return Err(unsupported());
            }
            let (value, ty) = self.lower_expr(module, &star.value, env, None)?;
            let Type::Tuple(fields) = ty else {
                return Err(unsupported());
            };
            if fields.len() < 2
                || !is_cheap_scrutinee(&value)
                || !fields.iter().all(unpackable_field)
            {
                return Err(unsupported());
            }
            for i in 0..fields.len() {
                let index = py::Expr::NumberLiteral(py::ExprNumberLiteral {
                    node_index: Default::default(),
                    range: star.range(),
                    value: py::Number::Int((i as u64).into()),
                });
                args.push(py::Expr::Subscript(py::ExprSubscript {
                    node_index: Default::default(),
                    range: star.range(),
                    value: star.value.clone(),
                    slice: Box::new(index),
                    ctx: py::ExprContext::Load,
                }));
            }
        }
        let mut expanded = call.clone();
        expanded.arguments.args = args.into();
        Ok(Some(expanded))
    }

    pub(super) fn bind_helper(
        &mut self,
        caller: &str,
        name: &str,
        mut meta: FnMeta,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(FnMeta, Vec<Expr>), VerifyError> {
        let expanded = self.expand_tuple_args(caller, call, env, line)?;
        let call = expanded.as_ref().unwrap_or(call);
        let mut params = meta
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
            .collect::<Vec<_>>();
        let binding = if self.python_mode {
            let function = Self::get_fn_def_stmt(
                self.loader.get(&meta.module),
                meta.stmt_idx,
                meta.class_body_idx,
            );
            let signature = &function.parameters;
            if call.arguments.args.len() > signature.posonlyargs.len() + signature.args.len()
                || call.arguments.keywords.iter().any(|kw| {
                    signature
                        .posonlyargs
                        .iter()
                        .any(|arg| kw.arg.as_deref() == Some(arg.parameter.name.as_str()))
                })
            {
                return Err(self.err_at(
                    caller,
                    line,
                    format!("invalid argument binding for `{name}`"),
                ));
            }
            // Infer a single unconstrained type variable from the concrete
            // sequence elements and checked callback results at this call.
            let variable = match function
                .type_params
                .as_ref()
                .map(|tp| tp.type_params.as_slice())
            {
                Some([py::TypeParam::TypeVar(tv)])
                    if tv.bound.is_none() && tv.default.is_none() =>
                {
                    Some(tv.name.to_string())
                }
                _ => None,
            };
            Binding::Specialize { variable }
        } else {
            Binding::Declared
        };
        let args = self.bind_slots(
            caller,
            &meta.module,
            name,
            &mut params,
            &call.arguments,
            env,
            line,
            &binding,
        )?;
        if let Binding::Specialize {
            variable: Some(key),
        } = binding
        {
            let variable = Type::Opaque(sanitize_ident(&key));
            let mut selected = None;
            for (p, (_, ty, _, _)) in meta.params.iter().zip(&params) {
                let (before, after) = match (&p.ty, ty) {
                    (Type::Seq(a), Type::Seq(b))
                    | (Type::Callable { result: a, .. }, Type::Callable { result: b, .. }) => {
                        (a, b)
                    }
                    _ => continue,
                };
                if **before == variable && **after != variable {
                    if selected.is_some_and(|t| t != after.as_ref()) {
                        return Err(self.err_at(caller, line, "inconsistent generic result types"));
                    }
                    selected = Some(after.as_ref());
                }
            }
            if let Some(ty) = selected {
                let f = Self::get_fn_def_stmt(
                    self.loader.get(&meta.module),
                    meta.stmt_idx,
                    meta.class_body_idx,
                );
                let annotation = f.returns.clone().ok_or_else(|| {
                    self.err_at(caller, line, "missing generic return annotation")
                })?;
                let previous = std::mem::replace(
                    &mut self.type_param_bounds,
                    HashMap::from([(key, ty.clone())]),
                );
                let result = self.lower_type(&meta.module, &annotation);
                self.type_param_bounds = previous;
                match &mut meta.ret_ty {
                    Type::Result(ok, _) => **ok = result?,
                    Type::Unit => (),
                    other => *other = result?,
                }
            }
        }
        self.check_sequence_arguments(caller, &meta, env, call, &args, line)?;
        if meta
            .params
            .iter()
            .zip(&params)
            .all(|(p, slot)| p.ty == slot.1)
        {
            self.enqueue_fn((meta.module.clone(), name.to_string()));
            return Ok((meta, args));
        }
        // Every call passes all arguments explicitly, including defaults.
        // Never reinterpret a Python default at a different specialization.
        for (param, (_, ty, _, _)) in meta.params.iter_mut().zip(params) {
            param.ty = ty;
            param.default_expr = None;
        }
        // Reuse a specialization across aliases and recursive calls. Reject
        // unbounded polymorphic recursion instead of growing the worklist.
        let mut count = 0;
        for ((module, key), existing) in &self.fn_meta {
            if *module == meta.module && existing.stmt_idx == meta.stmt_idx && key.starts_with('#')
            {
                if existing
                    .params
                    .iter()
                    .map(|p| &p.ty)
                    .eq(meta.params.iter().map(|p| &p.ty))
                {
                    return Ok((existing.clone(), args));
                }
                count += 1;
            }
        }
        if count >= 32 {
            return Err(self.err_at(
                caller,
                line,
                format!("too many object specializations for `{name}`"),
            ));
        }
        self.refine_helper_return(&mut meta)?;
        let key = (meta.module.clone(), format!("#{}#{count}", meta.stmt_idx));
        meta.name = format!("{}'typed'{count}", meta.name);
        self.fn_meta.insert(key.clone(), meta.clone());
        self.enqueue_fn(key);
        Ok((meta, args))
    }
}

// A specialized helper can have branches that no longer type-check for
// this input. Only prune literal boolean results. In particular a Let with
// a constructor check or an assertion must still be evaluated.
pub(super) fn known_bool(test: &Expr) -> Option<bool> {
    match test {
        Expr::BoolLit(b) => Some(*b),
        Expr::BinOp {
            op: BinOp::Or,
            left,
            right,
        } => Some(known_bool(left)? | known_bool(right)?),
        Expr::BinOp {
            op: BinOp::And,
            left,
            right,
        } => Some(known_bool(left)? & known_bool(right)?),
        Expr::UnaryOp {
            op: UnaryOp::Not,
            expr,
        } => known_bool(expr).map(|v| !v),
        _ => None,
    }
}
