//! Keep a selected root's full domain. At a call site only, instantiate
//! object parameters from the actual typed arguments and verify that body.
use super::*;

pub(super) enum Binding {
    Declared,
    Specialize { element: Option<Type> },
}

impl Lowerer {
    pub(super) fn bind_helper(
        &mut self,
        caller: &str,
        name: &str,
        mut meta: FnMeta,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(FnMeta, Vec<Expr>), VerifyError> {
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
            // For a helper returning T, infer T from concrete sequence
            // arguments. Keep the selected root's generic signature intact.
            let result = match &meta.ret_ty {
                Type::Result(ok, _) => ok.as_ref(),
                other => other,
            };
            let element = match function
                .type_params
                .as_ref()
                .map(|tp| tp.type_params.as_slice())
            {
                Some([py::TypeParam::TypeVar(tv)])
                    if tv.bound.is_none()
                        && tv.default.is_none()
                        && function
                            .returns
                            .as_deref()
                            .and_then(py::Expr::as_name_expr)
                            .is_some_and(|n| n.id.as_str() == tv.name.as_str())
                        && *result == Type::Opaque(sanitize_ident(tv.name.as_str())) =>
                {
                    Some(result.clone())
                }
                _ => None,
            };
            // Infer a single unconstrained T from a statically resolved
            // constructor in Callable[[...], T]. Re-lower the annotated return
            // with that binding before checking the specialized helper body.
            if let Some([py::TypeParam::TypeVar(tv)]) = function
                .type_params
                .as_ref()
                .map(|tp| tp.type_params.as_slice())
                && tv.bound.is_none()
                && tv.default.is_none()
                && let Some(annotation) = function.returns.as_deref()
                && !matches!(meta.ret_ty, Type::Result(..) | Type::Unit)
            {
                let key = tv.name.to_string();
                let opaque = Type::Opaque(sanitize_ident(&key));
                for (idx, (param, ty, _, _)) in params.iter_mut().enumerate() {
                    let Type::Callable { result, .. } = ty else {
                        continue;
                    };
                    if **result != opaque {
                        continue;
                    }
                    let arg = call.arguments.args.get(idx).or_else(|| {
                        call.arguments
                            .keywords
                            .iter()
                            .find(|kw| kw.arg.as_deref() == Some(param.as_str()))
                            .map(|kw| &kw.value)
                    });
                    let Some(py::Expr::Name(n)) = arg else {
                        continue;
                    };
                    let id = n.id.as_str();
                    if env.vars.contains_key(id) || env.local_fns.contains_key(id) {
                        continue;
                    }
                    let annotation = annotation.clone();
                    if let Some(ResolvedSymbol::Class {
                        module: source,
                        stmt_idx,
                    }) = self.loader.resolve_symbol(caller, id)?
                    {
                        let actual =
                            self.register_class_with_args(&source, stmt_idx, Some(vec![]))?;
                        let previous = std::mem::replace(
                            &mut self.type_param_bounds,
                            HashMap::from([(key, actual.clone())]),
                        );
                        let ret = self.lower_type(&meta.module, &annotation);
                        self.type_param_bounds = previous;
                        meta.ret_ty = ret?;
                        **result = actual;
                    }
                    break;
                }
            }
            Binding::Specialize { element }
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
            element: Some(variable),
        } = binding
        {
            let mut selected = None;
            for (p, (_, ty, _, _)) in meta.params.iter().zip(&params) {
                if let (Type::Seq(before), Type::Seq(after)) = (&p.ty, ty)
                    && **before == variable
                {
                    if selected.is_some_and(|t| t != after.as_ref()) {
                        return Err(self.err_at(
                            caller,
                            line,
                            "inconsistent generic sequence elements",
                        ));
                    }
                    selected = Some(after.as_ref());
                }
            }
            if let Some(ty) = selected {
                match &mut meta.ret_ty {
                    Type::Result(ok, _) => **ok = ty.clone(),
                    other if *other == variable || *other == *ty => *other = ty.clone(),
                    _ => return Err(self.err_at(caller, line, "inconsistent generic result")),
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
        Expr::UnaryOp {
            op: UnaryOp::Not,
            expr,
        } => known_bool(expr).map(|v| !v),
        _ => None,
    }
}
