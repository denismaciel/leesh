//! Keep a selected root's full domain. At a call site only, instantiate
//! object parameters from the actual typed arguments and verify that body.
use super::*;

pub(super) enum Binding {
    Declared,
    Specialize,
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
            Binding::Specialize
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
            binding,
        )?;
        self.check_sequence_arguments(&meta, env, call, &args, line)?;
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
