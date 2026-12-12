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
