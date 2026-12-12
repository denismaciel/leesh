//! Decorate once per input, sort the pairs stably, then project the values.
//! The comparator sees the entire key, including every field of a tuple.
use super::*;

fn ordered(ty: &Type) -> bool {
    match ty {
        Type::Int
        | Type::Real
        | Type::Date
        | Type::DateTime
        | Type::TimeDelta
        | Type::Str
        | Type::Uuid => true,
        Type::Tuple(fields) => !fields.is_empty() && fields.iter().all(ordered),
        _ => false,
    }
}

fn indexed(seq: &str, index: &str) -> Expr {
    Expr::Index {
        target: Box::new(Expr::Var(seq.into())),
        index: Box::new(Expr::Var(index.into())),
    }
}

fn project(seq: &str, idx: &str, body: Expr) -> Expr {
    Expr::SeqMap {
        idx_var: idx.into(),
        len: Box::new(Expr::Len(Box::new(Expr::Var(seq.into())))),
        body: Box::new(body),
    }
}

impl Lowerer {
    pub(super) fn python_sort(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
        values: Expr,
        elem: Type,
    ) -> Result<(Expr, Type), VerifyError> {
        self.check_builtin(module, "sorted", env, line)?;
        if elem == Type::Int && call.arguments.keywords.is_empty() {
            return Ok((
                Expr::Call {
                    callee: "PySortInts".into(),
                    args: vec![values],
                },
                Type::Seq(Box::new(elem)),
            ));
        }
        let mut key = None;
        let mut reverse = None;
        for kw in &call.arguments.keywords {
            match kw.arg.as_deref() {
                Some("key") if key.is_none() => key = Some(&kw.value),
                Some("reverse") if reverse.is_none() => {
                    let (v, t) = self.lower_expr(module, &kw.value, env, Some(&Type::Bool))?;
                    if t != Type::Bool {
                        return Err(self.err_at(module, line, "sorted reverse must be a boolean"));
                    }
                    reverse = Some(v);
                }
                _ => return Err(self.err_at(module, line, "unsupported sorted arguments")),
            }
        }
        let cmp = self.alloc_helper_name("sort'lt");
        let xs = format!("{cmp}'xs");
        let idx = format!("{cmp}'i");
        let item = format!("{cmp}'item");

        let value = Expr::Var(item.clone());
        let (key_value, key_type) = match key {
            // Distinct mapping keys decide the comparison before Python
            // would ever compare the values (which may be unordered).
            None | Some(py::Expr::NoneLiteral(_))
                if let Type::Tuple(fields) = &elem
                    && fields.len() == 2
                    && matches!(&values, Expr::Let{val,..} if matches!(&**val, Expr::MapKeysSeq(_)))
                    && matches!(&call.arguments.args[0], py::Expr::Call(c) if matches!(c.func.as_ref(),py::Expr::Attribute(a) if a.attr.as_str()=="items")) =>
            {
                (
                    Expr::TupleIndex {
                        target: Box::new(value.clone()),
                        index: 0,
                    },
                    fields[0].clone(),
                )
            }
            Some(py::Expr::Name(n))
                if n.id.as_str() == "len"
                    && matches!(
                        elem,
                        Type::Str | Type::Seq(_) | Type::Set(_) | Type::Map(..)
                    ) =>
            {
                self.check_builtin(module, "len", env, line)?;
                (Expr::Len(Box::new(value.clone())), Type::Int)
            }
            Some(py::Expr::Name(n))
                if !env.vars.contains_key(n.id.as_str())
                    && !env.local_fns.contains_key(n.id.as_str()) =>
            {
                self.loader.get(module).require_unique(n.id.as_str())?;
                let Some(ResolvedSymbol::Function {
                    module: def,
                    stmt_idx,
                }) = self.loader.resolve_symbol(module, n.id.as_str())?
                else {
                    return Err(self.err_at(module, line, "unsupported sorted key function"));
                };
                let py::Stmt::FunctionDef(f) = &self.loader.get(&def).stmts[stmt_idx] else {
                    unreachable!()
                };
                if f.parameters.args.len() != 1
                    || !f.parameters.kwonlyargs.is_empty()
                    || !f.parameters.posonlyargs.is_empty()
                    || f.parameters.vararg.is_some()
                    || f.parameters.kwarg.is_some()
                    || !f.decorator_list.is_empty()
                    || f.is_async
                {
                    return Err(self.err_at(module, line, "expected unary sorted key function"));
                }
                let name = f.name.to_string();
                let meta = self.register_fn_sig(&def, &name, stmt_idx)?;
                self.enqueue_fn((def, name));
                if meta.is_method
                    || meta.params.len() != 1
                    || matches!(meta.ret_ty, Type::Result(..))
                {
                    return Err(self.err_at(module, line, "sorted key must be a pure function"));
                }
                let arg = self.coerce_expr(value.clone(), &elem, &meta.params[0].ty, line)?;
                (
                    Expr::Call {
                        callee: meta.name,
                        args: vec![arg],
                    },
                    meta.ret_ty,
                )
            }
            None | Some(py::Expr::NoneLiteral(_)) => (value.clone(), elem.clone()),
            Some(py::Expr::Lambda(lam))
                if let Some(params) = &lam.parameters
                    && params.args.len() == 1
                    && params.posonlyargs.is_empty()
                    && params.kwonlyargs.is_empty()
                    && params.vararg.is_none()
                    && params.kwarg.is_none()
                    && params.args[0].default.is_none() =>
            {
                let mut scope = env.clone();
                scope.insert(
                    params.args[0].parameter.name.to_string(),
                    item.clone(),
                    elem.clone(),
                );
                self.lower_expr(module, &lam.body, &scope, None)?
            }
            Some(py::Expr::Attribute(a))
                if elem == Type::Str
                    && matches!(a.value.as_ref(), py::Expr::Name(n) if n.id.as_str()=="str") =>
            {
                self.check_builtin(module, "str", env, line)?;
                let k = match a.attr.as_str() {
                    "casefold" => Expr::Casefold(Box::new(value.clone())),
                    "lower" => Expr::Lower(Box::new(value.clone())),
                    "upper" => Expr::Upper(Box::new(value.clone())),
                    _ => return Err(self.err_at(module, line, "unsupported string sort key")),
                };
                (k, Type::Str)
            }
            _ => return Err(self.err_at(module, line, "unsupported sorted key function")),
        };
        if !ordered(&key_type) {
            return Err(self.err_at(
                module,
                line,
                format!("unsupported sorted key type {}", key_type.dafny_name()),
            ));
        }
        let compare = self.lower_ordered_compare(
            Expr::Var("a".into()),
            &key_type,
            py::CmpOp::Lt,
            Expr::Var("b".into()),
            &key_type,
            env,
            line,
        )?;
        self.helper_functions.push(FunctionDecl {
            name: cmp.clone(),
            params: ["a", "b"]
                .into_iter()
                .map(|name| Param {
                    name: name.into(),
                    py_name: name.into(),
                    ty: key_type.clone(),
                    default: None,
                })
                .collect(),
            ret_ty: Type::Bool,
            requires: vec![],
            requires_locs: vec![],
            ensures: vec![],
            ensures_locs: vec![],
            decreases: vec![],
            decreases_locs: vec![],
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(compare)),
            loc: Some(self.loc_at(module, line)),
        });
        let keys = project(
            &xs,
            &idx,
            Expr::Let {
                var: item,
                val: Box::new(indexed(&xs, &idx)),
                body: Box::new(key_value),
            },
        );
        let sorted = Expr::Call {
            callee: "Py'SortValues".into(),
            args: vec![
                Expr::Var(xs.clone()),
                keys,
                Expr::Var(cmp),
                reverse.unwrap_or(Expr::BoolLit(false)),
            ],
        };
        Ok((
            Expr::Let {
                var: xs,
                val: Box::new(values),
                body: Box::new(sorted),
            },
            Type::Seq(Box::new(elem)),
        ))
    }
}
