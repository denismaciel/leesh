//! Python aggregate operations on materialized values.
use super::*;

// Both Decimal and float lower to real. Keep source evidence for Decimal
// sequences so a Decimal seed never legitimizes adding floats to decimals.
fn decimal_annotation(pm: &ParsedModule, node: &py::Expr) -> bool {
    let element = match node {
        py::Expr::BinOp(b)
            if b.op == py::Operator::BitOr
                && matches!(b.right.as_ref(), py::Expr::NoneLiteral(_)) =>
        {
            b.left.as_ref()
        }
        py::Expr::BinOp(b)
            if b.op == py::Operator::BitOr
                && matches!(b.left.as_ref(), py::Expr::NoneLiteral(_)) =>
        {
            b.right.as_ref()
        }
        _ => node,
    };
    pm.imported_call(element, &LocalEnv::default(), "decimal", "Decimal")
}

impl LocalEnv {
    pub(super) fn decimal_parameters(&mut self, func: &py::StmtFunctionDef, pm: &ParsedModule) {
        for p in func.parameters.iter() {
            if let Some(py::Expr::Subscript(s)) = p.annotation()
                && matches!(self.vars.get(p.name().as_str()), Some((_, Type::Seq(_))))
                && decimal_annotation(pm, &s.slice)
            {
                self.decimal_sequences.insert(p.name().to_string());
            }
        }
    }
}

impl Lowerer {
    pub(super) fn decimal_items(&self, module: &str, env: &LocalEnv, source: &py::Expr) -> bool {
        let (elt, generators) = match source {
            py::Expr::Name(n) => return env.decimal_sequences.contains(n.id.as_str()),
            py::Expr::Call(c)
                if c.arguments.args.len() == 1
                    && c.arguments.keywords.is_empty()
                    && matches!(c.func.as_ref(),py::Expr::Name(n)
                    if matches!(n.id.as_str(),"list"|"tuple") && self.check_builtin(module,n.id.as_str(),env,0).is_ok()) =>
            {
                return self.decimal_items(module, env, &c.arguments.args[0]);
            }
            py::Expr::ListComp(c) => (c.elt.as_ref(), &c.generators),
            py::Expr::Generator(c) => (c.elt.as_ref(), &c.generators),
            _ => return false,
        };
        let [comp] = generators.as_slice() else {
            return false;
        };
        let py::Expr::Name(target) = &comp.target else {
            return false;
        };
        match elt {
            py::Expr::Name(n) if n.id == target.id => self.decimal_items(module, env, &comp.iter),
            py::Expr::Attribute(a) if matches!(a.value.as_ref(),py::Expr::Name(n) if n.id==target.id) =>
            {
                let py::Expr::Name(iter) = &comp.iter else {
                    return false;
                };
                let Some((_, Type::Seq(item))) = env.vars.get(iter.id.as_str()) else {
                    return false;
                };
                let item = match item.as_ref() {
                    Type::Option(inner) => inner.as_ref(),
                    ty => ty,
                };
                let Type::Dataclass(name) = item else {
                    return false;
                };
                let Some(meta) = self.dataclass_meta.get(name) else {
                    return false;
                };
                let pm = self.loader.get(&meta.module);
                let py::Stmt::ClassDef(class) = &pm.stmts[meta.class_stmt_idx] else {
                    return false;
                };
                class.body.iter().any(|stmt|matches!(stmt,py::Stmt::AnnAssign(field)
                    if matches!(field.target.as_ref(),py::Expr::Name(id) if id.id.as_str()==a.attr.as_str())
                    && decimal_annotation(pm,&field.annotation)))
            }
            _ => false,
        }
    }

    pub(super) fn math_bound(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
        floor: bool,
    ) -> Result<(Expr, Type), VerifyError> {
        if call.arguments.args.len() != 1 || !call.arguments.keywords.is_empty() {
            return Err(self.err_at(module, line, "floor and ceil require one positional number"));
        }
        let (arg, ty) = self.lower_expr(module, &call.arguments.args[0], env, Some(&Type::Real))?;
        let real = self.coerce_expr(arg, &ty, &Type::Real, line)?;
        // floor(x) = -ceil(-x), including negative nonintegers.
        let flip = |v| {
            if floor {
                Expr::UnaryOp {
                    op: UnaryOp::Neg,
                    expr: Box::new(v),
                }
            } else {
                v
            }
        };
        Ok((flip(Expr::MathCeil(Box::new(flip(real)))), Type::Int))
    }

    pub(super) fn python_sum(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let (values, start) = match (
            call.arguments.args.as_ref(),
            call.arguments.keywords.as_ref(),
        ) {
            ([xs], []) => (xs, None),
            ([xs, start], []) => (xs, Some(start)),
            ([xs], [kw]) if kw.arg.as_deref() == Some("start") => (xs, Some(&kw.value)),
            _ => return Err(self.err_at(module, line, "expected sum(iterable, start=number)")),
        };
        // Reuse the same recursive sum for an unfiltered identity projection.
        let values = match values {
            py::Expr::Generator(g)
                if let [comp] = g.generators.as_slice()
                    && comp.ifs.is_empty()
                    && !comp.is_async
                    && matches!((&comp.target, g.elt.as_ref()), (py::Expr::Name(n),py::Expr::Name(v)) if n.id==v.id)
                    && matches!(&comp.iter, py::Expr::Name(_)) =>
            {
                &comp.iter
            }
            other => other,
        };
        let (total, ty) = if matches!(values,py::Expr::List(l) if l.elts.is_empty())
            || matches!(values,py::Expr::Tuple(t) if t.elts.is_empty())
        {
            (Expr::IntLit(0), Type::Int)
        } else {
            self.lower_sum_call(module, values, env, line)?
        };
        let Some(start) = start else {
            return Ok((total, ty));
        };
        let (seed, seed_ty) = self.lower_expr(module, start, env, None)?;
        let decimal = matches!(start,py::Expr::Call(c)
            if self.loader.get(module).imported_call(&c.func,env,"decimal","Decimal"));
        if decimal
            && seed_ty == Type::Real
            && (ty == Type::Int || self.decimal_items(module, env, values))
        {
            let total = self.coerce_expr(total, &ty, &Type::Real, line)?;
            return Ok((
                Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(seed),
                    right: Box::new(total),
                },
                Type::Real,
            ));
        }
        if seed_ty != Type::Int {
            return Err(self.err_at(module, line, "unsupported sum start type"));
        }
        let seed = self.coerce_expr(seed, &seed_ty, &ty, line)?;
        Ok((
            Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(seed),
                right: Box::new(total),
            },
            ty,
        ))
    }

    pub(super) fn collection_truth(
        &mut self,
        module: &str,
        arg: &py::Expr,
        any: bool,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if matches!(arg,py::Expr::List(l) if l.elts.is_empty())
            || matches!(arg,py::Expr::Tuple(t) if t.elts.is_empty())
        {
            return Ok((Expr::BoolLit(!any), Type::Bool));
        }
        let elements = match arg {
            py::Expr::List(l) => Some(&l.elts),
            py::Expr::Tuple(t) => Some(&t.elts),
            _ => None,
        };
        if let Some(elements) = elements
            && elements.iter().all(|e| !matches!(e, py::Expr::Starred(_)))
        {
            // Keep each eager evaluation outside the boolean expression. The
            // elements need not have a common type to have truth values.
            let mut bindings = Vec::new();
            for element in elements {
                let (expr, ty) = self.lower_bound_value(module, element, env, None, None)?;
                let var = format!("checked_item'{}", element.range().start().to_usize());
                bindings.push((var, expr, ty));
            }
            let mut result = Expr::BoolLit(!any);
            for (var, _, ty) in bindings.iter().rev() {
                result = Expr::BinOp {
                    op: if any { BinOp::Or } else { BinOp::And },
                    left: Box::new(self.truthy_to_bool(Expr::Var(var.clone()), ty)),
                    right: Box::new(result),
                };
            }
            for (var, expr, _) in bindings.into_iter().rev() {
                if expr != Expr::NoneLit {
                    result = Expr::Let {
                        var,
                        val: Box::new(expr),
                        body: Box::new(result),
                    };
                }
            }
            return Ok((result, Type::Bool));
        }
        let (raw, ty) = self.lower_iterable_expr(module, arg, env, None)?;
        // A tuple or list evaluates every element before the builtin can
        // short-circuit. Binding it once preserves even discarded checks.
        let name = format!("values'{}", arg.range().start().to_usize());
        let xs = Expr::Var(name.clone());
        let result = match &ty {
            Type::Tuple(parts) => {
                let mut acc = Expr::BoolLit(!any);
                for (idx, part) in parts.iter().enumerate().rev() {
                    let item = Expr::TupleIndex {
                        target: Box::new(xs.clone()),
                        index: idx,
                    };
                    acc = Expr::BinOp {
                        op: if any { BinOp::Or } else { BinOp::And },
                        left: Box::new(self.truthy_to_bool(item, part)),
                        right: Box::new(acc),
                    };
                }
                acc
            }
            Type::Str => Expr::BinOp {
                op: if any { BinOp::Gt } else { BinOp::Ge },
                left: Box::new(Expr::Len(Box::new(xs))),
                right: Box::new(Expr::IntLit(0)),
            },
            Type::Seq(elem) | Type::Set(elem) | Type::Map(elem, _) => {
                let var = format!("item'{}", arg.range().start().to_usize());
                let is_seq = matches!(ty, Type::Seq(_));
                let item = if is_seq {
                    Expr::Index {
                        target: Box::new(xs.clone()),
                        index: Box::new(Expr::Var(var.clone())),
                    }
                } else {
                    Expr::Var(var.clone())
                };
                let body = Box::new(self.truthy_to_bool(item, elem));
                let iter = Box::new(xs);
                if any {
                    Expr::Exists {
                        var,
                        iter,
                        is_seq,
                        body,
                    }
                } else {
                    Expr::Forall {
                        var,
                        iter,
                        is_seq,
                        body,
                    }
                }
            }
            _ => return Err(self.err_at(module, line, "unsupported any/all iterable")),
        };
        Ok((
            Expr::Let {
                var: name,
                val: Box::new(raw),
                body: Box::new(result),
            },
            Type::Bool,
        ))
    }
}
