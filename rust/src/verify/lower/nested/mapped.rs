//! An eager map evaluates its input exactly once, then calls the helper
//! once per element. A generator on its own must remain deferred.
use super::*;
use ruff_text_size::TextRange;

impl Lift<'_> {
    pub(super) fn mapped(
        &mut self,
        clauses: &[py::Comprehension],
        element: &mut py::Expr,
        range: TextRange,
        join: bool,
    ) -> Result<Option<py::Expr>, VerifyError> {
        let [clause] = clauses else { return Ok(None) };
        let py::Expr::Name(n) = &clause.target else {
            return Ok(None);
        };
        if clause.is_async || !clause.ifs.is_empty() || !self.named_method(element)? {
            return Ok(None);
        }
        if let py::Expr::Call(call) = element
            && matches!(call.func.as_ref(),py::Expr::Name(c) if c.id == n.id)
        {
            return Err(self.lower.err_node(
                self.module,
                element.range(),
                "comprehension variable shadows the helper",
            ));
        }
        let line = self
            .lower
            .loader
            .get(self.module)
            .line_index
            .line_of(range.start().to_usize());
        let (source, source_ty) =
            self.lower
                .lower_iterable_expr(self.module, &clause.iter, self.env, None)?;
        let (source, source_ty) = self
            .lower
            .coerce_tuple_to_seq_if_unifiable(source, source_ty, line)?;
        let Type::Seq(inner) = &source_ty else {
            return Err(self.lower.err_node(
                self.module,
                clause.iter.range(),
                "mapped method requires a sequence",
            ));
        };
        let offset = range.start().to_usize();
        let input = format!("input'{offset}");
        let index = format!("index'{offset}");
        let item = format!("item'{offset}");
        let output = format!("mapped'{offset}");
        let mut local = self.env.clone();
        local.insert(n.id.to_string(), item.clone(), (**inner).clone());
        let (mut steps, value, ty) = self.arm(element, local)?;
        if join && ty != Type::Str
            || matches!(
                ty,
                Type::Seq(_) | Type::Set(_) | Type::Map(..) | Type::NoneOnly
            )
        {
            return Err(self.lower.err_node(
                self.module,
                range,
                "unsupported mapped method result type",
            ));
        }
        let result = Type::Seq(Box::new(ty));
        let current = Expr::Var(index.clone());
        let sequence = Expr::Var(input.clone());
        let mut body = vec![Stmt::VarDecl {
            var: item,
            ty: None,
            val: Expr::Index {
                target: Box::new(sequence.clone()),
                index: Box::new(current.clone()),
            },
        }];
        body.append(&mut steps);
        body.push(Stmt::Assign {
            var: output.clone(),
            val: Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(Expr::Var(output.clone())),
                right: Box::new(Expr::SeqLit(vec![value])),
            },
        });
        body.push(Stmt::Assign {
            var: index.clone(),
            val: Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(current.clone()),
                right: Box::new(Expr::IntLit(1)),
            },
        });
        let loc = Some(self.lower.loc_at(self.module, line));
        self.out.extend([
            Stmt::VarDecl {
                var: input.clone(),
                ty: Some(source_ty),
                val: source,
            },
            Stmt::VarDecl {
                var: index.clone(),
                ty: None,
                val: Expr::IntLit(0),
            },
            Stmt::VarDecl {
                var: output.clone(),
                ty: Some(result.clone()),
                val: Expr::SeqLit(vec![]),
            },
            Stmt::While {
                cond: Expr::BinOp {
                    op: BinOp::Lt,
                    left: Box::new(current),
                    right: Box::new(Expr::Len(Box::new(sequence))),
                },
                invariants: vec![
                    format!("0 <= {index} <= |{input}|"),
                    format!("|{output}| == {index}"),
                ],
                invariant_locs: vec![loc.clone(), loc],
                decreases: vec![],
                decreases_locs: vec![],
                body,
            },
        ]);
        self.env
            .insert_method_var(output.clone(), output.clone(), result);
        self.env
            .sequences
            .insert(output.clone(), sequence_class::SequenceClass::List);
        Ok(Some(py::Expr::Name(py::ExprName {
            node_index: Default::default(),
            range,
            id: output.into(),
            ctx: py::ExprContext::Load,
        })))
    }
}
