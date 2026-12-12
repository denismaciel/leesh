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
        let product = clauses.len() == 2 && !join;
        if !(clauses.len() == 1 || product)
            || clauses
                .iter()
                .any(|c| c.is_async || !c.ifs.is_empty() || !matches!(c.target, py::Expr::Name(_)))
            || !self.named_method(element)?
        {
            return Ok(None);
        }
        let line = self
            .lower
            .loader
            .get(self.module)
            .line_index
            .line_of(range.start().to_usize());
        let mut local = self.env.clone();
        let mut loops = Vec::new();
        for clause in clauses {
            let py::Expr::Name(n) = &clause.target else {
                unreachable!()
            };
            if let py::Expr::Call(call) = element
                && matches!(call.func.as_ref(),py::Expr::Name(c) if c.id == n.id)
            {
                return Err(self.lower.err_node(
                    self.module,
                    element.range(),
                    "comprehension variable shadows the helper",
                ));
            }
            let (source, source_ty) =
                self.lower
                    .lower_iterable_expr(self.module, &clause.iter, &local, None)?;
            let (source, source_ty) = match source_ty {
                Type::Set(t) if product => (Expr::SetToSeq(Box::new(source)), Type::Seq(t)),
                ty => self
                    .lower
                    .coerce_tuple_to_seq_if_unifiable(source, ty, line)?,
            };
            let Type::Seq(inner) = &source_ty else {
                return Err(self.lower.err_node(
                    self.module,
                    clause.iter.range(),
                    "mapped method requires a sequence",
                ));
            };
            let offset = clause.target.range().start().to_usize();
            let item = format!("item'{offset}");
            local.insert(n.id.to_string(), item.clone(), (**inner).clone());
            loops.push((source, source_ty, item, offset));
        }
        let output = format!("mapped'{}", range.start().to_usize());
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
        steps.push(Stmt::Assign {
            var: output.clone(),
            val: Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(Expr::Var(output.clone())),
                right: Box::new(Expr::SeqLit(vec![value])),
            },
        });
        // Wrap inside out: the inner source is evaluated once per outer
        // element, including its traversal order choice for sets.
        for (source, source_ty, item, offset) in loops.into_iter().rev() {
            let input = format!("input'{offset}");
            let index = format!("index'{offset}");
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
                var: index.clone(),
                val: Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(current.clone()),
                    right: Box::new(Expr::IntLit(1)),
                },
            });
            let mut invariants = vec![format!("0 <= {index} <= |{input}|")];
            if !product {
                invariants.push(format!("|{output}| == {index}"));
            }
            steps = vec![
                Stmt::VarDecl {
                    var: input,
                    ty: Some(source_ty),
                    val: source,
                },
                Stmt::VarDecl {
                    var: index,
                    ty: None,
                    val: Expr::IntLit(0),
                },
                Stmt::While {
                    cond: Expr::BinOp {
                        op: BinOp::Lt,
                        left: Box::new(current),
                        right: Box::new(Expr::Len(Box::new(sequence))),
                    },
                    invariant_locs: vec![
                        Some(self.lower.loc_at(self.module, line));
                        invariants.len()
                    ],
                    invariants,
                    decreases: vec![],
                    decreases_locs: vec![],
                    body,
                },
            ];
        }
        self.out.push(Stmt::VarDecl {
            var: output.clone(),
            ty: Some(result.clone()),
            val: Expr::SeqLit(vec![]),
        });
        self.out.extend(steps);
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
