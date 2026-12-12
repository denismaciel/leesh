//! String bounds follow Python slicing except that an overlong start
//! rejects even the empty substring. Sequence equality needs a known domain.
use super::*;

fn scalar(lower: &Lowerer, ty: &Type) -> bool {
    match ty {
        Type::Int | Type::Str | Type::Bool => true,
        Type::Enum(name) => {
            let Some(meta) = lower.enum_meta.get(name) else {
                return false;
            };
            let Some(py::Stmt::ClassDef(class)) = lower
                .loader
                .modules
                .get(&meta.module)
                .and_then(|pm| pm.stmts.get(meta.class_stmt_idx))
            else {
                return false;
            };
            let mut seen = HashSet::new();
            lower.enums[lower.enum_indices[name]]
                .members
                .iter()
                .all(|(_, v)| seen.insert(v))
                && !class.body.iter().any(|stmt| {
                    matches!(stmt, py::Stmt::FunctionDef(f)
                    if matches!(f.name.as_str(), "__eq__" | "__new__"))
                })
        }
        Type::Option(inner) => scalar(lower, inner),
        _ => false,
    }
}

impl Lowerer {
    pub(super) fn search_call(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        receiver: (Expr, Type),
        method: &str,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        let invalid = || VerifyError::new(format!("line {line}: unsupported .{method} arguments"));
        let [needle, bounds @ ..] = call.arguments.args.as_ref() else {
            return Err(invalid());
        };
        if !call.arguments.keywords.is_empty() || bounds.len() > 2 {
            return Err(invalid());
        }
        let fixed = matches!(receiver.1, Type::Tuple(_));
        let (source, ty) = self.coerce_tuple_to_seq_if_unifiable(receiver.0, receiver.1, line)?;
        if let Type::Seq(inner) = &ty {
            // Iterable and Collection also lower to seq, but need not
            // implement either operation. Require an actual sequence.
            let py::Expr::Attribute(attr) = call.func.as_ref() else {
                return Err(invalid());
            };
            let literal = matches!(&source, Expr::Var(id) if !env.has_dafny_name(id)
                && self.constants.iter().any(|c| c.name == *id && matches!(c.value, Expr::SeqLit(_))));
            if (!fixed
                && !literal
                && self
                    .sequence_class(module, env, &attr.value, &source)
                    .is_none())
                || !scalar(self, inner)
                || !bounds.is_empty()
                || !matches!(method, "count" | "index")
            {
                return Err(invalid());
            }
            let (item, actual) = self.lower_expr(module, needle, env, Some(inner))?;
            let item = self.coerce_expr(item, &actual, inner, line)?;
            // Expose every case of a finite ranking table to the solver.
            // Each arm still has to prove membership, so a missing entry fails.
            if literal
                && method == "index"
                && let Type::Enum(name) = inner.as_ref()
            {
                let arms = self.enums[self.enum_indices[name]]
                    .members
                    .iter()
                    .map(|(member, _)| {
                        (
                            MatchPattern::Ctor(member.clone()),
                            Expr::Call {
                                callee: "Py'Index".into(),
                                args: vec![
                                    source.clone(),
                                    Expr::EnumLit {
                                        enum_name: name.clone(),
                                        member: member.clone(),
                                    },
                                ],
                            },
                        )
                    })
                    .collect();
                return Ok(Expr::Match {
                    scrutinee: Box::new(item),
                    arms,
                });
            }
            let callee = if method == "index" {
                "Py'Index"
            } else {
                "Py'Count"
            };
            return Ok(Expr::Call {
                callee: callee.into(),
                args: vec![source, item],
            });
        }
        if ty != Type::Str {
            return Err(invalid());
        }
        let (item, actual) = self.lower_expr(module, needle, env, Some(&Type::Str))?;
        if actual != Type::Str {
            return Err(invalid());
        }
        let var = self.fresh_local_name(env, "search'source");
        let text = Expr::Var(var.clone());
        let mut args = vec![text.clone(), item];
        for i in 0..2 {
            let value = match bounds.get(i) {
                None | Some(py::Expr::NoneLiteral(_)) => {
                    if i == 0 {
                        Expr::IntLit(0)
                    } else {
                        Expr::Len(Box::new(text.clone()))
                    }
                }
                Some(arg) => {
                    let (value, ty) = self.lower_expr(module, arg, env, Some(&Type::Int))?;
                    if ty != Type::Int {
                        return Err(invalid());
                    }
                    value
                }
            };
            args.push(value);
        }
        let callee = if method == "count" {
            "Py'StrCount"
        } else {
            args.push(Expr::BoolLit(matches!(method, "rfind" | "rindex")));
            "Py'Find"
        };
        let mut body = Expr::Call {
            callee: callee.into(),
            args,
        };
        if matches!(method, "index" | "rindex") {
            body = Expr::Call {
                callee: "Py'Found".into(),
                args: vec![body],
            };
        }
        Ok(Expr::Let {
            var,
            val: Box::new(source),
            body: Box::new(body),
        })
    }
}
