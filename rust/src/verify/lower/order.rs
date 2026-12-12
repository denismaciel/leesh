//! Map equality discards insertion order. Use a fresh method result per
//! traversal, never a deterministic function of the extensional map or set.
use super::*;

fn needed(p: &PreludeNeeds) -> bool {
    p.map_keys_seq || p.set_to_seq
}

fn contains_order(e: &Expr) -> bool {
    let mut p = PreludeNeeds::default();
    scan_expr_prelude(e, &mut p);
    needed(&p)
}

pub(super) fn lower(f: &mut FunctionDecl, root: bool) -> Result<(), VerifyError> {
    let mut needs = PreludeNeeds::default();
    scan_fn_prelude(f, &mut needs);
    if !needed(&needs) {
        return Ok(());
    }
    let mut lift = Orders::default();
    match f.body.take() {
        Some(FnBody::Expr(expr)) if root => {
            f.is_method = true;
            f.body = Some(FnBody::Stmts(lift.statements(vec![Stmt::Return(expr)])));
        }
        Some(FnBody::Stmts(stmts)) => {
            f.body = Some(FnBody::Stmts(lift.statements(stmts)));
        }
        other => f.body = other,
    }
    let mut remaining = PreludeNeeds::default();
    scan_fn_prelude(f, &mut remaining);
    if needed(&remaining) {
        return Err(VerifyError::new(format!(
            "cannot choose dictionary or set iteration order in this expression in {}",
            f.name
        )));
    }
    Ok(())
}

#[derive(Default)]
struct Orders(usize);

impl Orders {
    fn statements(&mut self, stmts: Vec<Stmt>) -> Vec<Stmt> {
        let mut out = Vec::new();
        for stmt in stmts {
            self.statement(stmt, &mut out);
        }
        out
    }

    fn statement(&mut self, mut stmt: Stmt, out: &mut Vec<Stmt>) {
        if let Stmt::Located(loc, inner) = stmt {
            let mut tmp = Vec::new();
            self.statement(*inner, &mut tmp);
            out.extend(
                tmp.into_iter()
                    .map(|s| Stmt::Located(loc.clone(), Box::new(s))),
            );
            return;
        }
        match &mut stmt {
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                self.value(cond, out);
                *then_body = self.statements(std::mem::take(then_body));
                *else_body = self.statements(std::mem::take(else_body));
            }
            Stmt::While { body, .. } => *body = self.statements(std::mem::take(body)),
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    *body = self.statements(std::mem::take(body));
                }
            }
            Stmt::Return(e) if contains_order(e) => {
                // Preserve branch guards and the scope of return-local bindings.
                match std::mem::replace(e, Expr::UnitLit) {
                    Expr::Let { var, val, body } => {
                        self.statement(
                            Stmt::VarDecl {
                                var,
                                ty: None,
                                val: *val,
                            },
                            out,
                        );
                        self.statement(Stmt::Return(*body), out);
                        return;
                    }
                    Expr::If {
                        cond,
                        then_br,
                        else_br,
                    } => {
                        self.statement(
                            Stmt::If {
                                cond: *cond,
                                then_body: vec![Stmt::Return(*then_br)],
                                else_body: vec![Stmt::Return(*else_br)],
                            },
                            out,
                        );
                        return;
                    }
                    mut other => {
                        self.value(&mut other, out);
                        *e = other;
                    }
                }
            }
            Stmt::VarDecl { val, .. }
            | Stmt::Assign { val, .. }
            | Stmt::TupleUnpackDecl { val, .. } => self.value(val, out),
            _ => {}
        }
        out.push(stmt);
    }

    fn value(&mut self, expr: &mut Expr, out: &mut Vec<Stmt>) {
        if !contains_order(expr) {
            return;
        }
        match expr {
            Expr::MapKeysSeq(_) | Expr::SetToSeq(_) => {
                let collection = match std::mem::replace(expr, Expr::UnitLit) {
                    Expr::MapKeysSeq(m) => Expr::MapKeys(m),
                    Expr::SetToSeq(s) => *s,
                    _ => unreachable!(),
                };
                self.0 += 1;
                let var = format!("order'{}", self.0);
                out.push(Stmt::MethodCallAssign {
                    var: var.clone(),
                    declare: true,
                    receiver: None,
                    callee: "Py'Order".into(),
                    args: vec![collection],
                });
                *expr = Expr::Var(var);
            }
            Expr::Let { val, .. } => self.value(val, out),
            Expr::Call { args, .. } | Expr::DataclassCtor { args, .. } => {
                for arg in args {
                    self.value(arg, out);
                }
            }
            Expr::JoinStr { xs, .. } => self.value(xs, out),
            Expr::Index { target, .. } => self.value(target, out),
            Expr::Some(v) | Expr::Len(v) | Expr::SeqToSet(v) | Expr::SeqReversed(v) => {
                self.value(v, out)
            }
            _ => {}
        }
    }
}
