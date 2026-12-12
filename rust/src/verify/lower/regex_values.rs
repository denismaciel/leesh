//! Bound match objects stay opaque. Python observes only supported projections,
//! never the structural equality of the internal Dafny record.
use super::*;

impl Lowerer {
    pub(in super::super) fn regex_matches(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        iter: bool,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let pm = self.loader.get(module);
        let names: &[&str] = if iter {
            &["finditer"]
        } else {
            &["match", "search", "fullmatch"]
        };
        for &name in names {
            let line = pm.line_index.line_of(call.range().start().to_usize());
            let bad = || {
                VerifyError::new(format!(
                    "line {line}: unsupported re.{name} pattern, flags or arguments"
                ))
            };
            let ((source, flags), args) = if imported(pm, &call.func, env, name)? {
                let [pattern, subject, flags @ ..] = call.arguments.args.as_ref() else {
                    return Err(bad());
                };
                let flags = match flags {
                    [] => Flags::default(),
                    [f] => Flags::parse(pm, f, env)?,
                    _ => return Err(bad()),
                };
                (
                    (literal(pattern).ok_or_else(bad)?, flags),
                    std::slice::from_ref(subject),
                )
            } else if let py::Expr::Attribute(a) = call.func.as_ref()
                && a.attr.as_str() == name
                && let Some(pattern) = compiled(pm, &a.value, env)?
            {
                (pattern, call.arguments.args.as_ref())
            } else {
                continue;
            };
            if !call.arguments.keywords.is_empty() || !(1..=3).contains(&args.len()) {
                return Err(bad());
            }
            let (program, count, consumes) = sequence::program(source, flags).ok_or_else(bad)?;
            if iter && !consumes {
                return Err(bad());
            }
            let (text, ty) = self.lower_expr(module, &args[0], env, None)?;
            if ty != Type::Str {
                return Err(bad());
            }
            let mut bounds = [Expr::IntLit(0), Expr::NoneLit];
            for (i, arg) in args[1..].iter().enumerate() {
                let (expr, ty) = self.lower_expr(module, arg, env, None)?;
                if ty != Type::Int {
                    return Err(bad());
                }
                bounds[i] = if i == 0 {
                    expr
                } else {
                    Expr::Some(Box::new(expr))
                };
            }
            let mut arguments = vec![program, text, Expr::IntLit(count)];
            let hit = Box::new(Type::Opaque("Py'ReHit".into()));
            let (callee, ty) = if iter {
                ("Py'ReIter", Type::Seq(hit))
            } else {
                arguments.push(Expr::BoolLit(name == "fullmatch"));
                arguments.push(Expr::BoolLit(name == "search"));
                ("Py'ReLookup", Type::Option(hit))
            };
            arguments.extend(bounds);
            return Ok(Some((
                Expr::Call {
                    callee: callee.into(),
                    args: arguments,
                },
                ty,
            )));
        }
        Ok(None)
    }

    pub(in super::super) fn regex_hit(ty: &Type, value: &Expr) -> Option<Expr> {
        match ty {
            Type::Opaque(name) if name == "Py'ReHit" => Some(value.clone()),
            Type::Option(inner) if matches!(inner.as_ref(), Type::Opaque(name) if name == "Py'ReHit") => {
                Some(Expr::OptionValue(Box::new(value.clone())))
            }
            _ => None,
        }
    }

    pub(super) fn regex_projection(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let py::Expr::Attribute(attr) = call.func.as_ref() else {
            return Ok(None);
        };
        let method = attr.attr.as_str();
        if !matches!(method, "group" | "start" | "end") {
            return Ok(None);
        }
        let local = |expr: &py::Expr| {
            let name = expr.as_name_expr()?;
            env.vars.get(name.id.as_str()).map(|(_, ty)| ty)
        };
        let is_hit = |ty: &Type| matches!(ty, Type::Opaque(name) if name == "Py'ReHit");
        let (receiver, ty) = match attr.value.as_ref() {
            py::Expr::Name(_)
                if local(&attr.value)
                    .is_some_and(|ty| is_hit(ty) || matches!(ty, Type::Option(t) if is_hit(t))) =>
            {
                self.lower_expr(module, &attr.value, env, None)?
            }
            py::Expr::Subscript(sub) if matches!(local(&sub.value), Some(Type::Seq(t)) if is_hit(t)) => {
                self.lower_expr(module, &attr.value, env, None)?
            }
            py::Expr::Call(inner) => {
                let Some(value) = self.regex_matches(module, inner, env, false)? else {
                    return Ok(None);
                };
                value
            }
            _ => return Ok(None),
        };
        // The Option projection creates a Dafny obligation for a missing match.
        let Some(hit) = Self::regex_hit(&ty, &receiver) else {
            return Ok(None);
        };
        let bad = || VerifyError::new("unsupported match projection");
        if !call.arguments.keywords.is_empty() {
            return Err(bad());
        }
        if method == "group" {
            let index = match call.arguments.args.as_ref() {
                [] => Expr::IntLit(0),
                [arg] => {
                    let (expr, ty) = self.lower_expr(module, arg, env, None)?;
                    if ty != Type::Int {
                        return Err(bad());
                    }
                    expr
                }
                _ => return Err(bad()),
            };
            return Ok(Some((
                Expr::Call {
                    callee: "Py'ReGroup".into(),
                    args: vec![hit, index],
                },
                Type::Str,
            )));
        }
        if !call.arguments.args.is_empty() {
            return Err(bad());
        }
        Ok(Some((
            Expr::FieldAccess {
                target: Box::new(hit),
                field: if method == "start" { "lo" } else { "hi" }.into(),
            },
            Type::Int,
        )))
    }
}
