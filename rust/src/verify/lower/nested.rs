//! Lift eager workspace helper calls into ordinary method assignments.
//! Keep Python's source order. Never cross a conditional, deferred expression,
//! or an operand whose own evaluation might fail.
use super::*;

struct Lift<'a> {
    lower: &'a mut Lowerer,
    module: &'a str,
    env: &'a mut LocalEnv,
    out: &'a mut Vec<Stmt>,
}

impl Lowerer {
    pub(super) fn lift_nested_calls(
        &mut self,
        module: &str,
        stmt: &py::Stmt,
        env: &mut LocalEnv,
        out: &mut Vec<Stmt>,
    ) -> Result<Option<py::Stmt>, VerifyError> {
        if !self.python_mode {
            return Ok(None);
        }
        let candidate = match stmt {
            py::Stmt::Return(s) => s.value.as_deref(),
            py::Stmt::Assign(s) => Some(s.value.as_ref()),
            py::Stmt::AnnAssign(s) => s.value.as_deref(),
            py::Stmt::Expr(s) => Some(s.value.as_ref()),
            py::Stmt::If(s) => Some(s.test.as_ref()),
            py::Stmt::Assert(s) => Some(s.test.as_ref()),
            _ => None,
        };
        // Most statements have no call. In particular do not clone an
        // entire nested if/else tree to inspect a simple name test.
        let Some(candidate) = candidate else {
            return Ok(None);
        };
        let range = candidate.range();
        let source = &self.loader.get(module).source;
        if source
            .get(range.start().to_usize()..range.end().to_usize())
            .is_some_and(|s| !s.contains('('))
        {
            return Ok(None);
        }
        let mut rewritten = stmt.clone();
        let (expr, lift_root) = match &mut rewritten {
            py::Stmt::Return(s) => (s.value.as_deref_mut(), false),
            py::Stmt::Assign(s) => (Some(s.value.as_mut()), false),
            py::Stmt::AnnAssign(s) => (s.value.as_deref_mut(), false),
            py::Stmt::Expr(s) => (Some(s.value.as_mut()), false),
            py::Stmt::If(s) => (Some(s.test.as_mut()), true),
            py::Stmt::Assert(s) => (Some(s.test.as_mut()), true),
            _ => unreachable!(),
        };
        let before = out.len();
        if let Some(expr) = expr {
            Lift {
                lower: self,
                module,
                env,
                out,
            }
            .visit(expr, lift_root)?;
        }
        Ok((out.len() != before).then_some(rewritten))
    }
}

impl Lift<'_> {
    /// True only when this operand has been completely evaluated, or is a
    /// simple read which can safely remain in the enclosing expression.
    fn visit(&mut self, expr: &mut py::Expr, lift_root: bool) -> Result<bool, VerifyError> {
        match expr {
            py::Expr::Name(n) => return Ok(self.env.vars.contains_key(n.id.as_str())),
            py::Expr::BooleanLiteral(_)
            | py::Expr::NoneLiteral(_)
            | py::Expr::NumberLiteral(_)
            | py::Expr::StringLiteral(_) => return Ok(true),
            py::Expr::Attribute(a) => {
                self.visit(&mut a.value, true)?;
                // A direct field read is total on a concrete value. Methods,
                // properties and optional receivers still stop traversal.
                if let py::Expr::Name(n) = a.value.as_ref()
                    && let Some((_, Type::Dataclass(class))) = self.env.vars.get(n.id.as_str())
                    && let Some(meta) = self.lower.dataclass_meta.get(class)
                    && !meta.methods.contains_key(a.attr.as_str())
                    && meta
                        .fields
                        .iter()
                        .any(|field| field.py_name == a.attr.as_str())
                {
                    return Ok(true);
                }
            }
            py::Expr::FString(s) => {
                let before = self.out.len();
                let plain = self.visit_fstring(s)?;
                if !plain && self.out.len() != before {
                    return Err(self.lower.err_node(
                        self.module,
                        s.range(),
                        "nested interpolation requires plain string results",
                    ));
                }
                return Ok(plain);
            }
            // Only the first iterator runs when the comprehension is built.
            py::Expr::Generator(g) => {
                self.visit(&mut g.generators[0].iter, true)?;
            }
            py::Expr::ListComp(g) => {
                self.visit(&mut g.generators[0].iter, true)?;
            }
            py::Expr::SetComp(g) => {
                self.visit(&mut g.generators[0].iter, true)?;
            }
            py::Expr::DictComp(g) => {
                self.visit(&mut g.generators[0].iter, true)?;
            }
            py::Expr::UnaryOp(u) => {
                self.visit(&mut u.operand, true)?;
            }
            py::Expr::If(i) => {
                self.visit(&mut i.test, true)?;
            }
            py::Expr::BoolOp(b) => {
                self.visit(&mut b.values[0], true)?;
            }
            py::Expr::Compare(c) => {
                if self.visit(&mut c.operands[0], true)? {
                    self.visit(&mut c.operands[1], true)?;
                }
            }
            py::Expr::BinOp(b) => {
                if self.visit(&mut b.left, true)? {
                    self.visit(&mut b.right, true)?;
                }
            }
            py::Expr::Subscript(s) => {
                if self.visit(&mut s.value, true)? {
                    self.visit(&mut s.slice, true)?;
                }
            }
            py::Expr::Tuple(t) => self.sequence(&mut t.elts)?,
            py::Expr::List(l) => self.sequence(&mut l.elts)?,
            py::Expr::Call(call) => {
                let named = match call.func.as_mut() {
                    py::Expr::Name(n) => Some(n.id.to_string()),
                    py::Expr::Attribute(a) => {
                        // Only a known local list's built-in mutator can be
                        // looked up before later arguments without a guard.
                        self.visit(&mut a.value, true)?;
                        if !matches!(a.attr.as_str(), "extend" | "append")
                            || !matches!(a.value.as_ref(), py::Expr::Name(n) if matches!(self.env.vars.get(n.id.as_str()), Some((_,Type::Seq(_)))))
                        {
                            return Ok(false);
                        }
                        None
                    }
                    _ => return Ok(false),
                };
                for arg in call
                    .arguments
                    .args
                    .iter_mut()
                    .chain(call.arguments.keywords.iter_mut().map(|kw| &mut kw.value))
                {
                    if !self.visit(arg, true)? {
                        break;
                    }
                }
                let Some(name) = named.filter(|_| lift_root) else {
                    return Ok(false);
                };
                if self.env.vars.contains_key(&name) || self.env.local_fns.contains_key(&name) {
                    return Ok(false);
                }
                let range = expr.range();
                let pm = self.lower.loader.get(self.module);
                let line = pm.line_index.line_of(range.start().to_usize());
                let Some((receiver, callee, args, ty)) =
                    self.lower
                        .try_lower_direct_method_call(self.module, expr, self.env, line)?
                else {
                    return Ok(false);
                };
                self.lower.loader.get(self.module).require_unique(&name)?;
                if matches!(ty, Type::Result(..) | Type::Unit) {
                    return Err(self.lower.err_node(
                        self.module,
                        range,
                        "nested helper must return a value without raising",
                    ));
                }
                // Apostrophes are valid in Dafny identifiers but impossible
                // in Python source, including names bound later in this block.
                let var = self
                    .lower
                    .fresh_local_name(self.env, &format!("nested'{}", range.start().to_usize()));
                self.env.insert_method_var(var.clone(), var.clone(), ty);
                self.out.push(Stmt::Located(
                    self.lower.loc_at(self.module, line),
                    Box::new(Stmt::MethodCallAssign {
                        var: var.clone(),
                        declare: true,
                        receiver: receiver.map(Box::new),
                        callee,
                        args,
                    }),
                ));
                *expr = py::Expr::Name(py::ExprName {
                    node_index: Default::default(),
                    range,
                    id: var.into(),
                    ctx: py::ExprContext::Load,
                });
                return Ok(true);
            }
            _ => {}
        }
        Ok(false)
    }

    // Formatting an unadorned string is an identity operation. Do not
    // move later calls before other formatting operations.
    fn visit_fstring(&mut self, s: &mut py::ExprFString) -> Result<bool, VerifyError> {
        for part in &mut s.value {
            let py::FStringPartMut::FString(f) = part else {
                continue;
            };
            for elem in &mut f.elements {
                let py::InterpolatedStringElement::Interpolation(i) = elem else {
                    continue;
                };
                if i.format_spec.is_some()
                    || i.debug_text.is_some()
                    || i.conversion != py::ConversionFlag::None
                    || !self.visit(&mut i.expression, true)?
                {
                    return Ok(false);
                }
                let Some(name) = i.expression.as_name_expr() else {
                    return Ok(false);
                };
                if !matches!(self.env.vars.get(name.id.as_str()), Some((_, Type::Str))) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn sequence(&mut self, values: &mut [py::Expr]) -> Result<(), VerifyError> {
        for value in values {
            if !self.visit(value, true)? {
                break;
            }
        }
        Ok(())
    }
}
