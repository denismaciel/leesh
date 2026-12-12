//! Lift eager workspace helper calls into ordinary method assignments.
//! Keep Python's source order. Never cross a conditional, deferred expression,
//! or an operand whose own evaluation might fail.
use super::*;

mod mapped;

struct Lift<'a> {
    lower: &'a mut Lowerer,
    module: &'a str,
    env: &'a mut LocalEnv,
    out: &'a mut Vec<Stmt>,
    eager: bool,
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
                eager: true,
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
                if g.generators.len() == 1
                    && let Some(value) = self.mapped(&g.generators, &mut g.elt, g.range, false)?
                {
                    *expr = value;
                    return Ok(true);
                }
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
                if self.named_method(&i.body)? || self.named_method(&i.orelse)? {
                    *expr = self.choice(i)?;
                    return Ok(true);
                }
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
                // Only a literal default can be left in place when lifting
                // the eager traversal. Other defaults can fail before iteration.
                if let py::Expr::Name(n) = call.func.as_ref()
                    && matches!(n.id.as_str(), "min" | "max")
                    && let [py::Expr::Generator(g)] = call.arguments.args.as_mut_slice()
                    && g.generators.len() == 2
                    && (call.arguments.keywords.is_empty()
                        || matches!(call.arguments.keywords.as_slice(), [kw]
                            if kw.arg.as_deref() == Some("default")
                            && matches!(kw.value, py::Expr::NumberLiteral(_) | py::Expr::NoneLiteral(_))))
                    && self.named_method(&g.elt)?
                {
                    self.lower.check_builtin(
                        self.module,
                        n.id.as_str(),
                        self.env,
                        self.lower
                            .loader
                            .get(self.module)
                            .line_index
                            .line_of(n.range().start().to_usize()),
                    )?;
                    if let Some(value) = self.mapped(&g.generators, &mut g.elt, g.range, false)? {
                        call.arguments.args[0] = value;
                    }
                    return Ok(false);
                }
                // A literal separator has no evaluation obligations. The
                // builtin join consumes every string from its generator.
                if let py::Expr::Attribute(a) = call.func.as_ref()
                    && a.attr.as_str() == "join"
                    && matches!(a.value.as_ref(), py::Expr::StringLiteral(_))
                    && call.arguments.keywords.is_empty()
                    && let [arg] = call.arguments.args.as_mut_slice()
                    && let py::Expr::Generator(g) = arg
                {
                    self.visit(&mut g.generators[0].iter, true)?;
                    if let Some(value) = self.mapped(&g.generators, &mut g.elt, g.range, true)? {
                        *arg = value;
                    }
                    return Ok(false);
                }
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
                if ty == Type::Unit
                    || matches!(&ty, Type::Result(ok, _) if !self.eager || matches!(**ok, Type::Unit | Type::NoneOnly | Type::Result(..)))
                {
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
                let result = if matches!(ty, Type::Result(..)) {
                    format!("result'{var}")
                } else {
                    var.clone()
                };
                self.out.push(Stmt::Located(
                    self.lower.loc_at(self.module, line),
                    Box::new(Stmt::MethodCallAssign {
                        var: result.clone(),
                        declare: true,
                        receiver: receiver.map(Box::new),
                        callee,
                        args,
                    }),
                ));
                // Keep success as a separate proof obligation, even when
                // the enclosing expression discards or folds away the value.
                let ty = if let Type::Result(ok, _) = ty {
                    self.out.push(Stmt::Located(
                        self.lower.loc_at(self.module, line),
                        Box::new(Stmt::Assert(format!("{result}.Ok?"))),
                    ));
                    self.out.push(Stmt::Located(
                        self.lower.loc_at(self.module, line),
                        Box::new(Stmt::VarDecl {
                            var: var.clone(),
                            ty: Some((*ok).clone()),
                            val: Expr::FieldAccess {
                                target: Box::new(Expr::Var(result)),
                                field: "value".into(),
                            },
                        }),
                    ));
                    *ok
                } else {
                    ty
                };
                self.env.insert_method_var(var.clone(), var.clone(), ty);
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

    // Only switch to statement lowering when a branch itself is an
    // imperative helper. Pure expressions keep their ordinary type context.
    fn named_method(&mut self, expr: &py::Expr) -> Result<bool, VerifyError> {
        let py::Expr::Call(call) = expr else {
            return Ok(false);
        };
        let py::Expr::Name(n) = call.func.as_ref() else {
            return Ok(false);
        };
        let name = n.id.as_str();
        if self.env.vars.contains_key(name) || self.env.local_fns.contains_key(name) {
            return Ok(false);
        }
        let Some(ResolvedSymbol::Function { module, stmt_idx }) =
            self.lower.loader.resolve_symbol(self.module, name)?
        else {
            return Ok(false);
        };
        self.lower
            .compute_is_method(&module, name, stmt_idx, &mut HashSet::new())
    }

    fn arm(
        &mut self,
        expr: &mut py::Expr,
        mut env: LocalEnv,
    ) -> Result<(Vec<Stmt>, Expr, Type), VerifyError> {
        let mut body = Vec::new();
        Lift {
            lower: self.lower,
            module: self.module,
            env: &mut env,
            out: &mut body,
            eager: false,
        }
        .visit(expr, true)?;
        let (value, ty) = self.lower.lower_expr(self.module, expr, &env, None)?;
        if matches!(ty, Type::Result(..) | Type::Unit)
            || (ty == Type::NoneOnly && !matches!(value, Expr::NoneLit))
        {
            return Err(self.lower.err_node(
                self.module,
                expr.range(),
                "conditional helper must return a value without raising",
            ));
        }
        Ok((body, value, ty))
    }

    // Keep each arm's calls, argument checks and narrowing inside that arm.
    // The test executes once and the result is definitely assigned on both paths.
    fn choice(&mut self, expr: &mut py::ExprIf) -> Result<py::Expr, VerifyError> {
        let range = expr.range();
        let line = self
            .lower
            .loader
            .get(self.module)
            .line_index
            .line_of(range.start().to_usize());
        let cond = self
            .lower
            .lower_as_bool(self.module, &expr.test, self.env)?;
        let mut yes = self.env.with_narrowed(&extract_positive_some(&expr.test));
        let mut no = self.env.with_narrowed(&extract_negative_some(&expr.test));
        self.lower
            .apply_isinstance_narrowing(self.module, &expr.test, self.env, &mut yes)?;
        self.lower.apply_negative_isinstance_narrowing(
            self.module,
            &expr.test,
            self.env,
            &mut no,
        )?;
        let (mut then_body, left, a) = self.arm(&mut expr.body, yes)?;
        let (mut else_body, right, b) = self.arm(&mut expr.orelse, no)?;
        // Sequences need container-class provenance across the join.
        if matches!(a, Type::Seq(_)) || matches!(b, Type::Seq(_)) {
            return Err(self.lower.err_node(
                self.module,
                range,
                "conditional method cannot merge sequence classes",
            ));
        }
        let ty = unify_optional_types(&a, &b).ok_or_else(|| {
            self.lower.err_node(
                self.module,
                range,
                "incompatible conditional method result types",
            )
        })?;
        let var = self
            .lower
            .fresh_local_name(self.env, &format!("choice'{}", range.start().to_usize()));
        then_body.push(Stmt::Assign {
            var: var.clone(),
            val: self.lower.coerce_expr(left, &a, &ty, line)?,
        });
        else_body.push(Stmt::Assign {
            var: var.clone(),
            val: self.lower.coerce_expr(right, &b, &ty, line)?,
        });
        self.out.push(Stmt::VarDeclUninit {
            var: var.clone(),
            ty: ty.clone(),
        });
        self.out.push(Stmt::If {
            cond,
            then_body,
            else_body,
        });
        self.env.insert_method_var(var.clone(), var.clone(), ty);
        Ok(py::Expr::Name(py::ExprName {
            node_index: Default::default(),
            range,
            id: var.into(),
            ctx: py::ExprContext::Load,
        }))
    }

    // Formatting an unadorned string is an identity operation. Do not
    // move later calls before other formatting operations.
    fn visit_fstring(&mut self, s: &mut py::ExprFString) -> Result<bool, VerifyError> {
        let mut ordered = false;
        for part in &mut s.value {
            if let py::FStringPartMut::FString(f) = part {
                for i in f.elements.interpolations() {
                    ordered |= self.named_method(&i.expression)?;
                }
            }
        }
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
                {
                    return Ok(false);
                }
                self.visit(&mut i.expression, true)?;
                if let Some(name) = i.expression.as_name_expr()
                    && matches!(self.env.vars.get(name.id.as_str()), Some((_, Type::Str)))
                {
                    continue;
                }
                if !ordered {
                    return Ok(false);
                }
                // Evaluate even pure calls before a later method. In particular,
                // all argument bounds and preconditions stay in source order.
                let (val, ty) =
                    self.lower
                        .lower_expr(self.module, &i.expression, self.env, None)?;
                if ty != Type::Str {
                    return Ok(false);
                }
                let range = i.expression.range();
                let var = format!("interpolation'{}", range.start().to_usize());
                self.out.push(Stmt::VarDecl {
                    var: var.clone(),
                    ty: Some(Type::Str),
                    val,
                });
                self.env
                    .insert_method_var(var.clone(), var.clone(), Type::Str);
                *i.expression = py::Expr::Name(py::ExprName {
                    node_index: Default::default(),
                    range,
                    id: var.into(),
                    ctx: py::ExprContext::Load,
                });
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
