//! Python expression lowering (truthiness, boolean ops, comparisons, binary ops, ternary).

use super::*;

impl Lowerer {
    // -------------------------------------------------------------------------
    // Expression lowering
    // -------------------------------------------------------------------------

    pub(super) fn lower_as_bool(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
    ) -> Result<Expr, VerifyError> {
        if let Some(test) = self.regex_test(module, expr, env)? {
            return Ok(test);
        }
        let (e, ty) = self.lower_expr(module, expr, env, Some(&Type::Bool))?;
        if self.python_mode && matches!(ty, Type::Result(..)) {
            return Err(self.err_node(
                module,
                expr.range(),
                "bind a raising call before testing its truth value",
            ));
        }
        Ok(self.truthy_to_bool(e, &ty))
    }

    pub(super) fn enum_kind(&self, enum_name: &str) -> EnumKind {
        self.enum_indices
            .get(enum_name)
            .map(|&idx| self.enums[idx].kind)
            .unwrap_or(EnumKind::Plain)
    }

    pub(super) fn is_str_enum(&self, enum_name: &str) -> bool {
        self.enum_kind(enum_name) == EnumKind::Str
    }

    pub(super) fn is_int_enum(&self, enum_name: &str) -> bool {
        self.enum_kind(enum_name) == EnumKind::Int
    }

    pub(super) fn enum_may_be_falsy(&self, enum_name: &str) -> bool {
        let Some(&eidx) = self.enum_indices.get(enum_name) else {
            return false;
        };
        let decl = &self.enums[eidx];
        match decl.kind {
            EnumKind::Plain => false,
            EnumKind::Str => decl.members.iter().any(|(_, v)| v.is_empty()),
            EnumKind::Int => decl
                .members
                .iter()
                .any(|(_, v)| v.parse::<i64>().is_ok_and(|n| n == 0)),
        }
    }

    /// Whether a non-`None` value of type `ty` can be falsy in Python (e.g. `""`, `0`,
    /// `0.0`, `False`, `[]`, `{}`, `b""`, `StrEnum("")`, `IntEnum(0)`, opaque
    /// `PyObject`/`JsonValue`, or a union containing any such variant). Soundness rule:
    /// NEVER lower `bool(Option<T>)` to `.Some?` if `T` can hold a falsy value!
    pub(super) fn type_may_be_falsy(&self, ty: &Type, visiting: &mut HashSet<String>) -> bool {
        match ty {
            Type::Opaque(name) if name == "Py'ReHit" => false,
            Type::Bool
            | Type::Str
            | Type::Int
            | Type::Real
            | Type::TimeDelta
            | Type::Seq(_)
            | Type::Set(_)
            | Type::Map(_, _)
            | Type::Bytes
            | Type::Opaque(_)
            | Type::Callable { .. }
            | Type::Option(_)
            | Type::NoneOnly => true,
            Type::Enum(name) => self.enum_may_be_falsy(name),
            Type::Tuple(elts) => elts.is_empty(),
            Type::Union(u_name) => {
                if !visiting.insert(u_name.clone()) {
                    return false;
                }
                if let Some(&uidx) = self.union_indices.get(u_name) {
                    self.unions[uidx]
                        .member_types
                        .iter()
                        .any(|m| self.type_may_be_falsy(m, visiting))
                } else {
                    true
                }
            }
            Type::Dataclass(_)
            | Type::Uuid
            | Type::Date
            | Type::DateTime
            | Type::Time
            | Type::Unit
            | Type::Result(_, _) => false,
        }
    }

    /// Dispatch on the runtime tag without re-evaluating the subject. For
    /// len(), require proof that the non-sized branches are unreachable.
    pub(super) fn container_union_cases(
        &self,
        expr: &Expr,
        ty: &Type,
        length_at: Option<SourceLoc>,
    ) -> Option<Expr> {
        let inner = match ty {
            Type::Option(inner) => inner.as_ref(),
            other => other,
        };
        let Type::Union(name) = inner else {
            return None;
        };
        let spec = &self.unions[*self.union_indices.get(name)?];
        if !spec.concrete_containers {
            return None;
        }
        let var = "tagged_input".to_owned();
        let value = Expr::Var(var.clone());
        let target = if ty != inner {
            Expr::OptionValue(Box::new(value.clone()))
        } else {
            value.clone()
        };
        let fallback = if let Some(loc) = length_at.as_ref() {
            Expr::Assert {
                expr: "false".into(),
                loc: Some(loc.clone()),
                body: Box::new(Expr::IntLit(0)),
            }
        } else {
            Expr::BoolLit(false)
        };
        let mut result = fallback.clone();
        for member in spec.member_types.iter().rev() {
            if length_at.is_some()
                && !matches!(
                    member,
                    Type::Seq(_) | Type::Map(_, _) | Type::Str | Type::Bytes
                )
            {
                continue;
            }
            let ctor = member.union_member_name();
            let payload = Expr::UnionUnwrap {
                target: Box::new(target.clone()),
                union_name: name.clone(),
                ctor_name: ctor.clone(),
                field_name: String::new(),
                is_merged: false,
            };
            let branch = if length_at.is_some() {
                Expr::Len(Box::new(payload))
            } else {
                self.truthy_to_bool(payload, member)
            };
            result = Expr::If {
                cond: Box::new(Expr::UnionVariantTest {
                    target: Box::new(target.clone()),
                    union_name: name.clone(),
                    ctor_name: ctor,
                }),
                then_br: Box::new(branch),
                else_br: Box::new(result),
            };
        }
        if ty != inner {
            result = Expr::If {
                cond: Box::new(Expr::OptionIsSome(Box::new(value))),
                then_br: Box::new(result),
                else_br: Box::new(fallback),
            };
        }
        Some(Expr::Let {
            var,
            val: Box::new(expr.clone()),
            body: Box::new(result),
        })
    }

    pub(super) fn truthy_to_bool(&self, expr: Expr, ty: &Type) -> Expr {
        if let Some(check) = self.container_union_cases(&expr, ty, None) {
            return check;
        }
        match ty {
            // Match objects are always truthy. Keep a checked projection
            // (e.g. hits[0]) even when its boolean result is constant.
            Type::Opaque(name) if name == "Py'ReHit" => Expr::Let {
                var: "match'value".into(),
                val: Box::new(expr),
                body: Box::new(Expr::BoolLit(true)),
            },
            Type::Bool => expr,
            Type::NoneOnly => Expr::BoolLit(false),
            Type::Option(inner) => match inner.as_ref() {
                Type::Str => Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(Expr::OptionIsSome(Box::new(expr.clone()))),
                    right: Box::new(Expr::BinOp {
                        op: BinOp::Gt,
                        left: Box::new(Expr::Len(Box::new(Expr::OptionValue(Box::new(expr))))),
                        right: Box::new(Expr::IntLit(0)),
                    }),
                },
                Type::Bool => Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(Expr::OptionIsSome(Box::new(expr.clone()))),
                    right: Box::new(Expr::OptionValue(Box::new(expr))),
                },
                Type::Int | Type::TimeDelta => Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(Expr::OptionIsSome(Box::new(expr.clone()))),
                    right: Box::new(Expr::BinOp {
                        op: BinOp::Ne,
                        left: Box::new(Expr::OptionValue(Box::new(expr))),
                        right: Box::new(Expr::IntLit(0)),
                    }),
                },
                Type::Real => Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(Expr::OptionIsSome(Box::new(expr.clone()))),
                    right: Box::new(Expr::BinOp {
                        op: BinOp::Ne,
                        left: Box::new(Expr::OptionValue(Box::new(expr))),
                        right: Box::new(Expr::RealLit("0.0".into())),
                    }),
                },
                Type::Seq(_) | Type::Set(_) | Type::Map(_, _) => Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(Expr::OptionIsSome(Box::new(expr.clone()))),
                    right: Box::new(Expr::BinOp {
                        op: BinOp::Gt,
                        left: Box::new(Expr::Len(Box::new(Expr::OptionValue(Box::new(expr))))),
                        right: Box::new(Expr::IntLit(0)),
                    }),
                },
                Type::Enum(enum_name) if self.enum_may_be_falsy(enum_name) => {
                    let inner_check = self
                        .truthy_to_bool(Expr::OptionValue(Box::new(expr.clone())), inner.as_ref());
                    Expr::BinOp {
                        op: BinOp::And,
                        left: Box::new(Expr::OptionIsSome(Box::new(expr))),
                        right: Box::new(inner_check),
                    }
                }
                Type::Tuple(elts) if elts.is_empty() => Expr::BoolLit(false),
                other if self.type_may_be_falsy(other, &mut HashSet::new()) => Expr::If {
                    cond: Box::new(Expr::OptionIsNone(Box::new(expr.clone()))),
                    then_br: Box::new(Expr::BoolLit(false)),
                    else_br: Box::new(Expr::PyTruthy(Box::new(Expr::OptionValue(Box::new(expr))))),
                },
                _ => Expr::OptionIsSome(Box::new(expr)),
            },
            Type::Str => Expr::BinOp {
                op: BinOp::Ne,
                left: Box::new(expr),
                right: Box::new(Expr::StrLit(String::new())),
            },
            Type::Seq(_) | Type::Set(_) | Type::Map(_, _) => Expr::BinOp {
                op: BinOp::Gt,
                left: Box::new(Expr::Len(Box::new(expr))),
                right: Box::new(Expr::IntLit(0)),
            },
            Type::Int | Type::TimeDelta => Expr::BinOp {
                op: BinOp::Ne,
                left: Box::new(expr),
                right: Box::new(Expr::IntLit(0)),
            },
            Type::Real => Expr::BinOp {
                op: BinOp::Ne,
                left: Box::new(expr),
                right: Box::new(Expr::RealLit("0.0".into())),
            },
            Type::Enum(enum_name) => {
                if self.enum_may_be_falsy(enum_name) {
                    match self.enum_kind(enum_name) {
                        EnumKind::Str => Expr::BinOp {
                            op: BinOp::Gt,
                            left: Box::new(Expr::Len(Box::new(Expr::EnumValue {
                                enum_name: enum_name.clone(),
                                expr: Box::new(expr),
                            }))),
                            right: Box::new(Expr::IntLit(0)),
                        },
                        EnumKind::Int => Expr::BinOp {
                            op: BinOp::Ne,
                            left: Box::new(Expr::EnumValue {
                                enum_name: enum_name.clone(),
                                expr: Box::new(expr),
                            }),
                            right: Box::new(Expr::IntLit(0)),
                        },
                        EnumKind::Plain => Expr::BoolLit(true),
                    }
                } else {
                    Expr::BoolLit(true)
                }
            }
            Type::Tuple(elts) => Expr::BoolLit(!elts.is_empty()),
            other if self.type_may_be_falsy(other, &mut HashSet::new()) => {
                Expr::PyTruthy(Box::new(expr))
            }
            _ => Expr::BoolLit(true),
        }
    }

    pub(super) fn lower_expr(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
        expected_ty: Option<&Type>,
    ) -> Result<(Expr, Type), VerifyError> {
        let (value, ty) = self
            .lower_expr_inner(module, expr, env, expected_ty)
            .map_err(|e| self.enrich_err(module, e))?;
        if self.python_mode {
            let hash_key = match &ty {
                // Reading an incoming mapping does not hash its keys. Its
                // lookup operations separately require a known string key.
                Type::Map(..)
                    if matches!(&value,Expr::UnionUnwrap{union_name,ctor_name,..}
                    if union_name=="PyObject" && ctor_name=="PyMapping") =>
                {
                    None
                }
                Type::Map(key, _) | Type::Set(key) => Some(key.as_ref()),
                Type::Seq(key) if matches!(value, Expr::DedupeSeq(_)) => Some(key.as_ref()),
                _ => None,
            };
            if self.datetime_operation.is_none()
                && (hash_key.is_some_and(|key| self.contains_type(key, |t| *t == Type::DateTime))
                    || matches!(
                        &value,
                        Expr::DateTimeCombine { .. } | Expr::DateTimeTimestamp(_)
                    )
                    || matches!(expr, py::Expr::Call(c) if ty == Type::DateTime
                        && matches!(c.func.as_ref(), py::Expr::Attribute(a)
                            if matches!(a.attr.as_str(), "replace" | "astimezone"))))
            {
                self.datetime_operation = Some(
                    self.loc_at(
                        module,
                        self.loader
                            .get(module)
                            .line_index
                            .line_of(expr.range().start().to_usize()),
                    ),
                );
            }
            if hash_key.is_some_and(|key| self.contains_dynamic_object(key)) {
                return Err(self.err_node(module, expr.range(), "cannot hash an opaque value"));
            }
        }
        Ok((value, ty))
    }

    pub(super) fn lower_expr_inner(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
        expected_ty: Option<&Type>,
    ) -> Result<(Expr, Type), VerifyError> {
        let line = self
            .loader
            .get(module)
            .line_index
            .line_of(expr.range().start().to_usize());

        if !env.narrowed_groups.is_empty()
            && let Some(path) = expr_path(expr)
            && !env.narrowed_variant.contains_key(&path)
            && let Some(narrowed) = env.narrowed_groups.get(&path)
        {
            return Ok(narrowed.clone());
        }
        match expr {
            py::Expr::BooleanLiteral(b) => Ok((Expr::BoolLit(b.value), Type::Bool)),
            py::Expr::StringLiteral(s) => {
                Ok((Expr::StrLit(s.value.to_str().to_string()), Type::Str))
            }
            py::Expr::FString(fs) => self.lower_fstring(module, fs, env, line),
            py::Expr::Dict(d) => {
                let eff_expected = match expected_ty {
                    Some(Type::Option(inner)) => Some(inner.as_ref()),
                    other => other,
                };
                let (k_exp, v_exp) = match eff_expected {
                    Some(Type::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let has_unpack = d.items.iter().any(|it| it.key.is_none());
                if !has_unpack {
                    let mut pairs = Vec::with_capacity(d.items.len());
                    let mut k_ty: Option<Type> = k_exp.cloned();
                    let mut v_ty: Option<Type> = v_exp.cloned();
                    for item in &d.items {
                        let key_ast = item.key.as_ref().unwrap();
                        let (ke, kt) = self.lower_expr(module, key_ast, env, k_ty.as_ref())?;
                        if k_ty.is_none() {
                            k_ty = Some(kt.clone());
                        }
                        let ke = if let Some(ref ek) = k_ty {
                            self.coerce_expr(ke, &kt, ek, line)?
                        } else {
                            ke
                        };
                        let (ve, vt) = self.lower_expr(module, &item.value, env, v_ty.as_ref())?;
                        if v_ty.is_none() {
                            v_ty = Some(vt.clone());
                        }
                        let ve = if let Some(ref ev) = v_ty {
                            self.coerce_expr(ve, &vt, ev, line)?
                        } else {
                            ve
                        };
                        pairs.push((ke, ve));
                    }
                    let ty = Type::Map(
                        Box::new(k_ty.unwrap_or(Type::Str)),
                        Box::new(v_ty.unwrap_or(Type::Str)),
                    );
                    Ok((Expr::MapLit(pairs), ty))
                } else {
                    let mut k_ty: Option<Type> = k_exp.cloned();
                    let mut v_ty: Option<Type> = v_exp.cloned();
                    let mut acc: Option<Expr> = None;
                    let mut pending_pairs: Vec<(Expr, Expr)> = Vec::new();
                    let flush_pairs = |acc: &mut Option<Expr>, pairs: &mut Vec<(Expr, Expr)>| {
                        if pairs.is_empty() {
                            return;
                        }
                        let taken = std::mem::take(pairs);
                        match acc.take() {
                            None => *acc = Some(Expr::MapLit(taken)),
                            Some(mut base) => {
                                for (k, v) in taken {
                                    base = Expr::MapUpdate {
                                        map: Box::new(base),
                                        key: Box::new(k),
                                        val: Box::new(v),
                                    };
                                }
                                *acc = Some(base);
                            }
                        }
                    };
                    for item in &d.items {
                        if let Some(key_ast) = item.key.as_ref() {
                            let (ke, kt) = self.lower_expr(module, key_ast, env, k_ty.as_ref())?;
                            if k_ty.is_none() {
                                k_ty = Some(kt.clone());
                            }
                            let ke = if let Some(ref ek) = k_ty {
                                self.coerce_expr(ke, &kt, ek, line)?
                            } else {
                                ke
                            };
                            let (ve, vt) =
                                self.lower_expr(module, &item.value, env, v_ty.as_ref())?;
                            if v_ty.is_none() {
                                v_ty = Some(vt.clone());
                            }
                            let ve = if let Some(ref ev) = v_ty {
                                self.coerce_expr(ve, &vt, ev, line)?
                            } else {
                                ve
                            };
                            pending_pairs.push((ke, ve));
                        } else {
                            flush_pairs(&mut acc, &mut pending_pairs);
                            let expected_map = k_ty
                                .as_ref()
                                .zip(v_ty.as_ref())
                                .map(|(k, v)| Type::Map(Box::new(k.clone()), Box::new(v.clone())));
                            let (me, mt) =
                                self.lower_expr(module, &item.value, env, expected_map.as_ref())?;
                            let Type::Map(mk, mv) = &mt else {
                                return Err(self.err_node(
                                    module,
                                    item.value.range(),
                                    format!(
                                        "dict unpacking `**d` requires a mapping, got `{}`",
                                        mt.dafny_name()
                                    ),
                                ));
                            };
                            if k_ty.is_none() {
                                k_ty = Some((**mk).clone());
                            }
                            if v_ty.is_none() {
                                v_ty = Some((**mv).clone());
                            }
                            let target_map = Type::Map(
                                Box::new(k_ty.clone().unwrap()),
                                Box::new(v_ty.clone().unwrap()),
                            );
                            let me = self.coerce_expr(me, &mt, &target_map, line)?;
                            acc = Some(match acc {
                                None => me,
                                Some(prev) => Expr::BinOp {
                                    op: BinOp::Add,
                                    left: Box::new(prev),
                                    right: Box::new(me),
                                },
                            });
                        }
                    }
                    flush_pairs(&mut acc, &mut pending_pairs);
                    let ty = Type::Map(
                        Box::new(k_ty.unwrap_or(Type::Str)),
                        Box::new(v_ty.unwrap_or(Type::Str)),
                    );
                    Ok((acc.unwrap_or_else(|| Expr::MapLit(Vec::new())), ty))
                }
            }
            py::Expr::NoneLiteral(_) => Ok((Expr::NoneLit, Type::NoneOnly)),
            py::Expr::NumberLiteral(n) => match &n.value {
                py::Number::Int(i) => {
                    let v = i.as_i64().ok_or_else(|| {
                        VerifyError::new(format!("line {line}: integer literal out of i64 range"))
                    })?;
                    Ok((Expr::IntLit(v), Type::Int))
                }
                py::Number::Float(f) => {
                    let s = format_dafny_real(*f, line)?;
                    Ok((Expr::RealLit(s), Type::Real))
                }
                _ => Err(VerifyError::new(format!(
                    "line {line}: complex numeric literal is not supported"
                ))),
            },
            py::Expr::Name(n) => {
                let id = n.id.as_str();
                if id == "self"
                    && let Some(ref self_ty) = env.current_self
                {
                    return Ok((Expr::This, self_ty.clone()));
                }
                if let Some(nv) = env.narrowed_variant.get(id) {
                    return Ok((
                        Expr::UnionUnwrap {
                            target: Box::new(nv.target_expr.clone()),
                            union_name: nv.union_name.clone(),
                            ctor_name: nv.ctor_name.clone(),
                            field_name: String::new(),
                            is_merged: false,
                        },
                        nv.variant_ty.clone(),
                    ));
                }
                if let Some((dafny_name, ty)) = env.vars.get(id) {
                    if env.narrowed_some.contains(id)
                        && let Type::Option(inner) = ty
                    {
                        return Ok((
                            Expr::OptionValue(Box::new(Expr::Var(dafny_name.clone()))),
                            (**inner).clone(),
                        ));
                    }
                    return Ok((Expr::Var(dafny_name.clone()), ty.clone()));
                }
                if self.python_mode
                    && let Some(
                        ty @ Type::Callable {
                            domain: crate::verify::ir::CallbackDomain::Checked,
                            ..
                        },
                    ) = expected_ty
                {
                    let mut ty = ty.clone();
                    let callback = self.bind_callback(module, expr, env, &mut ty, None, line)?;
                    return Ok((callback, ty));
                }
                match self.loader.resolve_symbol(module, id)? {
                    Some(ResolvedSymbol::Constant {
                        module: def_mod,
                        stmt_idx,
                    }) => {
                        let (cname, cty) = self.register_constant(&def_mod, id, stmt_idx)?;
                        Ok((Expr::Var(cname), cty))
                    }
                    Some(ResolvedSymbol::Stdlib(fqn)) => match fqn.as_str() {
                        "uuid.NAMESPACE_URL" => {
                            Ok((Expr::UuidNamespace("UUID_NAMESPACE_URL".into()), Type::Uuid))
                        }
                        "uuid.NAMESPACE_DNS" => {
                            Ok((Expr::UuidNamespace("UUID_NAMESPACE_DNS".into()), Type::Uuid))
                        }
                        "uuid.NAMESPACE_OID" => {
                            Ok((Expr::UuidNamespace("UUID_NAMESPACE_OID".into()), Type::Uuid))
                        }
                        "uuid.NAMESPACE_X500" => Ok((
                            Expr::UuidNamespace("UUID_NAMESPACE_X500".into()),
                            Type::Uuid,
                        )),
                        _ => Err(VerifyError::new(format!(
                            "line {line}: unsupported stdlib value `{fqn}` in `{module}`"
                        ))),
                    },
                    Some(ResolvedSymbol::Class { .. }) => Err(VerifyError::new(format!(
                        "line {line}: type `{id}` cannot be used directly as a value"
                    ))),
                    _ => Err(VerifyError::new(format!(
                        "line {line}: unresolved identifier `{id}` in `{module}`"
                    ))),
                }
            }
            py::Expr::Attribute(attr) => {
                let field_py = attr.attr.as_str();
                // 0. Check variant narrowing on dotted attribute path.
                if let Some(path) = expr_path(expr)
                    && let Some(nv) = env.narrowed_variant.get(&path)
                {
                    return Ok((
                        Expr::UnionUnwrap {
                            target: Box::new(nv.target_expr.clone()),
                            union_name: nv.union_name.clone(),
                            ctor_name: nv.ctor_name.clone(),
                            field_name: String::new(),
                            is_merged: false,
                        },
                        nv.variant_ty.clone(),
                    ));
                }

                if self.python_mode
                    && let Some(ResolvedSymbol::Constant {
                        module: def_mod,
                        stmt_idx,
                    }) = self.workspace_member(module, attr, env)?
                {
                    return self.qualified_constant(&def_mod, stmt_idx);
                }

                // 1a. Check `date.max` and `uuid.NAMESPACE_*`
                if field_py == "max"
                    && let py::Expr::Name(base) = attr.value.as_ref()
                    && !env.vars.contains_key(base.id.as_str())
                    && matches!(
                        self.loader.resolve_symbol(module, base.id.as_str())?,
                        Some(ResolvedSymbol::Stdlib(ref fqn)) if fqn == "datetime.date"
                    )
                {
                    return Ok((Expr::DateMax, Type::Date));
                }
                if matches!(
                    field_py,
                    "NAMESPACE_URL" | "NAMESPACE_DNS" | "NAMESPACE_OID" | "NAMESPACE_X500"
                ) && let Some((mod_fqn, attr_n)) = self.resolve_qualified_attr_fqn(module, expr)
                    && mod_fqn == "uuid"
                {
                    return Ok((Expr::UuidNamespace(format!("UUID_{attr_n}")), Type::Uuid));
                }

                // 1b. Check `(d1 - d2).days` on `Date`
                if field_py == "days"
                    && let py::Expr::BinOp(b) = attr.value.as_ref()
                    && b.op == py::Operator::Sub
                {
                    let (l_e, l_ty) = self.lower_expr(module, &b.left, env, None)?;
                    let (r_e, r_ty) = self.lower_expr(module, &b.right, env, None)?;
                    if l_ty == Type::Date && r_ty == Type::Date {
                        return Ok((
                            Expr::BinOp {
                                op: BinOp::Sub,
                                left: Box::new(l_e),
                                right: Box::new(r_e),
                            },
                            Type::Int,
                        ));
                    }
                    if l_ty == Type::DateTime && r_ty == Type::DateTime {
                        self.datetime_operation = Some(self.loc_at(module, line));
                        return Ok((
                            Expr::TimeDeltaDays(Box::new(Expr::BinOp {
                                op: BinOp::Sub,
                                left: Box::new(l_e),
                                right: Box::new(r_e),
                            })),
                            Type::Int,
                        ));
                    }
                }

                // 1c. Check `cls.MEMBER` inside a `StrEnum` `@classmethod`, and `EnumName.MEMBER`.
                if let py::Expr::Name(base) = attr.value.as_ref()
                    && base.id.as_str() == "cls"
                    && let Some(ref cls_name) = env.current_cls
                    && let Some(&eidx) = self.enum_indices.get(cls_name)
                {
                    let member = sanitize_ident(field_py);
                    if !self.enums[eidx].members.iter().any(|(m, _)| m == &member) {
                        return Err(VerifyError::new(format!(
                            "line {line}: enum `{cls_name}` has no member `{field_py}`"
                        )));
                    }
                    return Ok((
                        Expr::EnumLit {
                            enum_name: cls_name.clone(),
                            member,
                        },
                        Type::Enum(cls_name.clone()),
                    ));
                }
                if let py::Expr::Name(base) = attr.value.as_ref()
                    && !env.vars.contains_key(base.id.as_str())
                    && !(base.id.as_str() == "self" && env.current_self.is_some())
                    && !(base.id.as_str() == "cls" && env.current_cls.is_some())
                    && let Some(ResolvedSymbol::Class {
                        module: def_mod,
                        stmt_idx,
                    }) = self.loader.resolve_symbol(module, base.id.as_str())?
                {
                    let ty = self.register_class_type(&def_mod, stmt_idx)?;
                    if let Type::Enum(enum_name) = ty {
                        let member = sanitize_ident(field_py);
                        let eidx = self.enum_indices[&enum_name];
                        if !self.enums[eidx].members.iter().any(|(m, _)| m == &member) {
                            return Err(VerifyError::new(format!(
                                "line {line}: enum `{enum_name}` has no member `{field_py}`"
                            )));
                        }
                        return Ok((
                            Expr::EnumLit {
                                enum_name: enum_name.clone(),
                                member,
                            },
                            Type::Enum(enum_name),
                        ));
                    }
                }

                // 2. Otherwise lower the receiver expression.
                let (base_expr, base_ty) = self.lower_expr(module, &attr.value, env, None)?;
                // Only bound reads that retain their receiver can unwrap a
                // raising helper. Class variables can erase the receiver.
                let (base_expr, base_ty) = if self.python_mode
                    && env.bound_arguments == Some(attr.range())
                    && matches!(attr.value.as_ref(), py::Expr::Call(_))
                    && let Type::Result(ok, _) = &base_ty
                    && match ok.as_ref() {
                        Type::Dataclass(name) => self.dataclass_meta.get(name).is_some_and(|m| {
                            !m.methods.contains_key(field_py)
                                && m.fields.iter().any(|f| f.py_name == field_py)
                        }),
                        Type::Enum(name) if field_py == "value" => self
                            .enum_meta
                            .get(name)
                            .is_some_and(|m| m.boolean.is_some()),
                        _ => false,
                    } {
                    (
                        self.checked_result_value(module, &attr.value, base_expr),
                        ok.as_ref().clone(),
                    )
                } else {
                    (base_expr, base_ty)
                };
                let (res_expr, res_ty) = match &base_ty {
                    Type::Uuid if self.python_mode && field_py == "int" => (
                        Expr::Call {
                            callee: "UuidOrd".into(),
                            args: vec![base_expr],
                        },
                        Type::Int,
                    ),
                    Type::Uuid if field_py == "hex" => {
                        (Expr::UuidHex(Box::new(base_expr)), Type::Str)
                    }
                    Type::TimeDelta if field_py == "days" => {
                        (Expr::TimeDeltaDays(Box::new(base_expr)), Type::Int)
                    }
                    Type::Enum(enum_name) if field_py == "value" => {
                        if self
                            .enum_meta
                            .get(enum_name)
                            .is_some_and(|m| m.module.starts_with("fini'"))
                        {
                            return Err(self.err_node(
                                module,
                                expr.range(),
                                "Finilei variants have no enum value",
                            ));
                        }
                        if let Some(boolean) = &self.enum_meta[enum_name].boolean {
                            return Ok(boolean.value(base_expr));
                        }
                        let eidx = self.enum_indices[enum_name];
                        self.enums[eidx].emit_value_fn = true;
                        let val_ty = if self.enums[eidx].kind == EnumKind::Int {
                            Type::Int
                        } else {
                            Type::Str
                        };
                        (
                            Expr::EnumValue {
                                enum_name: enum_name.clone(),
                                expr: Box::new(base_expr),
                            },
                            val_ty,
                        )
                    }
                    Type::Enum(enum_name)
                        if self
                            .enum_meta
                            .get(enum_name)
                            .and_then(|em| em.methods.get(field_py))
                            .is_some_and(|m| m.is_property) =>
                    {
                        let (dafny_m, _, ret_ty) = self.ensure_enum_method(enum_name, field_py)?;
                        (
                            Expr::MethodCall {
                                target: Box::new(base_expr),
                                method: dafny_m,
                                args: Vec::new(),
                            },
                            ret_ty,
                        )
                    }
                    Type::Dataclass(dc_name) => {
                        let meta = self
                            .dataclass_meta
                            .get(dc_name)
                            .ok_or_else(|| {
                                VerifyError::new(format!("unknown dataclass `{dc_name}`"))
                            })?
                            .clone();
                        if let Some(field) = meta.fields.iter().find(|f| f.py_name == field_py) {
                            self.read_fields
                                .insert((dc_name.clone(), field.py_name.clone()));
                            (
                                Expr::FieldAccess {
                                    target: Box::new(base_expr),
                                    field: field.name.clone(),
                                },
                                field.ty.clone(),
                            )
                        } else if let Some(m) = meta.methods.get(field_py)
                            && m.is_property
                        {
                            let (dafny_m, _, ret_ty) =
                                self.ensure_dataclass_method(dc_name, field_py)?;
                            (
                                Expr::MethodCall {
                                    target: Box::new(base_expr),
                                    method: dafny_m,
                                    args: Vec::new(),
                                },
                                ret_ty,
                            )
                        } else if let Some((cv_expr, cv_ty)) = meta.class_vars.get(field_py) {
                            (cv_expr.clone(), cv_ty.clone())
                        } else {
                            return Err(VerifyError::new(format!(
                                "line {line}: dataclass `{dc_name}` has no field or property `{field_py}`"
                            )));
                        }
                    }
                    Type::Union(union_name) => {
                        if let Some((dafny_prop, ret_ty)) =
                            self.try_ensure_union_property(union_name, field_py)?
                        {
                            (
                                Expr::MethodCall {
                                    target: Box::new(base_expr),
                                    method: dafny_prop,
                                    args: Vec::new(),
                                },
                                ret_ty,
                            )
                        } else if let Some((dafny_field_fn, ret_ty)) =
                            self.try_ensure_union_field(union_name, field_py)?
                        {
                            (
                                Expr::MethodCall {
                                    target: Box::new(base_expr),
                                    method: dafny_field_fn,
                                    args: Vec::new(),
                                },
                                ret_ty,
                            )
                        } else {
                            return Err(VerifyError::new(format!(
                                "line {line}: unsupported attribute access `.{field_py}` on union `{union_name}`"
                            )));
                        }
                    }
                    other => {
                        return Err(VerifyError::new(format!(
                            "line {line}: unsupported attribute access `.{field_py}` on type `{}`",
                            other.dafny_name()
                        )));
                    }
                };

                // Apply dotted-path `narrowed_some` (e.g. `if contact.email and contact.email.casefold()...`).
                if let Some(path) = expr_path(expr)
                    && env.narrowed_some.contains(&path)
                    && let Type::Option(inner) = res_ty
                {
                    return Ok((Expr::OptionValue(Box::new(res_expr)), *inner));
                }
                Ok((res_expr, res_ty))
            }
            py::Expr::Subscript(sub) => {
                let (target_expr, target_ty) = self.lower_expr(module, &sub.value, env, None)?;
                // Handle slicing (`xs[start:end]`)
                if let py::Expr::Slice(sl) = sub.slice.as_ref() {
                    if sl.step.is_some() {
                        return Err(VerifyError::new(format!(
                            "line {line}: stepped slicing is not supported"
                        )));
                    }
                    let start = if let Some(lo) = sl.lower.as_deref() {
                        let (e, ty) = self.lower_expr(module, lo, env, Some(&Type::Int))?;
                        Some(self.coerce_expr(e, &ty, &Type::Int, line)?)
                    } else {
                        None
                    };
                    let end = if let Some(hi) = sl.upper.as_deref() {
                        let (e, ty) = self.lower_expr(module, hi, env, Some(&Type::Int))?;
                        Some(self.coerce_expr(e, &ty, &Type::Int, line)?)
                    } else {
                        None
                    };
                    return match target_ty {
                        Type::Str => match (start, end) {
                            (None, Some(hi)) => Ok((
                                Expr::SlicePrefix {
                                    s: Box::new(target_expr),
                                    n: Box::new(hi),
                                },
                                Type::Str,
                            )),
                            (Some(lo), None) => Ok((
                                Expr::SliceSuffix {
                                    s: Box::new(target_expr),
                                    n: Box::new(lo),
                                },
                                Type::Str,
                            )),
                            (Some(lo), Some(hi)) => Ok((
                                Expr::SliceRange {
                                    s: Box::new(target_expr),
                                    lo: Box::new(lo),
                                    hi: Box::new(hi),
                                },
                                Type::Str,
                            )),
                            (None, None) => Ok((target_expr, Type::Str)),
                        },
                        Type::Seq(_) if self.python_mode => {
                            if start.is_none() && end.is_none() {
                                return Ok((target_expr, target_ty));
                            }
                            let stop =
                                end.unwrap_or_else(|| Expr::Len(Box::new(target_expr.clone())));
                            Ok((
                                Expr::Call {
                                    callee: "PySlice".into(),
                                    args: vec![target_expr, start.unwrap_or(Expr::IntLit(0)), stop],
                                },
                                target_ty,
                            ))
                        }
                        Type::Seq(_) => Ok((
                            Expr::Slice {
                                target: Box::new(target_expr),
                                start: start.map(Box::new),
                                end: end.map(Box::new),
                            },
                            target_ty,
                        )),
                        other => Err(VerifyError::new(format!(
                            "line {line}: slicing requires `str` or sequence, got `{}`",
                            other.dafny_name()
                        ))),
                    };
                }
                if self.python_mode
                    && let Some(hit) = Self::regex_hit(&target_ty, &target_expr)
                {
                    let (key, ty) = self.lower_expr(module, &sub.slice, env, None)?;
                    if ty != Type::Int {
                        return Err(self.err_at(module, line, "expected a numbered match group"));
                    }
                    return Ok((
                        Expr::Call {
                            callee: "Py'ReGroup".into(),
                            args: vec![hit, key],
                        },
                        Type::Str,
                    ));
                }
                if let Type::Map(k_ty, v_ty) = target_ty {
                    let (key_expr, key_actual) =
                        self.lower_expr(module, &sub.slice, env, Some(&k_ty))?;
                    self.check_dynamic_key(module, line, &k_ty, &key_actual)?;
                    let key_expr = self.coerce_expr(key_expr, &key_actual, &k_ty, line)?;
                    if let Expr::Var(ref map_name) = target_expr
                        && self.total_enum_maps.contains_key(map_name)
                    {
                        return Ok((
                            Expr::Call {
                                callee: map_name.clone(),
                                args: vec![key_expr],
                            },
                            *v_ty,
                        ));
                    }
                    return Ok((
                        Expr::Index {
                            target: Box::new(target_expr),
                            index: Box::new(key_expr),
                        },
                        *v_ty,
                    ));
                }
                let (idx_expr, idx_ty) =
                    self.lower_expr(module, &sub.slice, env, Some(&Type::Int))?;
                if idx_ty != Type::Int {
                    return Err(VerifyError::new(format!(
                        "line {line}: subscript index must be `int`, got `{}`",
                        idx_ty.dafny_name()
                    )));
                }
                match target_ty {
                    Type::Str if self.python_mode => Ok((
                        Expr::Call {
                            callee: "Py'CharAt".into(),
                            args: vec![target_expr, idx_expr],
                        },
                        Type::Str,
                    )),
                    Type::Seq(inner) => {
                        let resolved_idx = match &idx_expr {
                            Expr::IntLit(k) if self.python_mode && *k >= 0 => idx_expr,
                            _ if self.python_mode => Expr::If {
                                cond: Box::new(Expr::BinOp {
                                    op: BinOp::Lt,
                                    left: Box::new(idx_expr.clone()),
                                    right: Box::new(Expr::IntLit(0)),
                                }),
                                then_br: Box::new(Expr::BinOp {
                                    op: BinOp::Add,
                                    left: Box::new(Expr::Len(Box::new(target_expr.clone()))),
                                    right: Box::new(idx_expr.clone()),
                                }),
                                else_br: Box::new(idx_expr),
                            },
                            Expr::UnaryOp {
                                op: UnaryOp::Neg,
                                expr: neg_inner,
                            } => Expr::BinOp {
                                op: BinOp::Sub,
                                left: Box::new(Expr::Len(Box::new(target_expr.clone()))),
                                right: neg_inner.clone(),
                            },
                            Expr::IntLit(k) if *k < 0 => Expr::BinOp {
                                op: BinOp::Sub,
                                left: Box::new(Expr::Len(Box::new(target_expr.clone()))),
                                right: Box::new(Expr::IntLit(-*k)),
                            },
                            _ => idx_expr,
                        };
                        Ok((
                            Expr::Index {
                                target: Box::new(target_expr),
                                index: Box::new(resolved_idx),
                            },
                            *inner,
                        ))
                    }
                    Type::Tuple(ref elem_tys) => {
                        if let Expr::IntLit(k) = idx_expr
                            && k >= 0
                            && (k as usize) < elem_tys.len()
                        {
                            let idx = k as usize;
                            Ok((
                                Expr::TupleIndex {
                                    target: Box::new(target_expr),
                                    index: idx,
                                },
                                elem_tys[idx].clone(),
                            ))
                        } else {
                            Err(VerifyError::new(format!(
                                "line {line}: tuple subscript requires constant in-bounds index"
                            )))
                        }
                    }
                    other => Err(VerifyError::new(format!(
                        "line {line}: unsupported subscript on type `{}`",
                        other.dafny_name()
                    ))),
                }
            }
            py::Expr::UnaryOp(u) => match u.op {
                py::UnaryOp::Not => {
                    let inner = self.lower_as_bool(module, &u.operand, env)?;
                    Ok((
                        Expr::UnaryOp {
                            op: UnaryOp::Not,
                            expr: Box::new(inner),
                        },
                        Type::Bool,
                    ))
                }
                py::UnaryOp::USub => {
                    let (inner, ty) = self.lower_expr(module, &u.operand, env, expected_ty)?;
                    Ok((
                        Expr::UnaryOp {
                            op: UnaryOp::Neg,
                            expr: Box::new(inner),
                        },
                        ty,
                    ))
                }
                py::UnaryOp::UAdd => self.lower_expr(module, &u.operand, env, expected_ty),
                _ => Err(VerifyError::new(format!(
                    "line {line}: unsupported unary operator"
                ))),
            },
            py::Expr::BoolOp(b) => self.lower_bool_op(module, b, env, expected_ty, line),
            py::Expr::Compare(c) => self.lower_compare(module, c, env, line),
            py::Expr::BinOp(b) => self.lower_bin_op(module, b, env, expected_ty, line),
            py::Expr::If(if_exp) => self.lower_if_expr(module, if_exp, env, expected_ty, line),
            py::Expr::Set(s) => {
                let eff_expected = match expected_ty {
                    Some(Type::Option(inner)) => Some(inner.as_ref()),
                    other => other,
                };
                let elem_exp = match eff_expected {
                    Some(Type::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let mut elts = Vec::with_capacity(s.elts.len());
                let mut elem_ty: Option<Type> = elem_exp.cloned();
                for e in &s.elts {
                    let (le, lt) = self.lower_expr(module, e, env, elem_ty.as_ref())?;
                    if elem_ty.is_none() {
                        elem_ty = Some(lt.clone());
                    }
                    let le = if let Some(ref et) = elem_ty {
                        self.coerce_expr(le, &lt, et, line)?
                    } else {
                        le
                    };
                    elts.push(le);
                }
                let ty = Type::Set(Box::new(elem_ty.unwrap_or(Type::Int)));
                Ok((Expr::SetLit(elts), ty))
            }
            py::Expr::Tuple(t) => {
                let eff_expected = match expected_ty {
                    Some(Type::Option(inner)) => Some(inner.as_ref()),
                    other => other,
                };
                if t.elts.iter().any(|e| matches!(e, py::Expr::Starred(_))) {
                    let elem_exp = match eff_expected {
                        Some(Type::Seq(inner)) => Some(inner.as_ref()),
                        _ => None,
                    };
                    return self.lower_starred_seq_literal(module, &t.elts, env, elem_exp, line);
                }
                if let Some(Type::Tuple(elem_tys)) = eff_expected
                    && elem_tys.len() == t.elts.len()
                {
                    let mut elts = Vec::with_capacity(t.elts.len());
                    for (e, exp) in t.elts.iter().zip(elem_tys.iter()) {
                        let (le, lt) = self.lower_expr(module, e, env, Some(exp))?;
                        elts.push(self.coerce_expr(le, &lt, exp, line)?);
                    }
                    return Ok((Expr::TupleLit(elts), Type::Tuple(elem_tys.clone())));
                }
                if let Some(Type::Seq(inner)) = eff_expected {
                    let mut elts = Vec::with_capacity(t.elts.len());
                    for e in &t.elts {
                        let (le, lt) = self.lower_expr(module, e, env, Some(inner))?;
                        elts.push(self.coerce_expr(le, &lt, inner, line)?);
                    }
                    return Ok((Expr::SeqLit(elts), Type::Seq(inner.clone())));
                }
                if t.elts.is_empty() {
                    if let Some(Type::Set(inner)) = eff_expected {
                        return Ok((Expr::SetLit(Vec::new()), Type::Set(inner.clone())));
                    }
                    if let Some(Type::Union(u_name)) = eff_expected
                        && let Some(&uidx) = self.union_indices.get(u_name)
                    {
                        let seq_members: Vec<&Type> = self.unions[uidx]
                            .member_types
                            .iter()
                            .filter(|m| matches!(m, Type::Seq(_)))
                            .collect();
                        if seq_members.len() == 1 {
                            return Ok((Expr::SeqLit(Vec::new()), seq_members[0].clone()));
                        }
                        let set_members: Vec<&Type> = self.unions[uidx]
                            .member_types
                            .iter()
                            .filter(|m| matches!(m, Type::Set(_)))
                            .collect();
                        if set_members.len() == 1 {
                            return Ok((Expr::SetLit(Vec::new()), set_members[0].clone()));
                        }
                    }
                    return Ok((Expr::SeqLit(Vec::new()), Type::Seq(Box::new(Type::Int))));
                }
                let mut elts = Vec::with_capacity(t.elts.len());
                let mut tys = Vec::with_capacity(t.elts.len());
                for e in &t.elts {
                    let (le, lt) = self.lower_expr(module, e, env, None)?;
                    elts.push(le);
                    tys.push(lt);
                }
                if tys.len() >= 2 {
                    Ok((Expr::TupleLit(elts), Type::Tuple(tys)))
                } else {
                    Ok((
                        Expr::SeqLit(elts),
                        Type::Seq(Box::new(tys.into_iter().next().unwrap())),
                    ))
                }
            }
            py::Expr::List(l) => {
                let eff_expected = match expected_ty {
                    Some(Type::Option(inner)) => Some(inner.as_ref()),
                    other => other,
                };
                let elem_exp: Option<Type> = match eff_expected {
                    Some(Type::Seq(inner)) => Some((**inner).clone()),
                    Some(Type::Union(u_name)) => self.union_indices.get(u_name).and_then(|&uidx| {
                        let seqs: Vec<&Type> = self.unions[uidx]
                            .member_types
                            .iter()
                            .filter_map(|m| match m {
                                Type::Seq(inner) => Some(inner.as_ref()),
                                _ => None,
                            })
                            .collect();
                        (seqs.len() == 1).then(|| seqs[0].clone())
                    }),
                    _ => None,
                };
                if l.elts.iter().any(|e| matches!(e, py::Expr::Starred(_))) {
                    return self.lower_starred_seq_literal(
                        module,
                        &l.elts,
                        env,
                        elem_exp.as_ref(),
                        line,
                    );
                }
                let mut elts = Vec::with_capacity(l.elts.len());
                let mut elem_ty: Option<Type> = elem_exp;
                for e in &l.elts {
                    let (le, lt) = self.lower_expr(module, e, env, elem_ty.as_ref())?;
                    if elem_ty.is_none() {
                        elem_ty = Some(lt.clone());
                    }
                    let le = if let Some(ref et) = elem_ty {
                        self.coerce_expr(le, &lt, et, line)?
                    } else {
                        le
                    };
                    elts.push(le);
                }
                if l.elts.is_empty()
                    && let Some(Type::Set(inner)) = eff_expected
                {
                    return Ok((Expr::SetLit(Vec::new()), Type::Set(inner.clone())));
                }
                let ty = Type::Seq(Box::new(elem_ty.unwrap_or(Type::Int)));
                Ok((Expr::SeqLit(elts), ty))
            }
            py::Expr::SetComp(sc) => self.lower_set_comp(module, sc, env, line),
            py::Expr::DictComp(dc) => self.lower_dict_comp(module, dc, env, expected_ty, line),
            py::Expr::ListComp(lc) => {
                if lc.generators.len() == 1 {
                    self.lower_seq_comp(module, &lc.generators[0], &lc.elt, env, line)
                } else if lc.generators.len() == 2 {
                    self.lower_flatten_seq_comp(
                        module,
                        &lc.generators[0],
                        &lc.generators[1],
                        &lc.elt,
                        env,
                        line,
                    )
                } else {
                    Err(VerifyError::new(format!(
                        "line {line}: list comprehensions with >2 generators are not supported"
                    )))
                }
            }
            py::Expr::Call(call) => self.lower_call(module, call, env, expected_ty, line),
            _ => Err(self.err_node(
                module,
                expr.range(),
                "unsupported expression in pure verification subset",
            )),
        }
    }

    pub(super) fn lower_bool_op(
        &mut self,
        module: &str,
        b: &py::ExprBoolOp,
        env: &LocalEnv,
        expected_ty: Option<&Type>,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        match b.op {
            py::BoolOp::And => {
                let mut cur_env = env.clone();
                let mut iter = b.values.iter();
                let first = iter.next().unwrap();
                let mut acc = self.lower_as_bool(module, first, &cur_env)?;
                cur_env = cur_env.with_narrowed(&extract_positive_some(first));
                self.apply_isinstance_narrowing(module, first, env, &mut cur_env)?;
                for val in iter {
                    let rhs = self.lower_as_bool(module, val, &cur_env)?;
                    let prev_env = cur_env.clone();
                    cur_env = cur_env.with_narrowed(&extract_positive_some(val));
                    self.apply_isinstance_narrowing(module, val, &prev_env, &mut cur_env)?;
                    acc = Expr::BinOp {
                        op: BinOp::And,
                        left: Box::new(acc),
                        right: Box::new(rhs),
                    };
                }
                Ok((acc, Type::Bool))
            }
            py::BoolOp::Or => {
                // Support Python fallback idioms on `Option<T>` (2 or more operands):
                // 1) `(opt_str or None)` -> `StrOrNone(opt_str)`
                // 2) `(opt_x or opt_y)` -> `if truthy(opt_x) then opt_x else opt_y` (`Option<T>`)
                // 3) `(opt_a or opt_b or fallback)` -> chained `OptionOrElse` (`T`)
                if b.values.len() >= 2 && expected_ty != Some(&Type::Bool) {
                    let (first_expr, first_ty) =
                        self.lower_expr(module, &b.values[0], env, None)?;
                    if first_ty == Type::Str {
                        let mut lowered: Vec<(Expr, Type)> = Vec::with_capacity(b.values.len());
                        lowered.push((first_expr, Type::Str));
                        for val in &b.values[1..] {
                            lowered.push(self.lower_expr(module, val, env, None)?);
                        }
                        if lowered.iter().all(|(_, t)| *t == Type::Str) {
                            let (mut acc, _) = lowered.pop().unwrap();
                            for (e, _) in lowered.into_iter().rev() {
                                let tmp = self.fresh_local_name(env, "s");
                                acc = Expr::Let {
                                    var: tmp.clone(),
                                    val: Box::new(e),
                                    body: Box::new(Expr::If {
                                        cond: Box::new(Expr::BinOp {
                                            op: BinOp::Ne,
                                            left: Box::new(Expr::Var(tmp.clone())),
                                            right: Box::new(Expr::StrLit(String::new())),
                                        }),
                                        then_br: Box::new(Expr::Var(tmp)),
                                        else_br: Box::new(acc),
                                    }),
                                };
                            }
                            return Ok((acc, Type::Str));
                        }
                        if lowered.len() == 2 && lowered[1].1 == Type::NoneOnly {
                            let tmp = self.fresh_local_name(env, "s");
                            let (e, _) = lowered.into_iter().next().unwrap();
                            return Ok((
                                Expr::Let {
                                    var: tmp.clone(),
                                    val: Box::new(e),
                                    body: Box::new(Expr::If {
                                        cond: Box::new(Expr::BinOp {
                                            op: BinOp::Ne,
                                            left: Box::new(Expr::Var(tmp.clone())),
                                            right: Box::new(Expr::StrLit(String::new())),
                                        }),
                                        then_br: Box::new(Expr::Some(Box::new(Expr::Var(tmp)))),
                                        else_br: Box::new(Expr::NoneLit),
                                    }),
                                },
                                Type::Option(Box::new(Type::Str)),
                            ));
                        }
                        // `str or Option<str>` (and chains `str or Option<str> or None`)
                        // -> `if |a| > 0 then Some(a) else b` (`Option<string>`)
                        if lowered.len() >= 2
                            && lowered[..lowered.len() - 1].iter().all(|(_, t)| {
                                *t == Type::Str || *t == Type::Option(Box::new(Type::Str))
                            })
                            && (lowered.last().unwrap().1 == Type::Option(Box::new(Type::Str))
                                || lowered.last().unwrap().1 == Type::NoneOnly)
                        {
                            let (mut acc, acc_t) = lowered.pop().unwrap();
                            if acc_t == Type::NoneOnly {
                                acc = Expr::NoneLit;
                            }
                            for (e, t) in lowered.into_iter().rev() {
                                if t == Type::Str {
                                    if is_cheap_scrutinee(&e) {
                                        acc = Expr::If {
                                            cond: Box::new(Expr::BinOp {
                                                op: BinOp::Gt,
                                                left: Box::new(Expr::Len(Box::new(e.clone()))),
                                                right: Box::new(Expr::IntLit(0)),
                                            }),
                                            then_br: Box::new(Expr::Some(Box::new(e))),
                                            else_br: Box::new(acc),
                                        };
                                    } else {
                                        let tmp = self.fresh_local_name(env, "s");
                                        acc = Expr::Let {
                                            var: tmp.clone(),
                                            val: Box::new(e),
                                            body: Box::new(Expr::If {
                                                cond: Box::new(Expr::BinOp {
                                                    op: BinOp::Gt,
                                                    left: Box::new(Expr::Len(Box::new(Expr::Var(
                                                        tmp.clone(),
                                                    )))),
                                                    right: Box::new(Expr::IntLit(0)),
                                                }),
                                                then_br: Box::new(Expr::Some(Box::new(Expr::Var(
                                                    tmp,
                                                )))),
                                                else_br: Box::new(acc),
                                            }),
                                        };
                                    }
                                } else {
                                    let cond = self.truthy_to_bool(e.clone(), &t);
                                    acc = Expr::If {
                                        cond: Box::new(cond),
                                        then_br: Box::new(e),
                                        else_br: Box::new(acc),
                                    };
                                }
                            }
                            return Ok((acc, Type::Option(Box::new(Type::Str))));
                        }
                    } else if let Type::Seq(_) = first_ty {
                        let mut lowered: Vec<(Expr, Type)> = Vec::with_capacity(b.values.len());
                        lowered.push((first_expr, first_ty.clone()));
                        let mut all_seq_compatible = true;
                        for val in &b.values[1..] {
                            let (e, t) = self.lower_expr(module, val, env, Some(&first_ty))?;
                            if let Ok(coerced) = self.coerce_expr(e, &t, &first_ty, line) {
                                lowered.push((coerced, first_ty.clone()));
                            } else {
                                all_seq_compatible = false;
                                break;
                            }
                        }
                        if all_seq_compatible {
                            let (mut acc, _) = lowered.pop().unwrap();
                            for (e, _) in lowered.into_iter().rev() {
                                if is_cheap_scrutinee(&e) {
                                    acc = Expr::If {
                                        cond: Box::new(Expr::BinOp {
                                            op: BinOp::Gt,
                                            left: Box::new(Expr::Len(Box::new(e.clone()))),
                                            right: Box::new(Expr::IntLit(0)),
                                        }),
                                        then_br: Box::new(e),
                                        else_br: Box::new(acc),
                                    };
                                } else {
                                    let tmp = self.fresh_local_name(env, "seq_v");
                                    acc = Expr::Let {
                                        var: tmp.clone(),
                                        val: Box::new(e),
                                        body: Box::new(Expr::If {
                                            cond: Box::new(Expr::BinOp {
                                                op: BinOp::Gt,
                                                left: Box::new(Expr::Len(Box::new(Expr::Var(
                                                    tmp.clone(),
                                                )))),
                                                right: Box::new(Expr::IntLit(0)),
                                            }),
                                            then_br: Box::new(Expr::Var(tmp)),
                                            else_br: Box::new(acc),
                                        }),
                                    };
                                }
                            }
                            return Ok((acc, first_ty));
                        }
                    } else if let Type::Enum(ref enum_name) = first_ty
                        && self.is_str_enum(enum_name)
                    {
                        if b.values.len() == 2 {
                            let (rhs_e, rhs_t) =
                                self.lower_expr(module, &b.values[1], env, None)?;
                            if rhs_t == Type::Str {
                                let e_str = Expr::EnumValue {
                                    enum_name: enum_name.clone(),
                                    expr: Box::new(first_expr),
                                };
                                let tmp = self.fresh_local_name(env, "s");
                                return Ok((
                                    Expr::Let {
                                        var: tmp.clone(),
                                        val: Box::new(e_str),
                                        body: Box::new(Expr::If {
                                            cond: Box::new(Expr::BinOp {
                                                op: BinOp::Ne,
                                                left: Box::new(Expr::Var(tmp.clone())),
                                                right: Box::new(Expr::StrLit(String::new())),
                                            }),
                                            then_br: Box::new(Expr::Var(tmp)),
                                            else_br: Box::new(rhs_e),
                                        }),
                                    },
                                    Type::Str,
                                ));
                            }
                        }
                    } else if let Type::Option(inner) = first_ty {
                        if b.values.len() == 2 && matches!(b.values[1], py::Expr::NoneLiteral(_)) {
                            if *inner == Type::Str {
                                return Ok((
                                    Expr::StrOrNone(Box::new(first_expr)),
                                    Type::Option(Box::new(Type::Str)),
                                ));
                            }
                            if self.type_may_be_falsy(&inner, &mut HashSet::new()) {
                                let v = self.fresh_local_name(env, "v");
                                let v_truthy = self.truthy_to_bool(Expr::Var(v.clone()), &inner);
                                return Ok((
                                    Expr::Match {
                                        scrutinee: Box::new(first_expr),
                                        arms: vec![
                                            (MatchPattern::Ctor("None".into()), Expr::NoneLit),
                                            (
                                                MatchPattern::CtorBind("Some".into(), v.clone()),
                                                Expr::If {
                                                    cond: Box::new(v_truthy),
                                                    then_br: Box::new(Expr::Some(Box::new(
                                                        Expr::Var(v),
                                                    ))),
                                                    else_br: Box::new(Expr::NoneLit),
                                                },
                                            ),
                                        ],
                                    },
                                    Type::Option(inner),
                                ));
                            }
                            return Ok((first_expr, Type::Option(inner)));
                        }
                        // Lower remaining operands right-to-left.
                        let mut lowered: Vec<(Expr, Type)> = Vec::with_capacity(b.values.len());
                        lowered.push((first_expr, Type::Option(inner.clone())));
                        for val in &b.values[1..] {
                            let (e, ty) = self.lower_expr(module, val, env, Some(&inner))?;
                            lowered.push((e, ty));
                        }
                        let (mut acc_expr, mut acc_ty) = lowered.pop().unwrap();
                        while let Some((lhs_e, lhs_t)) = lowered.pop() {
                            if let Type::Option(ref l_inner) = lhs_t {
                                if matches!(acc_ty, Type::Option(_)) || acc_ty == Type::NoneOnly {
                                    // Both sides are Option<T> -> keep Option<T>
                                    let opt_ty = Type::Option(l_inner.clone());
                                    let rhs_c =
                                        self.coerce_expr(acc_expr, &acc_ty, &opt_ty, line)?;
                                    let cond = self.truthy_to_bool(lhs_e.clone(), &lhs_t);
                                    acc_expr = Expr::If {
                                        cond: Box::new(cond),
                                        then_br: Box::new(lhs_e),
                                        else_br: Box::new(rhs_c),
                                    };
                                    acc_ty = opt_ty;
                                } else if let Type::Enum(ref enum_name) = **l_inner
                                    && self.is_str_enum(enum_name)
                                    && acc_ty == Type::Str
                                {
                                    // `Option<StrEnum> or "fallback"` -> `string` via `EnumName_value(...)`
                                    let v = self.fresh_local_name(env, "ev");
                                    let ev_str = Expr::EnumValue {
                                        enum_name: enum_name.clone(),
                                        expr: Box::new(Expr::Var(v.clone())),
                                    };
                                    let some_br = if matches!(&acc_expr, Expr::StrLit(s) if s.is_empty())
                                    {
                                        ev_str
                                    } else {
                                        Expr::If {
                                            cond: Box::new(Expr::BinOp {
                                                op: BinOp::Ne,
                                                left: Box::new(ev_str.clone()),
                                                right: Box::new(Expr::StrLit(String::new())),
                                            }),
                                            then_br: Box::new(ev_str),
                                            else_br: Box::new(acc_expr.clone()),
                                        }
                                    };
                                    acc_expr = Expr::Match {
                                        scrutinee: Box::new(lhs_e),
                                        arms: vec![
                                            (MatchPattern::Ctor("None".into()), acc_expr),
                                            (MatchPattern::CtorBind("Some".into(), v), some_br),
                                        ],
                                    };
                                    acc_ty = Type::Str;
                                } else {
                                    let rhs_c =
                                        self.coerce_expr(acc_expr, &acc_ty, l_inner, line)?;
                                    let is_zero_fallback =
                                        matches!(**l_inner, Type::Int | Type::TimeDelta)
                                            && is_zero_int_or_timedelta(&rhs_c);
                                    if !self.type_may_be_falsy(l_inner, &mut HashSet::new())
                                        || is_zero_fallback
                                    {
                                        acc_expr = Expr::OptionOrElse {
                                            opt: Box::new(lhs_e),
                                            fallback: Box::new(rhs_c),
                                            empty_str_is_falsy: false,
                                        };
                                    } else if **l_inner == Type::Str {
                                        acc_expr = Expr::OptionOrElse {
                                            opt: Box::new(lhs_e),
                                            fallback: Box::new(rhs_c),
                                            empty_str_is_falsy: true,
                                        };
                                    } else {
                                        let v = self.fresh_local_name(env, "v");
                                        let v_truthy =
                                            self.truthy_to_bool(Expr::Var(v.clone()), l_inner);
                                        acc_expr = Expr::Match {
                                            scrutinee: Box::new(lhs_e),
                                            arms: vec![
                                                (MatchPattern::Ctor("None".into()), rhs_c.clone()),
                                                (
                                                    MatchPattern::CtorBind(
                                                        "Some".into(),
                                                        v.clone(),
                                                    ),
                                                    Expr::If {
                                                        cond: Box::new(v_truthy),
                                                        then_br: Box::new(Expr::Var(v)),
                                                        else_br: Box::new(rhs_c),
                                                    },
                                                ),
                                            ],
                                        };
                                    }
                                    acc_ty = (**l_inner).clone();
                                }
                            } else {
                                // Non-option lhs fallback (e.g. `s or fallback`)
                                let cond = self.truthy_to_bool(lhs_e.clone(), &lhs_t);
                                let rhs_c = self.coerce_expr(acc_expr, &acc_ty, &lhs_t, line)?;
                                acc_expr = Expr::If {
                                    cond: Box::new(cond),
                                    then_br: Box::new(lhs_e),
                                    else_br: Box::new(rhs_c),
                                };
                                acc_ty = lhs_t;
                            }
                        }
                        return Ok((acc_expr, acc_ty));
                    }
                }
                let mut cur_env = env.clone();
                let mut iter = b.values.iter();
                let first = iter.next().unwrap();
                let mut acc = self.lower_as_bool(module, first, &cur_env)?;
                let prev_env = cur_env.clone();
                cur_env = cur_env.with_narrowed(&extract_negative_some(first));
                self.apply_negative_isinstance_narrowing(module, first, &prev_env, &mut cur_env)?;
                for val in iter {
                    let rhs = self.lower_as_bool(module, val, &cur_env)?;
                    let prev_env = cur_env.clone();
                    cur_env = cur_env.with_narrowed(&extract_negative_some(val));
                    self.apply_negative_isinstance_narrowing(module, val, &prev_env, &mut cur_env)?;
                    acc = Expr::BinOp {
                        op: BinOp::Or,
                        left: Box::new(acc),
                        right: Box::new(rhs),
                    };
                }
                Ok((acc, Type::Bool))
            }
        }
    }

    pub(super) fn lower_compare(
        &mut self,
        module: &str,
        c: &py::ExprCompare,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let mut pairs = Vec::with_capacity(c.ops.len());
        for (i, &op) in c.ops.iter().enumerate() {
            let lhs_ast = &c.operands[i];
            let rhs_ast = &c.operands[i + 1];
            let pair = self.lower_compare_pair(module, lhs_ast, op, rhs_ast, env, line)?;
            pairs.push(pair);
        }
        let mut iter = pairs.into_iter();
        let mut acc = iter.next().unwrap();
        for p in iter {
            acc = Expr::BinOp {
                op: BinOp::And,
                left: Box::new(acc),
                right: Box::new(p),
            };
        }
        Ok((acc, Type::Bool))
    }

    // Keep dynamic tags intact outside the comparison. Selecting py_int
    // creates a proof obligation on every path not already known to be bool.
    fn integer_operand(expr: Expr, ty: &Type) -> Expr {
        let bit = |value| Expr::If {
            cond: Box::new(value),
            then_br: Box::new(Expr::IntLit(1)),
            else_br: Box::new(Expr::IntLit(0)),
        };
        if *ty == Type::Bool {
            return bit(expr);
        }
        let value = if matches!(ty, Type::Option(_)) {
            Expr::OptionValue(Box::new(expr))
        } else {
            expr
        };
        let name = "integer'operand";
        let target = || Box::new(Expr::Var(name.into()));
        Expr::Let {
            var: name.into(),
            val: Box::new(value),
            body: Box::new(Expr::If {
                cond: Box::new(Expr::UnionVariantTest {
                    target: target(),
                    union_name: "PyObject".into(),
                    ctor_name: "PyBool".into(),
                }),
                then_br: Box::new(bit(Expr::FieldAccess {
                    target: target(),
                    field: "py_bool".into(),
                })),
                else_br: Box::new(Expr::FieldAccess {
                    target: target(),
                    field: "py_int".into(),
                }),
            }),
        }
    }

    pub(super) fn dynamic_object(ty: &Type) -> bool {
        let base = match ty {
            Type::Option(inner) => inner.as_ref(),
            other => other,
        };
        matches!(base, Type::Opaque(name) if name == "PyObject")
    }

    // Structural equality would equate two representations without
    // accounting for Python's user-defined equality or numeric coercion.
    pub(super) fn contains_dynamic_object(&self, ty: &Type) -> bool {
        self.contains_type(ty, |t| {
            matches!(t, Type::Opaque(name) if name == "PyObject" || name == "Py'ReHit")
                || matches!(t, Type::Callable { .. })
        })
    }

    fn contains_type(&self, ty: &Type, matches_type: impl Fn(&Type) -> bool) -> bool {
        let mut pending = vec![ty];
        let mut visited = HashSet::new();
        while let Some(t) = pending.pop() {
            match t {
                _ if matches_type(t) => return true,
                Type::Option(t) | Type::Seq(t) | Type::Set(t) => pending.push(t),
                Type::Map(k, v) | Type::Result(k, v) => {
                    pending.push(k);
                    pending.push(v);
                }
                Type::Tuple(types) => pending.extend(types),
                Type::Union(name) if visited.insert(t) => {
                    if let Some(&idx) = self.union_indices.get(name) {
                        pending.extend(&self.unions[idx].member_types);
                    }
                }
                Type::Dataclass(name) if visited.insert(t) => {
                    if let Some(meta) = self.dataclass_meta.get(name) {
                        pending.extend(meta.fields.iter().map(|f| &f.ty));
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn has_mixed_json_numbers(&self, ty: &Type) -> bool {
        match ty {
            Type::Option(inner) | Type::Seq(inner) | Type::Set(inner) => {
                self.has_mixed_json_numbers(inner)
            }
            Type::Map(_, value) => self.has_mixed_json_numbers(value),
            Type::Union(name) => {
                let Some(&idx) = self.union_indices.get(name) else {
                    return false;
                };
                let spec = &self.unions[idx];
                spec.concrete_containers
                    && spec
                        .member_types
                        .iter()
                        .filter(|m| matches!(m, Type::Bool | Type::Int | Type::Real))
                        .count()
                        > 1
            }
            _ => false,
        }
    }

    pub(super) fn lower_compare_pair(
        &mut self,
        module: &str,
        lhs_ast: &py::Expr,
        op: py::CmpOp,
        rhs_ast: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        if matches!(op, py::CmpOp::Is | py::CmpOp::IsNot)
            && matches!(rhs_ast, py::Expr::NoneLiteral(_))
            && let Some(test) = self.regex_test(module, lhs_ast, env)?
        {
            return Ok(if op == py::CmpOp::IsNot {
                test
            } else {
                Expr::UnaryOp {
                    op: UnaryOp::Not,
                    expr: Box::new(test),
                }
            });
        }
        // Identity with None must handle missing map keys as well as a
        // present PyNull. Do not equate arbitrary Python objects structurally.
        if matches!(
            op,
            py::CmpOp::Is | py::CmpOp::IsNot | py::CmpOp::Eq | py::CmpOp::NotEq
        ) && (matches!(lhs_ast, py::Expr::NoneLiteral(_))
            || matches!(rhs_ast, py::Expr::NoneLiteral(_)))
        {
            let other = if matches!(rhs_ast, py::Expr::NoneLiteral(_)) {
                lhs_ast
            } else {
                rhs_ast
            };
            // Only observe the attribute's presence, never infer UTC or a
            // non-None utcoffset. Keep ordinary record fields named tzinfo.
            if self.python_mode
                && matches!(op, py::CmpOp::Is | py::CmpOp::IsNot)
                && let py::Expr::Attribute(attr) = other
                && attr.attr.as_str() == "tzinfo"
                && expr_path(&attr.value).is_some()
                && let (target, Type::DateTime) = self.lower_expr(module, &attr.value, env, None)?
            {
                self.prelude.tzinfo_presence = true;
                let present = Expr::FieldAccess {
                    target: Box::new(target),
                    field: "hasTzinfo'".into(),
                };
                return Ok(if op == py::CmpOp::Is {
                    Expr::UnaryOp {
                        op: UnaryOp::Not,
                        expr: Box::new(present),
                    }
                } else {
                    present
                });
            }
            let (value, ty) = self.lower_un_narrowed_if_option(module, other, env)?;
            if self.python_mode
                && matches!(op, py::CmpOp::Eq | py::CmpOp::NotEq)
                && matches!(&ty, Type::Option(inner) if matches!(**inner, Type::Callable { .. }))
            {
                return Err(self.err_at(module, line, "cannot compare an optional callback"));
            }
            let identity = matches!(op, py::CmpOp::Is | py::CmpOp::IsNot);
            if self.python_mode
                && (Self::dynamic_object(&ty) || (identity && !matches!(ty, Type::Option(_))))
            {
                if !identity {
                    return Err(self.err_at(module, line, "cannot compare an opaque value"));
                }
                if matches!(ty, Type::Result(..)) {
                    return Err(self.err_at(
                        module,
                        line,
                        "bind a raising call before comparing its value",
                    ));
                }
                if matches!(value, Expr::NoneLit) {
                    return Ok(Expr::BoolLit(op == py::CmpOp::Is));
                }
                // A specialized parameter can make the test constant. Keep the
                // operand in a let so its own obligations are still checked.
                let name = self.fresh_local_name(env, "checked_object");
                let test = if ty == Type::Unit {
                    Expr::BoolLit(true)
                } else {
                    self.build_isinstance_check(
                        &Expr::Var(name.clone()),
                        &ty,
                        &Type::NoneOnly,
                        line,
                    )?
                };
                return Ok(Expr::Let {
                    var: name,
                    val: Box::new(value),
                    body: Box::new(if op == py::CmpOp::IsNot {
                        Expr::UnaryOp {
                            op: UnaryOp::Not,
                            expr: Box::new(test),
                        }
                    } else {
                        test
                    }),
                });
            }
            if matches!(ty, Type::Option(_)) {
                return Ok(if matches!(op, py::CmpOp::Is | py::CmpOp::Eq) {
                    Expr::OptionIsNone(Box::new(value))
                } else {
                    Expr::OptionIsSome(Box::new(value))
                });
            }
        }

        // Handle `x in (None, "")` / `x in (e1, e2, ...)` tuple literal membership cleanly!
        if matches!(op, py::CmpOp::In | py::CmpOp::NotIn)
            && let py::Expr::Tuple(t) = rhs_ast
        {
            let is_in = op == py::CmpOp::In;
            if is_none_empty_str_tuple(&t.elts) {
                let (lhs_expr, lhs_ty) = self.lower_un_narrowed_if_option(module, lhs_ast, env)?;
                if lhs_ty == Type::Option(Box::new(Type::Str)) {
                    let pred = Expr::IsEmptyOrNone(Box::new(lhs_expr));
                    return Ok(if is_in {
                        pred
                    } else {
                        Expr::UnaryOp {
                            op: UnaryOp::Not,
                            expr: Box::new(pred),
                        }
                    });
                }
            }
            if t.elts.is_empty() {
                return Ok(Expr::BoolLit(!is_in));
            }
            let cmp_op = if is_in {
                py::CmpOp::Eq
            } else {
                py::CmpOp::NotEq
            };
            let comb_op = if is_in { BinOp::Or } else { BinOp::And };
            let mut acc =
                self.lower_compare_pair(module, lhs_ast, cmp_op, &t.elts[0], env, line)?;
            for elt in &t.elts[1..] {
                let next = self.lower_compare_pair(module, lhs_ast, cmp_op, elt, env, line)?;
                acc = Expr::BinOp {
                    op: comb_op,
                    left: Box::new(acc),
                    right: Box::new(next),
                };
            }
            return Ok(acc);
        }

        let (mut lhs_expr, mut lhs_ty) = self.lower_expr(module, lhs_ast, env, None)?;
        let (mut rhs_expr, mut rhs_ty) = self.lower_expr(module, rhs_ast, env, None)?;

        if self.python_mode
            && (matches!(lhs_ty, Type::Result(..)) || matches!(rhs_ty, Type::Result(..)))
        {
            return Err(self.err_at(
                module,
                line,
                "bind a raising call before comparing its value",
            ));
        }

        if self.python_mode
            && matches!(
                op,
                py::CmpOp::Eq
                    | py::CmpOp::NotEq
                    | py::CmpOp::Gt
                    | py::CmpOp::GtE
                    | py::CmpOp::Lt
                    | py::CmpOp::LtE
            )
        {
            if rhs_ty == Type::Int && (Self::dynamic_object(&lhs_ty) || lhs_ty == Type::Bool) {
                lhs_expr = Self::integer_operand(lhs_expr, &lhs_ty);
                lhs_ty = Type::Int;
            } else if lhs_ty == Type::Int && (Self::dynamic_object(&rhs_ty) || rhs_ty == Type::Bool)
            {
                rhs_expr = Self::integer_operand(rhs_expr, &rhs_ty);
                rhs_ty = Type::Int;
            }
        }
        let rhs_compared = match (&op, &rhs_ty) {
            (py::CmpOp::In | py::CmpOp::NotIn, Type::Map(key, _)) => key.as_ref(),
            _ => &rhs_ty,
        };
        // Datetimes with different tzinfo presence can compare equal
        // (e.g. a tzinfo whose utcoffset returns None), even inside records.
        if self.python_mode
            && self.datetime_operation.is_none()
            && (self.contains_type(&lhs_ty, |t| *t == Type::DateTime)
                || self.contains_type(rhs_compared, |t| *t == Type::DateTime))
        {
            self.datetime_operation = Some(self.loc_at(module, line));
        }
        if self.python_mode
            && (self.contains_dynamic_object(&lhs_ty) || self.contains_dynamic_object(rhs_compared))
        {
            return Err(self.err_at(module, line, "cannot compare an opaque value"));
        }

        // A record update or frozen copy can preserve every value yet
        // change identity. Only compare singletons structurally.
        if self.python_mode
            && matches!(op, py::CmpOp::Is | py::CmpOp::IsNot)
            && !matches!(lhs_ty, Type::NoneOnly)
            && !matches!(rhs_ty, Type::NoneOnly)
        {
            fn present(ty: &Type) -> &Type {
                match ty {
                    Type::Option(inner) => inner,
                    _ => ty,
                }
            }
            if !matches!(present(&lhs_ty), Type::Bool | Type::Enum(_))
                || present(&lhs_ty) != present(&rhs_ty)
                || matches!(present(&lhs_ty),Type::Enum(name) if self.enum_meta.get(name).is_some_and(|m| m.module.starts_with("fini'")))
            {
                return Err(self.err_at(
                    module,
                    line,
                    "Python object identity is not represented by value equality",
                ));
            }
        }

        // A structural comparison of tags cannot implement Python's
        // True == 1 == 1.0, including inside nested JSON lists and dicts.
        if self.python_mode
            && matches!(
                op,
                py::CmpOp::Eq | py::CmpOp::NotEq | py::CmpOp::Is | py::CmpOp::IsNot
            )
            && (self.has_mixed_json_numbers(&lhs_ty) || self.has_mixed_json_numbers(&rhs_ty))
        {
            return Err(VerifyError::new(format!(
                "line {line}: equality across tagged numeric variants is unsupported"
            )));
        }

        match op {
            py::CmpOp::Eq | py::CmpOp::NotEq | py::CmpOp::Is | py::CmpOp::IsNot => {
                fn payload(ty: &Type) -> &Type {
                    if let Type::Option(inner) = ty {
                        inner
                    } else {
                        ty
                    }
                }
                let left = payload(&lhs_ty);
                let right = payload(&rhs_ty);
                // A mapping's seq<T> values can be lists or tuples. A freeze
                // can change that distinction without changing the Dafny value.
                if self.python_mode
                    && matches!((left, right), (Type::Map(_, a), Type::Map(_, b))
                        if matches!(payload(a), Type::Seq(_)) && matches!(payload(b), Type::Seq(_)))
                    && !matches!(&lhs_expr, Expr::MapLit(items) if items.is_empty())
                    && !matches!(&rhs_expr, Expr::MapLit(items) if items.is_empty())
                {
                    return Err(self.err_at(
                        module,
                        line,
                        "mapping equality requires known Python sequence classes",
                    ));
                }
                if self.python_mode
                    && matches!(left, Type::Seq(_) | Type::Tuple(_))
                    && matches!(right, Type::Seq(_) | Type::Tuple(_))
                    && (matches!(left, Type::Seq(_)) || matches!(right, Type::Seq(_)))
                {
                    self.check_sequence_equality(
                        module,
                        env,
                        (lhs_ast, &lhs_expr, left),
                        (rhs_ast, &rhs_expr, right),
                        line,
                    )?;
                    if let (Type::Tuple(_), Type::Seq(_)) | (Type::Seq(_), Type::Tuple(_)) =
                        (&lhs_ty, &rhs_ty)
                    {
                        let (fixed, seq) = if matches!(lhs_ty, Type::Tuple(_)) {
                            ((&lhs_expr, &lhs_ty), (&rhs_expr, &rhs_ty))
                        } else {
                            ((&rhs_expr, &rhs_ty), (&lhs_expr, &lhs_ty))
                        };
                        let tuple = self.coerce_expr(fixed.0.clone(), fixed.1, seq.1, line)?;
                        return Ok(Expr::BinOp {
                            op: if op == py::CmpOp::Eq {
                                BinOp::Eq
                            } else {
                                BinOp::Ne
                            },
                            left: Box::new(tuple),
                            right: Box::new(seq.0.clone()),
                        });
                    }
                }
                let ir_op = match op {
                    py::CmpOp::Eq | py::CmpOp::Is => BinOp::Eq,
                    py::CmpOp::NotEq | py::CmpOp::IsNot => BinOp::Ne,
                    _ => unreachable!(),
                };
                // Lift `Option<T> == T` -> `Option<T> == Some(T)`, `int == real` -> `(int as real) == real`,
                // `StrEnum == str` -> `EnumName_value(e) == str`, and `IntEnum == int` -> `EnumName_value(e) == int`.
                // Plain `Enum` NEVER equals `str` or `int` in Python.
                if let (Type::Option(inner), Type::Str) = (&lhs_ty, &rhs_ty)
                    && let Type::Enum(enum_name) = inner.as_ref()
                {
                    if !self.is_str_enum(enum_name) {
                        return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                    }
                    let e_val = Expr::EnumValue {
                        enum_name: enum_name.clone(),
                        expr: Box::new(Expr::OptionValue(Box::new(lhs_expr.clone()))),
                    };
                    return Ok(if ir_op == BinOp::Eq {
                        Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(Expr::OptionIsSome(Box::new(lhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Eq,
                                left: Box::new(e_val),
                                right: Box::new(rhs_expr),
                            }),
                        }
                    } else {
                        Expr::BinOp {
                            op: BinOp::Or,
                            left: Box::new(Expr::OptionIsNone(Box::new(lhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Ne,
                                left: Box::new(e_val),
                                right: Box::new(rhs_expr),
                            }),
                        }
                    });
                }
                if let (Type::Str, Type::Option(inner)) = (&lhs_ty, &rhs_ty)
                    && let Type::Enum(enum_name) = inner.as_ref()
                {
                    if !self.is_str_enum(enum_name) {
                        return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                    }
                    let e_val = Expr::EnumValue {
                        enum_name: enum_name.clone(),
                        expr: Box::new(Expr::OptionValue(Box::new(rhs_expr.clone()))),
                    };
                    return Ok(if ir_op == BinOp::Eq {
                        Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(Expr::OptionIsSome(Box::new(rhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Eq,
                                left: Box::new(lhs_expr),
                                right: Box::new(e_val),
                            }),
                        }
                    } else {
                        Expr::BinOp {
                            op: BinOp::Or,
                            left: Box::new(Expr::OptionIsNone(Box::new(rhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Ne,
                                left: Box::new(lhs_expr),
                                right: Box::new(e_val),
                            }),
                        }
                    });
                }
                if let (Type::Option(inner), Type::Int) = (&lhs_ty, &rhs_ty)
                    && let Type::Enum(enum_name) = inner.as_ref()
                {
                    if !self.is_int_enum(enum_name) {
                        return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                    }
                    let e_val = Expr::EnumValue {
                        enum_name: enum_name.clone(),
                        expr: Box::new(Expr::OptionValue(Box::new(lhs_expr.clone()))),
                    };
                    return Ok(if ir_op == BinOp::Eq {
                        Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(Expr::OptionIsSome(Box::new(lhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Eq,
                                left: Box::new(e_val),
                                right: Box::new(rhs_expr),
                            }),
                        }
                    } else {
                        Expr::BinOp {
                            op: BinOp::Or,
                            left: Box::new(Expr::OptionIsNone(Box::new(lhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Ne,
                                left: Box::new(e_val),
                                right: Box::new(rhs_expr),
                            }),
                        }
                    });
                }
                if let (Type::Int, Type::Option(inner)) = (&lhs_ty, &rhs_ty)
                    && let Type::Enum(enum_name) = inner.as_ref()
                {
                    if !self.is_int_enum(enum_name) {
                        return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                    }
                    let e_val = Expr::EnumValue {
                        enum_name: enum_name.clone(),
                        expr: Box::new(Expr::OptionValue(Box::new(rhs_expr.clone()))),
                    };
                    return Ok(if ir_op == BinOp::Eq {
                        Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(Expr::OptionIsSome(Box::new(rhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Eq,
                                left: Box::new(lhs_expr),
                                right: Box::new(e_val),
                            }),
                        }
                    } else {
                        Expr::BinOp {
                            op: BinOp::Or,
                            left: Box::new(Expr::OptionIsNone(Box::new(rhs_expr))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::Ne,
                                left: Box::new(lhs_expr),
                                right: Box::new(e_val),
                            }),
                        }
                    });
                }
                let text_union = |name: &str| {
                    self.python_mode
                        && self.union_indices.get(name).is_some_and(|&i| {
                            self.unions[i]
                                .member_types
                                .iter()
                                .all(|m| matches!(m, Type::Dataclass(_) | Type::Str | Type::Bool))
                        })
                };
                let (l, r) = match (&lhs_ty, &rhs_ty) {
                    (Type::Union(name), Type::Str)
                        if text_union(name) && matches!(op, py::CmpOp::Eq | py::CmpOp::NotEq) =>
                    {
                        (
                            lhs_expr,
                            self.coerce_expr(rhs_expr, &rhs_ty, &lhs_ty, line)?,
                        )
                    }
                    (Type::Str, Type::Union(name))
                        if text_union(name) && matches!(op, py::CmpOp::Eq | py::CmpOp::NotEq) =>
                    {
                        (
                            self.coerce_expr(lhs_expr, &lhs_ty, &rhs_ty, line)?,
                            rhs_expr,
                        )
                    }
                    (Type::Union(_), Type::Dataclass(_))
                        if matches!(op, py::CmpOp::Eq | py::CmpOp::NotEq) =>
                    {
                        (
                            lhs_expr,
                            self.coerce_expr(rhs_expr, &rhs_ty, &lhs_ty, line)?,
                        )
                    }
                    (Type::Dataclass(_), Type::Union(_))
                        if matches!(op, py::CmpOp::Eq | py::CmpOp::NotEq) =>
                    {
                        (
                            self.coerce_expr(lhs_expr, &lhs_ty, &rhs_ty, line)?,
                            rhs_expr,
                        )
                    }
                    (Type::Option(inner), r_ty) if inner.as_ref() == r_ty => {
                        let r_lifted = self.coerce_expr(rhs_expr, r_ty, &lhs_ty, line)?;
                        (lhs_expr, r_lifted)
                    }
                    (l_ty, Type::Option(inner)) if inner.as_ref() == l_ty => {
                        let l_lifted = self.coerce_expr(lhs_expr, l_ty, &rhs_ty, line)?;
                        (l_lifted, rhs_expr)
                    }
                    (Type::Enum(enum_name), Type::Str) => {
                        if !self.is_str_enum(enum_name) {
                            return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                        }
                        (
                            Expr::EnumValue {
                                enum_name: enum_name.clone(),
                                expr: Box::new(lhs_expr),
                            },
                            rhs_expr,
                        )
                    }
                    (Type::Str, Type::Enum(enum_name)) => {
                        if !self.is_str_enum(enum_name) {
                            return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                        }
                        (
                            lhs_expr,
                            Expr::EnumValue {
                                enum_name: enum_name.clone(),
                                expr: Box::new(rhs_expr),
                            },
                        )
                    }
                    (Type::Enum(enum_name), Type::Int) => {
                        if !self.is_int_enum(enum_name) {
                            return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                        }
                        (
                            Expr::EnumValue {
                                enum_name: enum_name.clone(),
                                expr: Box::new(lhs_expr),
                            },
                            rhs_expr,
                        )
                    }
                    (Type::Int, Type::Enum(enum_name)) => {
                        if !self.is_int_enum(enum_name) {
                            return Ok(Expr::BoolLit(ir_op == BinOp::Ne));
                        }
                        (
                            lhs_expr,
                            Expr::EnumValue {
                                enum_name: enum_name.clone(),
                                expr: Box::new(rhs_expr),
                            },
                        )
                    }
                    (Type::Int, Type::Real) => (Expr::IntToReal(Box::new(lhs_expr)), rhs_expr),
                    (Type::Real, Type::Int) => (lhs_expr, Expr::IntToReal(Box::new(rhs_expr))),
                    _ => (lhs_expr, rhs_expr),
                };
                Ok(Expr::BinOp {
                    op: ir_op,
                    left: Box::new(l),
                    right: Box::new(r),
                })
            }
            py::CmpOp::In | py::CmpOp::NotIn => {
                let is_in = op == py::CmpOp::In;
                let ir_op = if is_in { BinOp::In } else { BinOp::NotIn };
                // Support membership tests against tuple literals or homogeneous tuple values.
                let (rhs_expr, rhs_ty) =
                    self.coerce_tuple_to_seq_if_unifiable(rhs_expr, rhs_ty, line)?;
                if let Type::Tuple(ref etys) = rhs_ty {
                    if etys.is_empty() {
                        return Ok(Expr::BoolLit(!is_in));
                    }
                    let mut eqs = Vec::with_capacity(etys.len());
                    for (idx, ety) in etys.iter().enumerate() {
                        let elem = Expr::FieldAccess {
                            target: Box::new(rhs_expr.clone()),
                            field: idx.to_string(),
                        };
                        let (l, r) = match (&lhs_ty, ety) {
                            (Type::Option(inner), r_ty) if inner.as_ref() == r_ty => (
                                lhs_expr.clone(),
                                self.coerce_expr(elem, r_ty, &lhs_ty, line)?,
                            ),
                            (l_ty, Type::Option(inner)) if inner.as_ref() == l_ty => {
                                (self.coerce_expr(lhs_expr.clone(), l_ty, ety, line)?, elem)
                            }
                            _ => (
                                self.coerce_expr(lhs_expr.clone(), &lhs_ty, ety, line)?,
                                elem,
                            ),
                        };
                        eqs.push(Expr::BinOp {
                            op: BinOp::Eq,
                            left: Box::new(l),
                            right: Box::new(r),
                        });
                    }
                    let mut iter = eqs.into_iter();
                    let first = iter.next().unwrap();
                    let disj = iter.fold(first, |a, b| Expr::BinOp {
                        op: BinOp::Or,
                        left: Box::new(a),
                        right: Box::new(b),
                    });
                    return Ok(if is_in {
                        disj
                    } else {
                        Expr::UnaryOp {
                            op: UnaryOp::Not,
                            expr: Box::new(disj),
                        }
                    });
                }
                if rhs_ty == Type::Str {
                    let sub_coerced = self.coerce_expr(lhs_expr, &lhs_ty, &Type::Str, line)?;
                    let pred = Expr::ContainsStr {
                        s: Box::new(rhs_expr),
                        sub: Box::new(sub_coerced),
                    };
                    return Ok(if is_in {
                        pred
                    } else {
                        Expr::UnaryOp {
                            op: UnaryOp::Not,
                            expr: Box::new(pred),
                        }
                    });
                }
                let elem_ty = match &rhs_ty {
                    Type::Set(inner) | Type::Seq(inner) | Type::Map(inner, _) => inner.as_ref(),
                    other => {
                        return Err(VerifyError::new(format!(
                            "line {line}: `in` RHS must be a set, sequence, map, or string, got `{}`",
                            other.dafny_name()
                        )));
                    }
                };
                // Faithfully handle `opt_x in set_of_T` / `opt_x not in set_of_T`:
                // `None in S` is False, `Some(v) in S` is `v in S`.
                if let Type::Option(ref inner) = lhs_ty
                    && inner.as_ref() == elem_ty
                {
                    if is_in {
                        return Ok(Expr::BinOp {
                            op: BinOp::And,
                            left: Box::new(Expr::OptionIsSome(Box::new(lhs_expr.clone()))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::In,
                                left: Box::new(Expr::OptionValue(Box::new(lhs_expr))),
                                right: Box::new(rhs_expr),
                            }),
                        });
                    } else {
                        return Ok(Expr::BinOp {
                            op: BinOp::Or,
                            left: Box::new(Expr::OptionIsNone(Box::new(lhs_expr.clone()))),
                            right: Box::new(Expr::BinOp {
                                op: BinOp::NotIn,
                                left: Box::new(Expr::OptionValue(Box::new(lhs_expr))),
                                right: Box::new(rhs_expr),
                            }),
                        });
                    }
                }
                let lhs_coerced = self.coerce_expr(lhs_expr, &lhs_ty, elem_ty, line)?;
                Ok(Expr::BinOp {
                    op: ir_op,
                    left: Box::new(lhs_coerced),
                    right: Box::new(rhs_expr),
                })
            }
            py::CmpOp::Lt | py::CmpOp::LtE | py::CmpOp::Gt | py::CmpOp::GtE => {
                self.lower_ordered_compare(lhs_expr, &lhs_ty, op, rhs_expr, &rhs_ty, env, line)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_ordered_compare(
        &self,
        lhs_expr: Expr,
        lhs_ty: &Type,
        op: py::CmpOp,
        rhs_expr: Expr,
        rhs_ty: &Type,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        // Lexicographic tuple comparison: `(a1, b1) < (a2, b2)` -> `a1 < a2 || (a1 == a2 && b1 < b2)`
        // Never emit Dafny `(a1, b1) < (a2, b2)` which is a ghost-only rank comparison!
        if let (Type::Tuple(l_tys), Type::Tuple(r_tys)) = (lhs_ty, rhs_ty) {
            if l_tys.len() != r_tys.len() {
                return Err(VerifyError::new(format!(
                    "line {line}: tuple comparison arity mismatch ({} vs {})",
                    l_tys.len(),
                    r_tys.len()
                )));
            }
            if l_tys.is_empty() {
                return Ok(Expr::BoolLit(matches!(op, py::CmpOp::LtE | py::CmpOp::GtE)));
            }
            let mut bindings: Vec<(String, Expr)> = Vec::new();
            let mut next_env = env.clone();
            let extract_elems = |e: Expr,
                                 n: usize,
                                 prefix: &str,
                                 bindings: &mut Vec<(String, Expr)>,
                                 next_env: &mut LocalEnv|
             -> Vec<Expr> {
                match e {
                    Expr::TupleLit(elts) if elts.len() == n => elts
                        .into_iter()
                        .enumerate()
                        .map(|(idx, el)| {
                            if is_cheap_scrutinee(&el)
                                || matches!(
                                    el,
                                    Expr::IntLit(_)
                                        | Expr::RealLit(_)
                                        | Expr::BoolLit(_)
                                        | Expr::StrLit(_)
                                )
                            {
                                el
                            } else {
                                let tmp =
                                    self.fresh_local_name(next_env, &format!("{prefix}{idx}"));
                                next_env.vars.insert(tmp.clone(), (tmp.clone(), Type::Int));
                                bindings.push((tmp.clone(), el));
                                Expr::Var(tmp)
                            }
                        })
                        .collect(),
                    other => {
                        let base = if is_cheap_scrutinee(&other) {
                            other
                        } else {
                            let tmp = self.fresh_local_name(next_env, prefix);
                            next_env.vars.insert(tmp.clone(), (tmp.clone(), Type::Int));
                            bindings.push((tmp.clone(), other));
                            Expr::Var(tmp)
                        };
                        (0..n)
                            .map(|idx| Expr::TupleIndex {
                                target: Box::new(base.clone()),
                                index: idx,
                            })
                            .collect()
                    }
                }
            };
            let l_elts = extract_elems(lhs_expr, l_tys.len(), "ltup", &mut bindings, &mut next_env);
            let r_elts = extract_elems(rhs_expr, r_tys.len(), "rtup", &mut bindings, &mut next_env);
            let strict_op = match op {
                py::CmpOp::Lt | py::CmpOp::LtE => py::CmpOp::Lt,
                py::CmpOp::Gt | py::CmpOp::GtE => py::CmpOp::Gt,
                _ => unreachable!(),
            };
            let n = l_tys.len();
            let mut acc = self.lower_ordered_compare(
                l_elts[n - 1].clone(),
                &l_tys[n - 1],
                op,
                r_elts[n - 1].clone(),
                &r_tys[n - 1],
                &next_env,
                line,
            )?;
            for k in (0..n - 1).rev() {
                let strict_k = self.lower_ordered_compare(
                    l_elts[k].clone(),
                    &l_tys[k],
                    strict_op,
                    r_elts[k].clone(),
                    &r_tys[k],
                    &next_env,
                    line,
                )?;
                let (eq_l, eq_r) = match (&l_tys[k], &r_tys[k]) {
                    (Type::Int, Type::Real) => (
                        Expr::IntToReal(Box::new(l_elts[k].clone())),
                        r_elts[k].clone(),
                    ),
                    (Type::Real, Type::Int) => (
                        l_elts[k].clone(),
                        Expr::IntToReal(Box::new(r_elts[k].clone())),
                    ),
                    _ => (l_elts[k].clone(), r_elts[k].clone()),
                };
                let eq_k = Expr::BinOp {
                    op: BinOp::Eq,
                    left: Box::new(eq_l),
                    right: Box::new(eq_r),
                };
                acc = Expr::BinOp {
                    op: BinOp::Or,
                    left: Box::new(strict_k),
                    right: Box::new(Expr::BinOp {
                        op: BinOp::And,
                        left: Box::new(eq_k),
                        right: Box::new(acc),
                    }),
                };
            }
            for (var, val) in bindings.into_iter().rev() {
                acc = Expr::Let {
                    var,
                    val: Box::new(val),
                    body: Box::new(acc),
                };
            }
            return Ok(acc);
        }

        // UUID total-order comparison via `UuidLt`
        if *lhs_ty == Type::Uuid && *rhs_ty == Type::Uuid {
            return Ok(match op {
                py::CmpOp::Lt => Expr::UuidLt(Box::new(lhs_expr), Box::new(rhs_expr)),
                py::CmpOp::Gt => Expr::UuidLt(Box::new(rhs_expr), Box::new(lhs_expr)),
                py::CmpOp::LtE => Expr::UnaryOp {
                    op: UnaryOp::Not,
                    expr: Box::new(Expr::UuidLt(Box::new(rhs_expr), Box::new(lhs_expr))),
                },
                py::CmpOp::GtE => Expr::UnaryOp {
                    op: UnaryOp::Not,
                    expr: Box::new(Expr::UuidLt(Box::new(lhs_expr), Box::new(rhs_expr))),
                },
                _ => unreachable!(),
            });
        }

        // Lexicographic string comparison via `StrLt` (in Dafny `<` on `string` is proper prefix!)
        if *lhs_ty == Type::Str && *rhs_ty == Type::Str {
            return Ok(match op {
                py::CmpOp::Lt => Expr::StrLt(Box::new(lhs_expr), Box::new(rhs_expr)),
                py::CmpOp::Gt => Expr::StrLt(Box::new(rhs_expr), Box::new(lhs_expr)),
                py::CmpOp::LtE => Expr::BinOp {
                    op: BinOp::Or,
                    left: Box::new(Expr::BinOp {
                        op: BinOp::Eq,
                        left: Box::new(lhs_expr.clone()),
                        right: Box::new(rhs_expr.clone()),
                    }),
                    right: Box::new(Expr::StrLt(Box::new(lhs_expr), Box::new(rhs_expr))),
                },
                py::CmpOp::GtE => Expr::BinOp {
                    op: BinOp::Or,
                    left: Box::new(Expr::BinOp {
                        op: BinOp::Eq,
                        left: Box::new(lhs_expr.clone()),
                        right: Box::new(rhs_expr.clone()),
                    }),
                    right: Box::new(Expr::StrLt(Box::new(rhs_expr), Box::new(lhs_expr))),
                },
                _ => unreachable!(),
            });
        }

        let ir_op = match op {
            py::CmpOp::Lt => BinOp::Lt,
            py::CmpOp::LtE => BinOp::Le,
            py::CmpOp::Gt => BinOp::Gt,
            py::CmpOp::GtE => BinOp::Ge,
            _ => unreachable!(),
        };
        let (l, r) = match (lhs_ty, rhs_ty) {
            (Type::Int, Type::Real) => (Expr::IntToReal(Box::new(lhs_expr)), rhs_expr),
            (Type::Real, Type::Int) => (lhs_expr, Expr::IntToReal(Box::new(rhs_expr))),
            _ => (lhs_expr, rhs_expr),
        };
        Ok(Expr::BinOp {
            op: ir_op,
            left: Box::new(l),
            right: Box::new(r),
        })
    }

    pub(super) fn lower_un_narrowed_if_option(
        &mut self,
        module: &str,
        expr: &py::Expr,
        env: &LocalEnv,
    ) -> Result<(Expr, Type), VerifyError> {
        if let py::Expr::Name(n) = expr
            && let Some((dafny_name, ty)) = env.vars.get(n.id.as_str())
        {
            return Ok((Expr::Var(dafny_name.clone()), ty.clone()));
        }
        if let Some(path) = expr_path(expr)
            && env.narrowed_some.contains(&path)
        {
            let mut un_env = env.clone();
            un_env.narrowed_some.remove(&path);
            return self.lower_expr(module, expr, &un_env, None);
        }
        self.lower_expr(module, expr, env, None)
    }

    pub(super) fn lower_bin_op(
        &mut self,
        module: &str,
        b: &py::ExprBinOp,
        env: &LocalEnv,
        expected_ty: Option<&Type>,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let (lhs, lhs_ty) = self.lower_expr(module, &b.left, env, expected_ty)?;
        // Handle `Date +/- timedelta(...)` cleanly (Date is in days).
        if lhs_ty == Type::Date
            && matches!(b.op, py::Operator::Add | py::Operator::Sub)
            && let Some(td_expr) =
                self.try_lower_timedelta_for(module, &b.right, &lhs_ty, env, line)?
        {
            return Ok((
                Expr::BinOp {
                    op: arith_binop(b.op),
                    left: Box::new(lhs),
                    right: Box::new(td_expr),
                },
                lhs_ty,
            ));
        }
        let (rhs, rhs_ty) = self.lower_expr(module, &b.right, env, None)?;

        if self.python_mode && (lhs_ty == Type::DateTime || rhs_ty == Type::DateTime) {
            self.datetime_operation = Some(self.loc_at(module, line));
        }
        match (&lhs_ty, &rhs_ty, b.op) {
            (
                Type::Int | Type::Bool,
                Type::Int | Type::Bool,
                py::Operator::Add | py::Operator::Sub | py::Operator::Mult,
            ) if self.python_mode && (lhs_ty == Type::Bool || rhs_ty == Type::Bool) => {
                let numeric = |value, ty| {
                    if ty == Type::Bool {
                        Expr::If {
                            cond: Box::new(value),
                            then_br: Box::new(Expr::IntLit(1)),
                            else_br: Box::new(Expr::IntLit(0)),
                        }
                    } else {
                        value
                    }
                };
                Ok((
                    Expr::BinOp {
                        op: arith_binop(b.op),
                        left: Box::new(numeric(lhs, lhs_ty)),
                        right: Box::new(numeric(rhs, rhs_ty)),
                    },
                    Type::Int,
                ))
            }
            (Type::Set(_), _, py::Operator::Sub) => Ok((
                Expr::BinOp {
                    op: BinOp::SetDiff,
                    left: Box::new(lhs),
                    right: Box::new(self.coerce_expr(rhs, &rhs_ty, &lhs_ty, line)?),
                },
                lhs_ty,
            )),
            (Type::Set(_), _, py::Operator::BitOr) => Ok((
                Expr::BinOp {
                    op: BinOp::SetUnion,
                    left: Box::new(lhs),
                    right: Box::new(self.coerce_expr(rhs, &rhs_ty, &lhs_ty, line)?),
                },
                lhs_ty,
            )),
            (Type::Map(_, _), _, py::Operator::BitOr) => Ok((
                Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(lhs),
                    right: Box::new(self.coerce_expr(rhs, &rhs_ty, &lhs_ty, line)?),
                },
                lhs_ty,
            )),
            (Type::Set(_), _, py::Operator::BitAnd) => Ok((
                Expr::BinOp {
                    op: BinOp::SetInter,
                    left: Box::new(lhs),
                    right: Box::new(self.coerce_expr(rhs, &rhs_ty, &lhs_ty, line)?),
                },
                lhs_ty,
            )),
            (Type::Int, Type::Int, py::Operator::Pow) => Ok((
                Expr::PowInt {
                    base: Box::new(lhs),
                    exp: Box::new(rhs),
                },
                Type::Int,
            )),
            // Python remainder has the divisor's sign, unlike Dafny's %.
            (Type::Int, Type::Int, py::Operator::Mod) => Ok((
                Expr::BinOp {
                    op: BinOp::Sub,
                    left: Box::new(lhs.clone()),
                    right: Box::new(Expr::BinOp {
                        op: BinOp::Mul,
                        left: Box::new(Expr::FloorDiv {
                            left: Box::new(lhs),
                            right: Box::new(rhs.clone()),
                        }),
                        right: Box::new(rhs),
                    }),
                },
                Type::Int,
            )),
            (Type::Int, Type::Int, py::Operator::FloorDiv)
            | (Type::TimeDelta, Type::TimeDelta, py::Operator::FloorDiv) => Ok((
                Expr::FloorDiv {
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                Type::Int,
            )),
            (Type::Date, Type::Date, py::Operator::Sub) => Ok((
                Expr::TimeDeltaCtor {
                    weeks: None,
                    days: Some(TimeDeltaArg {
                        expr: Box::new(Expr::BinOp {
                            op: BinOp::Sub,
                            left: Box::new(lhs),
                            right: Box::new(rhs),
                        }),
                        is_real: false,
                    }),
                    hours: None,
                    minutes: None,
                    seconds: None,
                    milliseconds: None,
                    microseconds: None,
                },
                Type::TimeDelta,
            )),
            (Type::Date, Type::TimeDelta, py::Operator::Add | py::Operator::Sub) => Ok((
                Expr::BinOp {
                    op: arith_binop(b.op),
                    left: Box::new(lhs),
                    right: Box::new(Expr::TimeDeltaDays(Box::new(rhs))),
                },
                Type::Date,
            )),
            (Type::TimeDelta, Type::Date, py::Operator::Add) => Ok((
                Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(Expr::TimeDeltaDays(Box::new(lhs))),
                    right: Box::new(rhs),
                },
                Type::Date,
            )),
            (Type::DateTime, Type::DateTime, py::Operator::Sub) => Ok((
                Expr::BinOp {
                    op: BinOp::Sub,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                Type::TimeDelta,
            )),
            (Type::DateTime, Type::TimeDelta, py::Operator::Add | py::Operator::Sub) => Ok((
                Expr::BinOp {
                    op: arith_binop(b.op),
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                Type::DateTime,
            )),
            (Type::TimeDelta, Type::DateTime, py::Operator::Add) => Ok((
                Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                Type::DateTime,
            )),
            (Type::TimeDelta, Type::TimeDelta, py::Operator::Add | py::Operator::Sub) => Ok((
                Expr::BinOp {
                    op: arith_binop(b.op),
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                Type::TimeDelta,
            )),
            (Type::TimeDelta, Type::Int, py::Operator::Mult)
            | (Type::Int, Type::TimeDelta, py::Operator::Mult) => Ok((
                Expr::BinOp {
                    op: BinOp::Mul,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                Type::TimeDelta,
            )),
            (Type::TimeDelta, Type::Real, py::Operator::Mult) => Ok((
                Expr::IntFromReal(Box::new(Expr::BinOp {
                    op: BinOp::Mul,
                    left: Box::new(Expr::IntToReal(Box::new(lhs))),
                    right: Box::new(rhs),
                })),
                Type::TimeDelta,
            )),
            (Type::Real, Type::TimeDelta, py::Operator::Mult) => Ok((
                Expr::IntFromReal(Box::new(Expr::BinOp {
                    op: BinOp::Mul,
                    left: Box::new(lhs),
                    right: Box::new(Expr::IntToReal(Box::new(rhs))),
                })),
                Type::TimeDelta,
            )),
            (Type::Int | Type::Real, Type::Int | Type::Real, py::Operator::Div) => {
                let l = if lhs_ty == Type::Int {
                    Expr::IntToReal(Box::new(lhs))
                } else {
                    lhs
                };
                let r = if rhs_ty == Type::Int {
                    Expr::IntToReal(Box::new(rhs))
                } else {
                    rhs
                };
                Ok((
                    Expr::BinOp {
                        op: BinOp::Div,
                        left: Box::new(l),
                        right: Box::new(r),
                    },
                    Type::Real,
                ))
            }
            (Type::Int, Type::Real, py::Operator::Add | py::Operator::Sub | py::Operator::Mult) => {
                let op = arith_binop(b.op);
                Ok((
                    Expr::BinOp {
                        op,
                        left: Box::new(Expr::IntToReal(Box::new(lhs))),
                        right: Box::new(rhs),
                    },
                    Type::Real,
                ))
            }
            (Type::Real, Type::Int, py::Operator::Add | py::Operator::Sub | py::Operator::Mult) => {
                let op = arith_binop(b.op);
                Ok((
                    Expr::BinOp {
                        op,
                        left: Box::new(lhs),
                        right: Box::new(Expr::IntToReal(Box::new(rhs))),
                    },
                    Type::Real,
                ))
            }
            (_, _, py::Operator::Add) => Ok((
                Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                lhs_ty,
            )),
            (_, _, py::Operator::Sub) => Ok((
                Expr::BinOp {
                    op: BinOp::Sub,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                lhs_ty,
            )),
            (_, _, py::Operator::Mult) => Ok((
                Expr::BinOp {
                    op: BinOp::Mul,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                lhs_ty,
            )),
            _ => Err(self.err_node(
                module,
                b.range(),
                format!(
                    "unsupported binary operator on `{}` and `{}`",
                    lhs_ty.dafny_name(),
                    rhs_ty.dafny_name()
                ),
            )),
        }
    }

    // In the UTC timestamp model, both arms preserve the timestamp. Only
    // eliminate a presence test when both operate on the tested local and
    // the timezone binding is the actual datetime.UTC import.
    fn normalized_timestamp<'a>(
        &self,
        module: &str,
        branch: &'a py::ExprIf,
        env: &LocalEnv,
    ) -> Option<&'a py::Expr> {
        let py::Expr::Compare(test) = branch.test.as_ref() else {
            return None;
        };
        let [py::Expr::Attribute(attr), py::Expr::NoneLiteral(_)] = test.operands.as_ref() else {
            return None;
        };
        let subject = attr.value.as_name_expr()?.id.as_str();
        if attr.attr.as_str() != "tzinfo" || !env.vars.contains_key(subject) {
            return None;
        }
        let (naive, aware) = match test.ops.as_ref() {
            [py::CmpOp::Is] => (branch.body.as_ref(), branch.orelse.as_ref()),
            [py::CmpOp::IsNot] => (branch.orelse.as_ref(), branch.body.as_ref()),
            _ => return None,
        };
        let pm = self.loader.get(module);
        let utc = |arg: &py::Expr| {
            let root = match arg {
                py::Expr::Name(n) => n,
                py::Expr::Attribute(a) if let Some(n) = a.value.as_name_expr() => n,
                _ => return false,
            };
            pm.require_unique(root.id.as_str()).is_ok()
                && pm.imported_call(arg, env, "datetime", "UTC")
        };
        let same = |expr: &py::Expr| {
            expr.as_name_expr()
                .is_some_and(|n| n.id.as_str() == subject)
        };
        let method = |c: &py::ExprCall, name: &str| matches!(c.func.as_ref(), py::Expr::Attribute(a) if a.attr.as_str() == name && same(&a.value));
        (matches!(naive, py::Expr::Call(c) if method(c, "replace") && c.arguments.args.is_empty()
            && matches!(c.arguments.keywords.as_slice(), [kw] if kw.arg.as_deref() == Some("tzinfo") && utc(&kw.value)))
            && (same(aware)
                || matches!(aware, py::Expr::Call(c) if method(c, "astimezone")
            && c.arguments.keywords.is_empty() && matches!(c.arguments.args.as_slice(), [zone] if utc(zone))))).then_some(attr.value.as_ref())
    }

    pub(super) fn lower_if_expr(
        &mut self,
        module: &str,
        if_exp: &py::ExprIf,
        env: &LocalEnv,
        expected_ty: Option<&Type>,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode
            && let Some(local) = self.normalized_timestamp(module, if_exp, env)
            && let (value, Type::DateTime) = self.lower_expr(module, local, env, None)?
        {
            // A later presence check would observe the normalization.
            self.datetime_operation = Some(self.loc_at(module, line));
            return Ok((value, Type::DateTime));
        }
        if !self.python_mode && is_tzinfo_none_check(&if_exp.test) {
            let (then_e, then_ty) = self.lower_expr(module, &if_exp.body, env, expected_ty)?;
            let (else_e, else_ty) = self.lower_expr(module, &if_exp.orelse, env, expected_ty)?;
            if then_e == else_e && then_ty == else_ty {
                return Ok((then_e, then_ty));
            }
        }

        let branch = |this: &mut Self, arm: &py::Expr, local: &LocalEnv| {
            if this.python_mode && env.bound_arguments == Some(if_exp.range()) {
                // A failed call must not become Some(Err(...)) when the
                // other arm is None. Check it inside the selected arm.
                if matches!(expected_ty, Some(Type::Option(_))) {
                    this.lower_bound_value(module, arm, local, expected_ty, None)
                } else {
                    this.lower_bound_expression(module, arm, local, expected_ty)
                }
            } else {
                this.lower_expr(module, arm, local, expected_ty)
            }
        };
        let cond = self.lower_as_bool(module, &if_exp.test, env)?;
        if self.python_mode
            && let Some(value) = specialize::known_bool(&cond)
        {
            return branch(self, if value { &if_exp.body } else { &if_exp.orelse }, env);
        }
        let mut then_env = env.with_narrowed(&extract_positive_some(&if_exp.test));
        self.apply_isinstance_narrowing(module, &if_exp.test, env, &mut then_env)?;
        let mut else_env = env.with_narrowed(&extract_negative_some(&if_exp.test));
        self.apply_negative_isinstance_narrowing(module, &if_exp.test, env, &mut else_env)?;
        let (then_e, then_ty) = branch(self, &if_exp.body, &then_env)?;
        let (else_e, else_ty) = branch(self, &if_exp.orelse, &else_env)?;

        let is_empty_seq_or_set =
            |e: &Expr| matches!(e, Expr::SeqLit(v) | Expr::SetLit(v) if v.is_empty());
        let is_empty_map = |e: &Expr| matches!(e, Expr::MapLit(v) if v.is_empty());

        let result_ty = match (&then_ty, &else_ty) {
            (a, b) if a == b => a.clone(),
            (Type::NoneOnly, Type::Option(inner)) | (Type::Option(inner), Type::NoneOnly) => {
                Type::Option(inner.clone())
            }
            (Type::NoneOnly, other) | (other, Type::NoneOnly) => {
                Type::Option(Box::new(other.clone()))
            }
            (Type::Option(inner), other) | (other, Type::Option(inner))
                if inner.as_ref() == other =>
            {
                Type::Option(inner.clone())
            }
            (Type::Result(ok, err), other) | (other, Type::Result(ok, err))
                if ok.as_ref() == other =>
            {
                Type::Result(ok.clone(), err.clone())
            }
            (Type::Int, Type::Real) | (Type::Real, Type::Int) => Type::Real,
            (_, Type::Set(_) | Type::Seq(_)) if is_empty_seq_or_set(&then_e) => else_ty.clone(),
            (Type::Set(_) | Type::Seq(_), _) if is_empty_seq_or_set(&else_e) => then_ty.clone(),
            (_, Type::Map(_, _)) if is_empty_map(&then_e) => else_ty.clone(),
            (Type::Map(_, _), _) if is_empty_map(&else_e) => then_ty.clone(),
            (Type::Dataclass(_), Type::Dataclass(_))
                if self.python_mode && expected_ty.is_none() =>
            {
                self.paired_finilei_options(&then_ty, &else_ty)?
                    .unwrap_or(then_ty.clone())
            }
            _ => expected_ty.cloned().unwrap_or(then_ty.clone()),
        };

        let then_e = self.coerce_expr(then_e, &then_ty, &result_ty, line)?;
        let else_e = self.coerce_expr(else_e, &else_ty, &result_ty, line)?;
        Ok((
            Expr::If {
                cond: Box::new(cond),
                then_br: Box::new(then_e),
                else_br: Box::new(else_e),
            },
            result_ty,
        ))
    }
}
