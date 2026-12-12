//! Comprehensions and generator aggregations (`set`, `dict`, `list`, `next`, `sum`, `any`, `all`).

use super::*;

mod field_names;
mod filters;

pub(super) type LoweredGeneratorClauses = (Expr, Type, String, Option<Expr>, Expr, Type);

enum GeneratorBody<'a> {
    Value,
    Predicate,
    Nested(&'a py::ExprGenerator, bool),
    NestedSet(&'a [py::Comprehension]),
}

// Keep projections as IR until we know which dataclasses merge into
// union constructors. The same rewrite must apply to the body and its spec.
pub(super) enum GeneratorSpec {
    Filter {
        i_name: String,
        k_name: String,
        xs_name: String,
        cond: Expr,
        elt: Expr,
    },
    Find {
        i_name: String,
        j_name: String,
        idx_name: String,
        xs_name: String,
        cond_i: Expr,
        cond_j: Expr,
        elt_i: Expr,
    },
    Dict {
        i_name: String,
        key_q_name: String,
        xs_name: String,
        key: Expr,
        value: Expr,
        cond: Option<Expr>,
    },
}

fn quantified_condition(expr: &Expr) -> bool {
    match expr {
        Expr::Exists { .. } | Expr::Forall { .. } => true,
        Expr::UnaryOp {
            op: UnaryOp::Not,
            expr,
        } => quantified_condition(expr),
        Expr::BinOp {
            op: BinOp::Or | BinOp::And,
            left,
            right,
        } => quantified_condition(left) || quantified_condition(right),
        Expr::Let { body, .. } => quantified_condition(body),
        _ => false,
    }
}

impl GeneratorSpec {
    pub fn render(self, mut rewrite: impl FnMut(&mut Expr)) -> Vec<String> {
        let mut render = |mut e: Expr| {
            rewrite(&mut e);
            format_expr_for_spec(&e)
        };
        match self {
            Self::Filter {
                i_name,
                k_name,
                xs_name,
                cond,
                elt,
            } => {
                let cond_i_str = render(cond);
                let elt_i_str = render(elt);
                vec![
                    format!("|result| <= |{xs_name}|"),
                    format!(
                        "|result| == 0 <==> (forall {i_name} :: 0 <= {i_name} < |{xs_name}| ==> !({cond_i_str}))"
                    ),
                    format!(
                        "forall {k_name} :: 0 <= {k_name} < |result| ==> exists {i_name} :: 0 <= {i_name} < |{xs_name}| && ({cond_i_str}) && {elt_i_str} == result[{k_name}]"
                    ),
                    format!(
                        "forall {i_name} :: 0 <= {i_name} < |{xs_name}| && ({cond_i_str}) ==> {elt_i_str} in result"
                    ),
                ]
            }
            Self::Find {
                i_name,
                j_name,
                idx_name,
                xs_name,
                cond_i,
                cond_j,
                elt_i,
            } => {
                let cond_i = render(cond_i);
                let cond_j = render(cond_j);
                let elt_i = render(elt_i);
                vec![
                    format!(
                        "result.Some? <==> (exists {i_name} :: {idx_name} <= {i_name} < |{xs_name}| && ({cond_i}))"
                    ),
                    format!(
                        "result.Some? ==> exists {i_name} :: {idx_name} <= {i_name} < |{xs_name}| && ({cond_i}) && {elt_i} == result.value && (forall {j_name} :: {idx_name} <= {j_name} < {i_name} ==> !({cond_j}))"
                    ),
                ]
            }
            Self::Dict {
                i_name,
                key_q_name,
                xs_name,
                key,
                value,
                cond,
            } => {
                let k_i_str = render(key);
                let v_i_str = render(value);
                if let Some(c) = cond {
                    let cond_i_str = render(c);
                    vec![
                        format!(
                            "forall {i_name} :: 0 <= {i_name} < |{xs_name}| && ({cond_i_str}) ==> {k_i_str} in result"
                        ),
                        format!(
                            "forall {key_q_name} :: {key_q_name} in result ==> exists {i_name} :: 0 <= {i_name} < |{xs_name}| && ({cond_i_str}) && {k_i_str} == {key_q_name} && result[{key_q_name}] == {v_i_str}"
                        ),
                    ]
                } else {
                    vec![
                        format!(
                            "forall {i_name} :: 0 <= {i_name} < |{xs_name}| ==> {k_i_str} in result"
                        ),
                        format!(
                            "forall {key_q_name} :: {key_q_name} in result ==> exists {i_name} :: 0 <= {i_name} < |{xs_name}| && {k_i_str} == {key_q_name} && result[{key_q_name}] == {v_i_str}"
                        ),
                    ]
                }
            }
        }
    }
}

impl Lowerer {
    // -------------------------------------------------------------------------
    // Comprehensions & generator helpers (set, seq/tuple, next, sum, any, all)
    // -------------------------------------------------------------------------

    pub(super) fn lower_set_comp(
        &mut self,
        module: &str,
        sc: &py::ExprSetComp,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode && sc.generators.len() > 1 {
            return self.nested_set(module, &sc.generators, &sc.elt, env, line);
        }
        if sc.generators.len() != 1 {
            return Err(VerifyError::new(format!(
                "line {line}: multi-generator set comprehensions are not supported"
            )));
        }
        let comp = &sc.generators[0];
        let py::Expr::Name(target_name) = &comp.target else {
            return Err(VerifyError::new(format!(
                "line {line}: set comprehension target must be a simple variable name"
            )));
        };
        let (iter_expr, iter_ty) = self.generator_iterable(module, &comp.iter, env, line)?;
        let elem_ty = match iter_ty {
            Type::Seq(inner) | Type::Set(inner) => *inner,
            other => {
                return Err(VerifyError::new(format!(
                    "line {line}: set comprehension iterable must be a sequence or set, got `{}`",
                    other.dafny_name()
                )));
            }
        };

        let py_var = target_name.id.as_str().to_string();
        let dafny_var = sanitize_ident(&py_var);
        let mut inner_env = env.clone();
        inner_env.insert(py_var, dafny_var.clone(), elem_ty);

        let (cond, bindings) =
            self.comprehension_filters(module, comp, &[&sc.elt], &mut inner_env)?;

        let (elt_expr, elt_ty) = self.lower_expr(module, &sc.elt, &inner_env, None)?;
        let elt_expr = bindings.project(elt_expr);
        if is_cheap_scrutinee(&iter_expr) {
            Ok((
                Expr::SetComp {
                    var: dafny_var,
                    iter: Box::new(iter_expr),
                    cond: cond.map(Box::new),
                    elt: Box::new(elt_expr),
                },
                Type::Set(Box::new(elt_ty)),
            ))
        } else {
            let tmp = self.fresh_local_name(env, "set_src");
            Ok((
                Expr::Let {
                    var: tmp.clone(),
                    val: Box::new(iter_expr),
                    body: Box::new(Expr::SetComp {
                        var: dafny_var,
                        iter: Box::new(Expr::Var(tmp)),
                        cond: cond.map(Box::new),
                        elt: Box::new(elt_expr),
                    }),
                },
                Type::Set(Box::new(elt_ty)),
            ))
        }
    }

    fn nested_set(
        &mut self,
        module: &str,
        generators: &[py::Comprehension],
        element: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        // Only the first iterable runs outside the comprehension scope.
        // Later targets already shadow names in the enclosing function.
        let mut bound = HashSet::new();
        for (i, comp) in generators.iter().enumerate() {
            let targets = match &comp.target {
                py::Expr::Tuple(t) => t.elts.as_slice(),
                other => std::slice::from_ref(other),
            };
            for target in targets.iter().filter_map(py::Expr::as_name_expr) {
                let name = target.id.as_str();
                if bound.insert(name)
                    && generators[..i]
                        .iter()
                        .flat_map(|g| &g.ifs)
                        .chain(generators[1..i + 1].iter().map(|g| &g.iter))
                        .any(|expr| references_name(expr, name))
                {
                    return Err(self.err_at(
                        module,
                        line,
                        format!("unbound comprehension target {name}"),
                    ));
                }
            }
        }
        self.nested_set_level(module, generators, element, env, line)
    }

    // Each generator builds a set in the scope of its enclosing filters.
    // Taking the union loses only order and duplicates, and keeps inner
    // well-definedness obligations guarded by the outer filters.
    fn nested_set_level(
        &mut self,
        module: &str,
        generators: &[py::Comprehension],
        element: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let Some((comp, rest)) = generators.split_first() else {
            return Err(self.err_at(module, line, "missing set generator"));
        };
        let (iter, _, var, cond, elt, ty) = self.generator_scope(
            module,
            comp,
            element,
            env,
            line,
            GeneratorBody::NestedSet(rest),
        )?;
        let source = format!("{var}'source");
        let body = Expr::SetComp {
            var,
            iter: Box::new(Expr::Var(source.clone())),
            cond: cond.map(Box::new),
            elt: Box::new(elt),
        };
        let items = Expr::Let {
            var: source,
            val: Box::new(iter),
            body: Box::new(body),
        };
        if rest.is_empty() {
            fn collection_key(ty: &Type) -> bool {
                match ty {
                    Type::Seq(_) | Type::Set(_) | Type::Map(_, _) => true,
                    Type::Tuple(fields) => fields.iter().any(collection_key),
                    Type::Option(inner) => collection_key(inner),
                    _ => false,
                }
            }
            if collection_key(&ty) {
                return Err(self.err_at(
                    module,
                    line,
                    "cannot prove nested set element is hashable",
                ));
            }
            return Ok((items, Type::Set(Box::new(ty))));
        }
        Ok((
            Expr::Call {
                callee: "Py'FlattenSet".into(),
                args: vec![items],
            },
            ty,
        ))
    }

    // An unordered comprehension can consume a mapping view directly,
    // without choosing an iteration order for each enclosing element.
    fn set_iterable(
        &mut self,
        module: &str,
        iter: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if let py::Expr::Call(call) = iter
            && let py::Expr::Attribute(view) = call.func.as_ref()
            && matches!(view.attr.as_str(), "values" | "items")
            && call.arguments.args.is_empty()
            && call.arguments.keywords.is_empty()
        {
            let (mapping, ty) = self.lower_expr(module, &view.value, env, None)?;
            let Type::Map(key, value) = ty else {
                return Err(self.err_at(module, line, "expected a mapping view"));
            };
            let name = format!("map'{}", iter.range().start().to_usize());
            let k = format!("{name}'key");
            let val = Expr::Index {
                target: Box::new(Expr::Var(name.clone())),
                index: Box::new(Expr::Var(k.clone())),
            };
            let (elt, item_ty) = if view.attr.as_str() == "items" {
                (
                    Expr::TupleLit(vec![Expr::Var(k.clone()), val]),
                    Type::Tuple(vec![*key, *value]),
                )
            } else {
                (val, *value)
            };
            return Ok((
                Expr::Let {
                    var: name.clone(),
                    val: Box::new(mapping),
                    body: Box::new(Expr::SetComp {
                        var: k,
                        iter: Box::new(Expr::MapKeys(Box::new(Expr::Var(name)))),
                        cond: None,
                        elt: Box::new(elt),
                    }),
                },
                Type::Set(Box::new(item_ty)),
            ));
        }
        let (expr, ty) = self.generator_iterable(module, iter, env, line)?;
        match ty {
            Type::Map(k, _) => Ok((Expr::MapKeys(Box::new(expr)), Type::Set(k))),
            _ => Ok((expr, ty)),
        }
    }

    pub(super) fn lower_dict_comp(
        &mut self,
        module: &str,
        dc: &py::ExprDictComp,
        env: &LocalEnv,
        expected_ty: Option<&Type>,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if dc.generators.len() != 1 {
            return Err(VerifyError::new(format!(
                "line {line}: multi-generator dict comprehensions are not supported"
            )));
        }
        let eff_expected = match expected_ty {
            Some(Type::Option(inner)) => Some(inner.as_ref()),
            other => other,
        };
        let (k_exp, v_exp) = match eff_expected {
            Some(Type::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
            _ => (None, None),
        };
        let Some(dc_key) = dc.key.as_deref() else {
            return Err(VerifyError::new(format!(
                "line {line}: dict comprehension missing key expression"
            )));
        };
        let comp = &dc.generators[0];

        // Fast path A: `{k: v_expr for k, v in d.items() [if cond]}` -> native Dafny `map` comprehension.
        if let py::Expr::Call(iter_call) = &comp.iter
            && let py::Expr::Attribute(iter_attr) = iter_call.func.as_ref()
            && iter_attr.attr.as_str() == "items"
            && iter_call.arguments.args.is_empty()
            && iter_call.arguments.keywords.is_empty()
            && let py::Expr::Tuple(target_tup) = &comp.target
            && target_tup.elts.len() == 2
            && let (py::Expr::Name(k_target), py::Expr::Name(v_target)) =
                (&target_tup.elts[0], &target_tup.elts[1])
            && let py::Expr::Name(k_out) = dc_key
            && k_out.id.as_str() == k_target.id.as_str()
            && k_target.id.as_str() != "_"
            // A filtered key can change representation, e.g. PyText(s) to
            // s. The general path lowers the key in the narrowed environment.
            && !(self.python_mode && comp.ifs.iter().any(|test| {
                matches!(test, py::Expr::Call(c)
                    if c.func.as_name_expr().is_some_and(|f| f.id.as_str() == "isinstance")
                    && matches!(c.arguments.args.first(), Some(py::Expr::Name(n)) if n.id == k_target.id))
            }))
        {
            let eager = self.python_mode && env.bound_arguments == Some(dc.range());
            let (raw_map, raw_map_ty) = if eager {
                self.lower_bound_value(module, &iter_attr.value, env, None, None)?
            } else {
                self.lower_expr(module, &iter_attr.value, env, None)?
            };
            let Type::Map(mk_ty, mv_ty) = raw_map_ty else {
                return Err(self.err_at(
                    module,
                    line,
                    format!(
                        "`.items()` requires a mapping, got `{}`",
                        raw_map_ty.dafny_name()
                    ),
                ));
            };
            let (map_binding, map_ref) = if is_cheap_scrutinee(&raw_map) {
                (None, raw_map)
            } else {
                let tmp = self.fresh_local_name(env, "src_map");
                (Some((tmp.clone(), raw_map)), Expr::Var(tmp))
            };
            let k_py = k_target.id.as_str().to_string();
            let k_dafny = sanitize_ident(&k_py);
            let v_py = v_target.id.as_str().to_string();
            let v_dafny = sanitize_ident(&v_py);
            let mut inner_env = env.clone();
            inner_env.insert(k_py, k_dafny.clone(), (*mk_ty).clone());
            if v_py != "_" {
                inner_env.insert(v_py.clone(), v_dafny.clone(), (*mv_ty).clone());
            }
            let (cond, bindings) =
                self.comprehension_filters(module, comp, &[dc_key, &dc.value], &mut inner_env)?;
            let (raw_val, raw_val_ty) = if eager {
                self.lower_bound_value(module, &dc.value, &inner_env, v_exp, None)?
            } else {
                self.lower_expr(module, &dc.value, &inner_env, v_exp)?
            };
            let raw_val = bindings.project(raw_val);
            let (val_expr, val_ty) = if let Some(ev) = v_exp {
                (
                    self.coerce_expr(raw_val, &raw_val_ty, ev, line)?,
                    ev.clone(),
                )
            } else {
                (raw_val, raw_val_ty)
            };
            let map_at_k = Expr::Index {
                target: Box::new(map_ref.clone()),
                index: Box::new(Expr::Var(k_dafny.clone())),
            };
            let cond = cond.map(|c| {
                if v_py != "_" {
                    subst_expr(&c, &v_dafny, &map_at_k)
                } else {
                    c
                }
            });
            let val_expr = if v_py != "_" {
                subst_expr(&val_expr, &v_dafny, &map_at_k)
            } else {
                val_expr
            };
            let map_comp = Expr::MapComp {
                var: k_dafny,
                map: Box::new(map_ref),
                cond: cond.map(Box::new),
                val: Box::new(val_expr),
            };
            let final_expr = match map_binding {
                Some((tmp, val)) => Expr::Let {
                    var: tmp,
                    val: Box::new(val),
                    body: Box::new(map_comp),
                },
                None => map_comp,
            };
            return Ok((final_expr, Type::Map(mk_ty, Box::new(val_ty))));
        }

        // Fast path B: `{k: v_expr for k in d [if cond]}` or `{k: v_expr for k in d.keys() [if cond]}`
        let map_iter_ast: Option<&py::Expr> = if let py::Expr::Call(iter_call) = &comp.iter
            && let py::Expr::Attribute(iter_attr) = iter_call.func.as_ref()
            && iter_attr.attr.as_str() == "keys"
            && iter_call.arguments.args.is_empty()
            && iter_call.arguments.keywords.is_empty()
        {
            Some(&iter_attr.value)
        } else {
            None
        };
        if let py::Expr::Name(k_target) = &comp.target
            && let py::Expr::Name(k_out) = dc_key
            && k_out.id.as_str() == k_target.id.as_str()
            && k_target.id.as_str() != "_"
        {
            let probe_ast = map_iter_ast.unwrap_or(&comp.iter);
            if let Ok((raw_map, Type::Map(mk_ty, _))) =
                self.lower_expr(module, probe_ast, env, None)
            {
                let k_py = k_target.id.as_str().to_string();
                let k_dafny = sanitize_ident(&k_py);
                let mut inner_env = env.clone();
                inner_env.insert(k_py, k_dafny.clone(), (*mk_ty).clone());
                let (cond, bindings) =
                    self.comprehension_filters(module, comp, &[dc_key, &dc.value], &mut inner_env)?;
                let (raw_val, raw_val_ty) =
                    self.lower_expr(module, &dc.value, &inner_env, v_exp)?;
                let raw_val = bindings.project(raw_val);
                let (val_expr, val_ty) = if let Some(ev) = v_exp {
                    (
                        self.coerce_expr(raw_val, &raw_val_ty, ev, line)?,
                        ev.clone(),
                    )
                } else {
                    (raw_val, raw_val_ty)
                };
                return Ok((
                    Expr::MapComp {
                        var: k_dafny,
                        map: Box::new(raw_map),
                        cond: cond.map(Box::new),
                        val: Box::new(val_expr),
                    },
                    Type::Map(mk_ty, Box::new(val_ty)),
                ));
            }
        }

        // General path: sequence / set / map-items dict comprehension lowered to a pure recursive
        // helper `dict_comp_N` preserving exact Python last-write-wins semantics (no bogus
        // injectivity proof obligation on duplicate keys).
        let (iter_expr, elem_ty) = if let py::Expr::Call(iter_call) = &comp.iter
            && let py::Expr::Attribute(iter_attr) = iter_call.func.as_ref()
            && iter_attr.attr.as_str() == "items"
            && iter_call.arguments.args.is_empty()
            && iter_call.arguments.keywords.is_empty()
        {
            let (raw_map, raw_map_ty) = self.lower_expr(module, &iter_attr.value, env, None)?;
            let Type::Map(mk_ty, mv_ty) = raw_map_ty else {
                return Err(self.err_at(
                    module,
                    line,
                    format!(
                        "`.items()` requires a mapping, got `{}`",
                        raw_map_ty.dafny_name()
                    ),
                ));
            };
            let keys_tmp = self.fresh_local_name(env, "map_keys");
            let idx_var = self.fresh_index_name(env);
            let k_at_i = Expr::Index {
                target: Box::new(Expr::Var(keys_tmp.clone())),
                index: Box::new(Expr::Var(idx_var.clone())),
            };
            let pair_seq = Expr::Let {
                var: keys_tmp.clone(),
                val: Box::new(Expr::MapKeysSeq(Box::new(raw_map.clone()))),
                body: Box::new(Expr::SeqMap {
                    idx_var,
                    len: Box::new(Expr::Len(Box::new(Expr::Var(keys_tmp)))),
                    body: Box::new(Expr::TupleLit(vec![
                        k_at_i.clone(),
                        Expr::Index {
                            target: Box::new(raw_map),
                            index: Box::new(k_at_i),
                        },
                    ])),
                }),
            };
            (pair_seq, Type::Tuple(vec![*mk_ty, *mv_ty]))
        } else {
            let (raw_iter, raw_ty) = self.lower_iterable_expr(module, &comp.iter, env, None)?;
            let (coerced_iter, coerced_ty) =
                self.coerce_tuple_to_seq_if_unifiable(raw_iter, raw_ty, line)?;
            match coerced_ty {
                Type::Seq(inner) => (coerced_iter, *inner),
                Type::Set(inner) => (Expr::SetToSeq(Box::new(coerced_iter)), *inner),
                Type::Map(mk, _) => (Expr::MapKeysSeq(Box::new(coerced_iter)), *mk),
                other => {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "dict comprehension iterable must be a sequence, set, or mapping, got `{}`",
                            other.dafny_name()
                        ),
                    ));
                }
            }
        };

        let mut inner_env = env.clone();
        let (loop_var, tuple_bindings): (String, Vec<(String, usize)>) = match &comp.target {
            py::Expr::Name(target_name) => {
                let py_var = target_name.id.as_str().to_string();
                let dv = sanitize_ident(&py_var);
                inner_env.insert(py_var, dv.clone(), elem_ty.clone());
                (dv, Vec::new())
            }
            py::Expr::Tuple(t) => {
                let Type::Tuple(elem_tys) = &elem_ty else {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "tuple unpacking in dict comprehension requires iterable of tuples, got `{}`",
                            elem_ty.dafny_name()
                        ),
                    ));
                };
                if elem_tys.len() != t.elts.len() {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "dict comprehension tuple unpacking arity mismatch: {} targets for {}-tuple",
                            t.elts.len(),
                            elem_tys.len()
                        ),
                    ));
                }
                let pair_var = self.fresh_local_name(env, "item");
                let mut bindings = Vec::with_capacity(t.elts.len());
                for (k, elt) in t.elts.iter().enumerate() {
                    let py::Expr::Name(n) = elt else {
                        return Err(self.err_at(
                            module,
                            line,
                            "nested tuple unpacking in dict comprehension target is not supported",
                        ));
                    };
                    let py_n = n.id.as_str();
                    if py_n != "_" {
                        let dn = sanitize_ident(py_n);
                        inner_env.insert(py_n.to_string(), dn.clone(), elem_tys[k].clone());
                        bindings.push((dn, k));
                    }
                }
                (pair_var, bindings)
            }
            _ => {
                return Err(self.err_node(
                    module,
                    comp.target.range(),
                    "dict comprehension target must be a variable name or tuple of names",
                ));
            }
        };

        let (mut cond, bindings) =
            self.comprehension_filters(module, comp, &[dc_key, &dc.value], &mut inner_env)?;

        let (raw_k, raw_kt) = self.lower_expr(module, dc_key, &inner_env, k_exp)?;
        let (mut k_expr, k_ty) = if let Some(ek) = k_exp {
            (self.coerce_expr(raw_k, &raw_kt, ek, line)?, ek.clone())
        } else {
            (raw_k, raw_kt)
        };
        let (raw_v, raw_vt) = self.lower_expr(module, &dc.value, &inner_env, v_exp)?;
        let (mut v_expr, v_ty) = if let Some(ev) = v_exp {
            (self.coerce_expr(raw_v, &raw_vt, ev, line)?, ev.clone())
        } else {
            (raw_v, raw_vt)
        };

        k_expr = bindings.project(k_expr);
        v_expr = bindings.project(v_expr);
        for (dn, k) in &tuple_bindings {
            let proj = Expr::TupleIndex {
                target: Box::new(Expr::Var(loop_var.clone())),
                index: *k,
            };
            if let Some(c) = cond.take() {
                cond = Some(subst_expr(&c, dn, &proj));
            }
            k_expr = subst_expr(&k_expr, dn, &proj);
            v_expr = subst_expr(&v_expr, dn, &proj);
        }

        // A short literal table can be expanded exactly. This exposes all
        // keys to the caller without depending on recursive unfolding depth.
        // Evaluate the source once and use ordered updates for duplicate keys.
        if self.python_mode
            && cond.is_none()
            && let Some(n) = match &iter_expr {
                Expr::SeqLit(v) => Some(v.len()),
                Expr::Var(id) if !env.has_dafny_name(id) => self.constants.iter().find_map(|c| {
                    if c.name == *id
                        && let Expr::SeqLit(v) = &c.value
                    {
                        Some(v.len())
                    } else {
                        None
                    }
                }),
                _ => None,
            }
            && (1..=8).contains(&n)
        {
            let source = format!("table'{}", dc.range().start().to_usize());
            let mut map = Expr::MapLit(Vec::new());
            for index in 0..n {
                let item = Expr::Index {
                    target: Box::new(Expr::Var(source.clone())),
                    index: Box::new(Expr::IntLit(index as i64)),
                };
                map = Expr::MapUpdate {
                    map: Box::new(map),
                    key: Box::new(subst_expr(&k_expr, &loop_var, &item)),
                    val: Box::new(subst_expr(&v_expr, &loop_var, &item)),
                };
            }
            return Ok((
                Expr::Let {
                    var: source,
                    val: Box::new(iter_expr),
                    body: Box::new(map),
                },
                Type::Map(Box::new(k_ty), Box::new(v_ty)),
            ));
        }

        let cap_exprs: Vec<&Expr> = match &cond {
            Some(c) => vec![c, &k_expr, &v_expr],
            None => vec![&k_expr, &v_expr],
        };
        let (cap_params, cap_args, narrowed_vars, self_param) =
            self.collect_helper_captures(&cap_exprs, &loop_var, env);
        let cond_clean = cond
            .as_ref()
            .map(|c| rewrite_captures(c, &narrowed_vars, self_param.as_deref()));
        let k_clean = rewrite_captures(&k_expr, &narrowed_vars, self_param.as_deref());
        let v_clean = rewrite_captures(&v_expr, &narrowed_vars, self_param.as_deref());

        let mut used_binders = HashSet::new();
        if let Some(ref c) = cond_clean {
            collect_binder_names(c, &mut used_binders);
        }
        collect_binder_names(&k_clean, &mut used_binders);
        collect_binder_names(&v_clean, &mut used_binders);

        let helper_name = self.alloc_helper_name("dict_comp");
        let xs_name = pick_non_colliding_name_avoiding("xs", &cap_params, &loop_var, &used_binders);
        let prev_name =
            pick_non_colliding_name_avoiding("prev", &cap_params, &loop_var, &used_binders);
        let i_name = pick_non_colliding_name_avoiding("i", &cap_params, &loop_var, &used_binders);
        used_binders.insert(i_name.clone());
        let key_q_name =
            pick_non_colliding_name_avoiding("k", &cap_params, &loop_var, &used_binders);

        let mut params = vec![Param {
            name: xs_name.clone(),
            py_name: xs_name.clone(),
            ty: Type::Seq(Box::new(elem_ty)),
            default: None,
        }];
        params.extend(cap_params);
        let ret_ty = Type::Map(Box::new(k_ty), Box::new(v_ty));

        let xs_var = Expr::Var(xs_name.clone());
        let last_idx = Expr::BinOp {
            op: BinOp::Sub,
            left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
            right: Box::new(Expr::IntLit(1)),
        };
        let prefix_slice = Expr::Slice {
            target: Box::new(xs_var.clone()),
            start: None,
            end: Some(Box::new(last_idx.clone())),
        };
        let mut rec_args = vec![prefix_slice];
        for p in &params[1..] {
            rec_args.push(Expr::Var(p.name.clone()));
        }

        let updated_prev = Expr::MapUpdate {
            map: Box::new(Expr::Var(prev_name.clone())),
            key: Box::new(k_clean.clone()),
            val: Box::new(v_clean.clone()),
        };
        let step_expr = match &cond_clean {
            Some(c) => Expr::If {
                cond: Box::new(c.clone()),
                then_br: Box::new(updated_prev),
                else_br: Box::new(Expr::Var(prev_name.clone())),
            },
            None => updated_prev,
        };
        let body = Expr::If {
            cond: Box::new(Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                right: Box::new(Expr::IntLit(0)),
            }),
            then_br: Box::new(Expr::MapLit(Vec::new())),
            else_br: Box::new(Expr::Let {
                var: prev_name.clone(),
                val: Box::new(Expr::Call {
                    callee: helper_name.clone(),
                    args: rec_args,
                }),
                body: Box::new(Expr::Let {
                    var: loop_var.clone(),
                    val: Box::new(Expr::Index {
                        target: Box::new(xs_var.clone()),
                        index: Box::new(last_idx),
                    }),
                    body: Box::new(step_expr),
                }),
            }),
        };

        let xs_i = Expr::Index {
            target: Box::new(xs_var),
            index: Box::new(Expr::Var(i_name.clone())),
        };
        self.generator_specs.insert(
            helper_name.clone(),
            GeneratorSpec::Dict {
                i_name,
                key_q_name,
                xs_name,
                key: subst_expr(&k_clean, &loop_var, &xs_i),
                value: subst_expr(&v_clean, &loop_var, &xs_i),
                cond: cond_clean.map(|c| subst_expr(&c, &loop_var, &xs_i)),
            },
        );
        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: ret_ty.clone(),
            requires: Vec::new(),
            requires_locs: Vec::new(),
            ensures: Vec::new(),
            ensures_locs: Vec::new(),
            decreases: Vec::new(),
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });

        let mut call_args = vec![iter_expr];
        call_args.extend(cap_args);
        Ok((
            Expr::Call {
                callee: helper_name,
                args: call_args,
            },
            ret_ty,
        ))
    }

    pub(super) fn lower_set_comp_from_gen(
        &mut self,
        module: &str,
        gen_expr: &py::ExprGenerator,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode && gen_expr.generators.len() > 1 {
            return self.nested_set(module, &gen_expr.generators, &gen_expr.elt, env, line);
        }
        if gen_expr.generators.len() != 1 {
            return Err(VerifyError::new(format!(
                "line {line}: multi-generator set comprehensions are not supported"
            )));
        }
        let comp = &gen_expr.generators[0];
        let (iter_expr, iter_ty, dafny_var, cond, elt_expr, elt_ty) =
            self.lower_generator_clauses(module, comp, &gen_expr.elt, env, false, line)?;
        if !matches!(iter_ty, Type::Seq(_) | Type::Set(_)) {
            return Err(VerifyError::new(format!(
                "line {line}: set comprehension iterable must be a sequence or set, got `{}`",
                iter_ty.dafny_name()
            )));
        }
        Ok((
            Expr::SetComp {
                var: dafny_var,
                iter: Box::new(iter_expr),
                cond: cond.map(Box::new),
                elt: Box::new(elt_expr),
            },
            Type::Set(Box::new(elt_ty)),
        ))
    }

    pub(super) fn list_items(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        elem: &Type,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        let arg = &call.arguments.args[0];
        if matches!(call.func.as_ref(),py::Expr::Attribute(a) if a.attr.as_str()=="append") {
            let (item, ty) = self.lower_expr(module, arg, env, Some(elem))?;
            return Ok(Expr::SeqLit(vec![self.coerce_expr(item, &ty, elem, line)?]));
        }
        let expected = Type::Seq(Box::new(elem.clone()));
        let (items, ty) = if let py::Expr::Generator(g) = arg {
            // Extending a list while iterating over it is not a snapshot operation.
            if let py::Expr::Attribute(a) = call.func.as_ref()
                && let py::Expr::Name(n) = a.value.as_ref()
                && references_name(arg, n.id.as_str())
            {
                return Err(self.err_at(
                    module,
                    line,
                    "cannot extend a list from its own generator",
                ));
            }
            self.generator_sequence(module, g, env, line)?
        } else {
            self.lower_iterable_expr(module, arg, env, Some(&expected))?
        };
        self.coerce_expr(items, &ty, &expected, line)
    }

    pub(super) fn generator_sequence(
        &mut self,
        module: &str,
        gen_expr: &py::ExprGenerator,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if gen_expr.generators.iter().any(|g| g.is_async) {
            return Err(self.err_at(module, line, "async iteration is unsupported"));
        }
        match gen_expr.generators.as_slice() {
            [comp] => self.lower_seq_comp(module, comp, &gen_expr.elt, env, line),
            [outer, inner] => {
                self.lower_flatten_seq_comp(module, outer, inner, &gen_expr.elt, env, line)
            }
            _ => Err(self.err_at(
                module,
                line,
                "sequence construction supports one or two generators",
            )),
        }
    }

    pub(super) fn lower_flatten_seq_comp(
        &mut self,
        module: &str,
        outer: &py::Comprehension,
        inner: &py::Comprehension,
        elt_ast: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let py::Expr::Name(outer_target) = &outer.target else {
            return Err(VerifyError::new(format!(
                "line {line}: outer generator target must be a simple variable"
            )));
        };
        let (outer_iter_raw, outer_ty_raw) =
            self.lower_iterable_expr(module, &outer.iter, env, None)?;
        let (outer_iter, outer_ty) =
            self.coerce_tuple_to_seq_if_unifiable(outer_iter_raw, outer_ty_raw, line)?;
        let Type::Seq(outer_elem_ty) = outer_ty else {
            return Err(VerifyError::new(format!(
                "line {line}: flattening comprehension requires a sequence outer iterable"
            )));
        };
        let outer_py = outer_target.id.as_str().to_string();
        let outer_dafny = sanitize_ident(&outer_py);
        let mut outer_env = env.clone();
        outer_env.insert(outer_py, outer_dafny.clone(), (*outer_elem_ty).clone());

        let mut outer_cond: Option<Expr> = None;
        for if_clause in &outer.ifs {
            let c = self.lower_as_bool(module, if_clause, &outer_env)?;
            let prev = outer_env.clone();
            outer_env = outer_env.with_narrowed(&extract_positive_some(if_clause));
            self.apply_isinstance_narrowing(module, if_clause, &prev, &mut outer_env)?;
            outer_cond = Some(match outer_cond {
                Some(prev) => Expr::BinOp {
                    op: BinOp::And,
                    left: Box::new(prev),
                    right: Box::new(c),
                },
                None => c,
            });
        }

        // Lower inner comprehension into an expression over `outer_dafny`.
        let (inner_seq_expr, inner_seq_ty) =
            self.lower_seq_comp(module, inner, elt_ast, &outer_env, line)?;
        let Type::Seq(res_elem_ty) = inner_seq_ty else {
            unreachable!()
        };

        let mut capture_exprs: Vec<&Expr> = vec![&inner_seq_expr];
        if let Some(ref oc) = outer_cond {
            capture_exprs.push(oc);
        }
        let (cap_params, cap_args, narrowed_vars, self_param) =
            self.collect_helper_captures(&capture_exprs, &outer_dafny, env);
        let inner_clean = rewrite_captures(&inner_seq_expr, &narrowed_vars, self_param.as_deref());
        let cond_clean = outer_cond
            .as_ref()
            .map(|c| rewrite_captures(c, &narrowed_vars, self_param.as_deref()));

        let helper_name = self.alloc_helper_name("flatten");
        let xs_name = pick_non_colliding_name("xs", &cap_params, &outer_dafny);
        let mut params = vec![Param {
            name: xs_name.clone(),
            py_name: xs_name.clone(),
            ty: Type::Seq(outer_elem_ty),
            default: None,
        }];
        params.extend(cap_params);
        let ret_ty = Type::Seq(res_elem_ty);

        let xs_var = Expr::Var(xs_name.clone());
        let tail_slice = Expr::Slice {
            target: Box::new(xs_var.clone()),
            start: Some(Box::new(Expr::IntLit(1))),
            end: None,
        };
        let mut rec_args = vec![tail_slice];
        for p in &params[1..] {
            rec_args.push(Expr::Var(p.name.clone()));
        }
        let rec_call = Expr::Call {
            callee: helper_name.clone(),
            args: rec_args,
        };
        let head_chunk = match cond_clean {
            Some(c) => Expr::If {
                cond: Box::new(c),
                then_br: Box::new(inner_clean),
                else_br: Box::new(Expr::SeqLit(Vec::new())),
            },
            None => inner_clean,
        };
        let body = Expr::If {
            cond: Box::new(Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                right: Box::new(Expr::IntLit(0)),
            }),
            then_br: Box::new(Expr::SeqLit(Vec::new())),
            else_br: Box::new(Expr::Let {
                var: outer_dafny,
                val: Box::new(Expr::Index {
                    target: Box::new(xs_var),
                    index: Box::new(Expr::IntLit(0)),
                }),
                body: Box::new(Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(head_chunk),
                    right: Box::new(rec_call),
                }),
            }),
        };

        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: ret_ty.clone(),
            requires: Vec::new(),
            requires_locs: Vec::new(),
            ensures: Vec::new(),
            ensures_locs: Vec::new(),
            decreases: Vec::new(),
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });

        let mut call_args = vec![outer_iter];
        call_args.extend(cap_args);
        Ok((
            Expr::Call {
                callee: helper_name,
                args: call_args,
            },
            ret_ty,
        ))
    }

    // Iterating a Python string yields one-character strings. Slicing
    // preserves their Python type, including for non-BMP Unicode scalars.
    fn iterable_values(
        &mut self,
        module: &str,
        iter: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let (raw, ty) = self.lower_iterable_expr(module, iter, env, None)?;
        self.coerce_iterable(raw, ty, env, line)
    }

    pub(super) fn coerce_iterable(
        &self,
        raw: Expr,
        ty: Type,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode && ty == Type::Str {
            let idx_var = self.fresh_local_name(env, "char_index");
            let index = Expr::Var(idx_var.clone());
            let next = Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(index.clone()),
                right: Box::new(Expr::IntLit(1)),
            };
            let chars = Expr::SeqMap {
                idx_var,
                len: Box::new(Expr::Len(Box::new(raw.clone()))),
                body: Box::new(Expr::Slice {
                    target: Box::new(raw),
                    start: Some(Box::new(index)),
                    end: Some(Box::new(next)),
                }),
            };
            return Ok((chars, Type::Seq(Box::new(Type::Str))));
        }
        self.coerce_tuple_to_seq_if_unifiable(raw, ty, line)
    }

    fn generator_iterable(
        &mut self,
        module: &str,
        iter: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let pm = self.loader.get(module);
        if let py::Expr::Call(call) = iter
            && pm.imported_call(&call.func, env, "itertools", "pairwise")
        {
            let [arg] = call.arguments.args.as_ref() else {
                return Err(self.err_at(module, line, "pairwise expects one sequence"));
            };
            if !call.arguments.keywords.is_empty() {
                return Err(self.err_at(module, line, "pairwise expects a positional argument"));
            }
            let (seq, ty) = self.iterable_values(module, arg, env, line)?;
            let Type::Seq(elem) = ty else {
                return Err(self.err_at(module, line, "pairwise requires a sequence"));
            };
            let idx_var = self.fresh_local_name(env, "pair_index");
            let index = Expr::Var(idx_var.clone());
            let next = Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(index.clone()),
                right: Box::new(Expr::IntLit(1)),
            };
            let at = |i| Expr::Index {
                target: Box::new(seq.clone()),
                index: Box::new(i),
            };
            let length = Expr::BinOp {
                op: BinOp::Sub,
                left: Box::new(Expr::Len(Box::new(seq.clone()))),
                right: Box::new(Expr::IntLit(1)),
            };
            let pairs = Expr::SeqMap {
                idx_var,
                len: Box::new(Expr::MaxInt(Box::new(length), Box::new(Expr::IntLit(0)))),
                body: Box::new(Expr::TupleLit(vec![at(index), at(next)])),
            };
            return Ok((
                pairs,
                Type::Seq(Box::new(Type::Tuple(vec![(*elem).clone(), *elem]))),
            ));
        }
        self.iterable_values(module, iter, env, line)
    }

    pub(super) fn lower_generator_clauses(
        &mut self,
        module: &str,
        comp: &py::Comprehension,
        elt_ast: &py::Expr,
        env: &LocalEnv,
        elt_as_bool: bool,
        line: usize,
    ) -> Result<LoweredGeneratorClauses, VerifyError> {
        self.generator_scope(
            module,
            comp,
            elt_ast,
            env,
            line,
            if elt_as_bool {
                GeneratorBody::Predicate
            } else {
                GeneratorBody::Value
            },
        )
    }

    fn generator_scope(
        &mut self,
        module: &str,
        comp: &py::Comprehension,
        elt_ast: &py::Expr,
        env: &LocalEnv,
        line: usize,
        kind: GeneratorBody<'_>,
    ) -> Result<LoweredGeneratorClauses, VerifyError> {
        if comp.is_async {
            return Err(self.err_at(module, line, "async iteration is unsupported"));
        }
        let nested_set = matches!(kind, GeneratorBody::NestedSet(_));
        let (iter_expr, iter_ty) = if nested_set {
            self.set_iterable(module, &comp.iter, env, line)?
        } else {
            self.generator_iterable(module, &comp.iter, env, line)?
        };
        // Quantification over dictionary keys is order independent. Keep
        // sequence generators separate so they cannot inherit set ordering.
        let (iter_expr, iter_ty) = match iter_ty {
            Type::Map(key, _) if self.python_mode && matches!(kind, GeneratorBody::Predicate) => {
                (Expr::MapKeys(Box::new(iter_expr)), Type::Set(key))
            }
            ty => (iter_expr, ty),
        };
        // Distinct Dafny-only identifiers prevent shadowing a previous target,
        // including tuple components and Python's ordinary variable named "_".
        let binder = || format!("item'{}", comp.target.range().start().to_usize());
        let elem_ty = match &iter_ty {
            Type::Seq(inner) | Type::Set(inner) => (**inner).clone(),
            other => {
                return Err(self.err_at(
                    module,
                    line,
                    format!(
                        "comprehension iterable must be a sequence or set, got `{}`",
                        other.dafny_name()
                    ),
                ));
            }
        };

        let mut inner_env = env.clone();
        let (dafny_var, tuple_bindings): (String, Vec<(String, usize)>) = match &comp.target {
            py::Expr::Name(target_name) => {
                let py_var = target_name.id.as_str().to_string();
                let dv = if nested_set {
                    binder()
                } else {
                    sanitize_ident(&py_var)
                };
                inner_env.insert(py_var, dv.clone(), elem_ty);
                (dv, Vec::new())
            }
            py::Expr::Tuple(t) => {
                let Type::Tuple(elem_tys) = &elem_ty else {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "tuple unpacking in comprehension requires iterable of tuples, got `{}`",
                            elem_ty.dafny_name()
                        ),
                    ));
                };
                if elem_tys.len() != t.elts.len() {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "comprehension tuple unpacking arity mismatch: {} targets for {}-tuple",
                            t.elts.len(),
                            elem_tys.len()
                        ),
                    ));
                }
                let pair_var = if nested_set {
                    binder()
                } else {
                    self.fresh_local_name(env, "item")
                };
                let mut bindings = Vec::with_capacity(t.elts.len());
                for (k, elt) in t.elts.iter().enumerate() {
                    let py::Expr::Name(n) = elt else {
                        return Err(self.err_at(
                            module,
                            line,
                            "nested tuple unpacking in comprehension target is not supported",
                        ));
                    };
                    let py_n = n.id.as_str();
                    if nested_set || py_n != "_" {
                        let dn = if nested_set {
                            format!("{pair_var}'{k}")
                        } else {
                            sanitize_ident(py_n)
                        };
                        inner_env.insert(py_n.to_string(), dn.clone(), elem_tys[k].clone());
                        bindings.push((dn, k));
                    }
                }
                (pair_var, bindings)
            }
            _ => {
                return Err(self.err_node(
                    module,
                    comp.target.range(),
                    "generator target must be a variable name or tuple of names",
                ));
            }
        };

        let (mut cond, bindings) =
            self.comprehension_filters(module, comp, &[elt_ast], &mut inner_env)?;

        let (mut elt_expr, elt_ty) = match kind {
            GeneratorBody::Predicate => {
                (self.lower_as_bool(module, elt_ast, &inner_env)?, Type::Bool)
            }
            GeneratorBody::Value | GeneratorBody::NestedSet([]) => {
                self.lower_expr(module, elt_ast, &inner_env, None)?
            }
            GeneratorBody::NestedSet(rest) => {
                self.nested_set_level(module, rest, elt_ast, &inner_env, line)?
            }
            GeneratorBody::Nested(gen_expr, is_any) => {
                let mut nested = gen_expr.clone();
                nested.generators.remove(0);
                self.lower_any_all_call(module, &nested, is_any, &inner_env, line)?
            }
        };

        elt_expr = bindings.project(elt_expr);
        for (dn, k) in &tuple_bindings {
            let proj = Expr::TupleIndex {
                target: Box::new(Expr::Var(dafny_var.clone())),
                index: *k,
            };
            if let Some(c) = cond.take() {
                cond = Some(subst_expr(&c, dn, &proj));
            }
            elt_expr = subst_expr(&elt_expr, dn, &proj);
        }

        Ok((iter_expr, iter_ty, dafny_var, cond, elt_expr, elt_ty))
    }

    /// Collect captured parameters & call-site arguments for a generated helper function.
    pub(super) fn collect_helper_captures(
        &self,
        exprs: &[&Expr],
        bound_var: &str,
        env: &LocalEnv,
    ) -> (Vec<Param>, Vec<Expr>, HashSet<String>, Option<String>) {
        let mut bound = HashSet::new();
        bound.insert(bound_var.to_string());
        for cname in self.const_types.keys() {
            bound.insert(cname.clone());
        }

        let mut free = Vec::new();
        let mut uses_this = false;
        for e in exprs {
            collect_free_vars(e, &bound, &mut free, &mut uses_this);
        }

        let mut params = Vec::new();
        let mut call_args = Vec::new();
        let mut narrowed_vars = HashSet::new();

        let self_param_name = if uses_this && let Some(ref self_ty) = env.current_self {
            let sv = "self_val".to_string();
            params.push(Param {
                name: sv.clone(),
                py_name: "self".to_string(),
                ty: self_ty.clone(),
                default: None,
            });
            call_args.push(Expr::This);
            Some(sv)
        } else {
            None
        };

        for dafny_v in free {
            if let Some((py_name, (_, ty))) = env.vars.iter().find(|(_, (d, _))| d == &dafny_v) {
                if env.narrowed_some.contains(py_name)
                    && let Type::Option(inner) = ty
                {
                    narrowed_vars.insert(dafny_v.clone());
                    params.push(Param {
                        name: dafny_v.clone(),
                        py_name: py_name.clone(),
                        ty: (**inner).clone(),
                        default: None,
                    });
                    call_args.push(Expr::OptionValue(Box::new(Expr::Var(dafny_v))));
                } else {
                    params.push(Param {
                        name: dafny_v.clone(),
                        py_name: py_name.clone(),
                        ty: ty.clone(),
                        default: None,
                    });
                    call_args.push(Expr::Var(dafny_v));
                }
            }
        }

        (params, call_args, narrowed_vars, self_param_name)
    }

    pub(super) fn alloc_helper_name(&mut self, prefix: &str) -> String {
        let idx = self.helper_counter;
        self.helper_counter += 1;
        let base = format!("{prefix}_{}_{idx}", self.current_fn_name);
        if self.used_helper_names.insert(base.clone()) {
            return base;
        }
        let mut n = 1;
        loop {
            let cand = format!("{base}_{n}");
            if self.used_helper_names.insert(cand.clone()) {
                return cand;
            }
            n += 1;
        }
    }

    pub(super) fn fresh_index_name_avoiding(
        &self,
        env: &LocalEnv,
        used_binders: &HashSet<String>,
    ) -> String {
        let mut cand = self.fresh_index_name(env);
        let mut n = 1usize;
        while used_binders.contains(&cand) || env.has_dafny_name(&cand) {
            cand = format!("i_{n}");
            n += 1;
        }
        cand
    }

    pub(super) fn lower_seq_comp(
        &mut self,
        module: &str,
        comp: &py::Comprehension,
        elt_ast: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode
            && let Some(names) = self.field_names(module, comp, elt_ast, env)?
        {
            return Ok((Expr::SeqLit(names), Type::Seq(Box::new(Type::Str))));
        }
        // Direct `zip(a, b, ...)` comprehension lowering without intermediate tuple `iter_seq`:
        // emits `seq(MinInt(|a|, |b|), i requires 0 <= i < MinInt(|a|, |b|) => body[x := a[i], y := b[i]])`.
        if comp.ifs.is_empty()
            && let py::Expr::Call(zip_call) = &comp.iter
            && let py::Expr::Name(fn_n) = zip_call.func.as_ref()
            && fn_n.id.as_str() == "zip"
            && !env.vars.contains_key("zip")
            && zip_call.arguments.args.len() >= 2
            && zip_call
                .arguments
                .keywords
                .iter()
                .all(|k| k.arg.as_deref() == Some("strict"))
            && let py::Expr::Tuple(target_tup) = &comp.target
            && target_tup.elts.len() == zip_call.arguments.args.len()
            && target_tup
                .elts
                .iter()
                .all(|e| matches!(e, py::Expr::Name(_)))
        {
            let mut seq_exprs = Vec::with_capacity(zip_call.arguments.args.len());
            let mut elem_tys = Vec::with_capacity(zip_call.arguments.args.len());
            let mut let_bindings: Vec<(String, Expr)> = Vec::new();
            let mut temp_env = env.clone();
            for (k, arg) in zip_call.arguments.args.iter().enumerate() {
                let (raw_e, raw_ty) = self.lower_expr(module, arg, env, None)?;
                let (iter_e, iter_ty) =
                    self.coerce_tuple_to_seq_if_unifiable(raw_e, raw_ty, line)?;
                let Type::Seq(elem_ty) = iter_ty else {
                    return Err(self.err_at(
                        module,
                        line,
                        format!(
                            "`zip(...)` argument {} must be a sequence, got `{}`",
                            k + 1,
                            iter_ty.dafny_name()
                        ),
                    ));
                };
                let bound_e = if is_cheap_scrutinee(&iter_e) {
                    iter_e
                } else {
                    let tmp = self.fresh_local_name(&temp_env, &format!("zip_seq_{k}"));
                    temp_env.insert(tmp.clone(), tmp.clone(), Type::Seq(elem_ty.clone()));
                    let_bindings.push((tmp.clone(), iter_e));
                    Expr::Var(tmp)
                };
                seq_exprs.push(bound_e);
                elem_tys.push(*elem_ty);
            }
            let mut inner_env = temp_env.clone();
            let mut target_vars: Vec<(String, usize)> = Vec::with_capacity(target_tup.elts.len());
            for (k, elt) in target_tup.elts.iter().enumerate() {
                let py::Expr::Name(n) = elt else {
                    unreachable!()
                };
                let py_n = n.id.as_str();
                if py_n != "_" {
                    let dn = sanitize_ident(py_n);
                    inner_env.insert(py_n.to_string(), dn.clone(), elem_tys[k].clone());
                    target_vars.push((dn, k));
                }
            }
            let (mut elt_expr, elt_ty) = self.lower_expr(module, elt_ast, &inner_env, None)?;
            let mut used_binders = HashSet::new();
            collect_binder_names(&elt_expr, &mut used_binders);
            let idx_var = self.fresh_index_name_avoiding(&inner_env, &used_binders);
            for (dn, k) in &target_vars {
                let elem_at_i = Expr::Index {
                    target: Box::new(seq_exprs[*k].clone()),
                    index: Box::new(Expr::Var(idx_var.clone())),
                };
                elt_expr = subst_expr(&elt_expr, dn, &elem_at_i);
            }
            // Legacy sidecars depend on the exact MinInt term. Python
            // proofs also check the length condition before consuming zip.
            let mut len_expr = Expr::Len(Box::new(seq_exprs[0].clone()));
            for s in &seq_exprs[1..] {
                len_expr =
                    Expr::MinInt(Box::new(len_expr), Box::new(Expr::Len(Box::new(s.clone()))));
            }
            let mut res = Expr::SeqMap {
                idx_var,
                len: Box::new(len_expr),
                body: Box::new(elt_expr),
            };
            if self.python_mode {
                let mode = self.lower_zip_strict_cond(module, zip_call, env)?;
                if let Some(expr) = build_zip_strict_assert(&seq_exprs, mode) {
                    res = Expr::Assert {
                        expr,
                        loc: Some(self.loc_at(module, line)),
                        body: Box::new(res),
                    };
                }
            }
            for (var, val) in let_bindings.into_iter().rev() {
                res = Expr::Let {
                    var,
                    val: Box::new(val),
                    body: Box::new(res),
                };
            }
            return Ok((res, Type::Seq(Box::new(elt_ty))));
        }

        let (iter_expr, iter_ty, loop_var, cond, elt_expr, elt_ty) =
            self.lower_generator_clauses(module, comp, elt_ast, env, false, line)?;
        let Type::Seq(elem_ty) = iter_ty else {
            return Err(VerifyError::new(format!(
                "line {line}: tuple/list comprehension requires a sequence iterable"
            )));
        };

        if self.python_mode && cond.is_none() && matches!(&elt_expr, Expr::Var(v) if v == &loop_var)
        {
            return Ok((iter_expr, Type::Seq(elem_ty)));
        }

        // Pure map without `if` filter -> idiomatic Dafny `seq(|xs|, i requires 0 <= i < |xs| => ...)`.
        if cond.is_none() {
            let mut used_binders = HashSet::new();
            collect_binder_names(&elt_expr, &mut used_binders);
            let idx_var = self.fresh_index_name_avoiding(env, &used_binders);
            if is_cheap_scrutinee(&iter_expr) {
                let elem_at_i = Expr::Index {
                    target: Box::new(iter_expr.clone()),
                    index: Box::new(Expr::Var(idx_var.clone())),
                };
                let body = subst_expr(&elt_expr, &loop_var, &elem_at_i);
                return Ok((
                    Expr::SeqMap {
                        idx_var,
                        len: Box::new(Expr::Len(Box::new(iter_expr))),
                        body: Box::new(body),
                    },
                    Type::Seq(Box::new(elt_ty)),
                ));
            } else {
                let seq_tmp = self.fresh_local_name(env, "iter_seq");
                let elem_at_i = Expr::Index {
                    target: Box::new(Expr::Var(seq_tmp.clone())),
                    index: Box::new(Expr::Var(idx_var.clone())),
                };
                let body = subst_expr(&elt_expr, &loop_var, &elem_at_i);
                return Ok((
                    Expr::Let {
                        var: seq_tmp.clone(),
                        val: Box::new(iter_expr),
                        body: Box::new(Expr::SeqMap {
                            idx_var,
                            len: Box::new(Expr::Len(Box::new(Expr::Var(seq_tmp)))),
                            body: Box::new(body),
                        }),
                    },
                    Type::Seq(Box::new(elt_ty)),
                ));
            }
        }

        // Filtered comprehension -> pure recursive helper `function` with built-in ensures.
        let cond_expr = cond.unwrap();
        let (cap_params, cap_args, narrowed_vars, self_param) =
            self.collect_helper_captures(&[&cond_expr, &elt_expr], &loop_var, env);
        let cond_clean = rewrite_captures(&cond_expr, &narrowed_vars, self_param.as_deref());
        let elt_clean = rewrite_captures(&elt_expr, &narrowed_vars, self_param.as_deref());

        // A quantified predicate repeated inside every quantified postcondition
        // can overwhelm the solver. Prove it separately and let the recursive
        // filter establish its properties for an arbitrary predicate. Keep
        // projections inline when they need facts supplied by the guard.
        let cond_clean = if self.python_mode
            && matches!(&elt_clean, Expr::Var(v) if v == &loop_var)
            && matches!(
                &cond_clean,
                Expr::BinOp {
                    op: BinOp::Or | BinOp::And,
                    ..
                }
            )
            && quantified_condition(&cond_clean)
        {
            let name = self.alloc_helper_name("filter'keep");
            let mut params = vec![Param {
                name: loop_var.clone(),
                py_name: loop_var.clone(),
                ty: (*elem_ty).clone(),
                default: None,
            }];
            params.extend(cap_params.iter().cloned());
            let args = params.iter().map(|p| Expr::Var(p.name.clone())).collect();
            self.helper_functions.push(FunctionDecl {
                name: name.clone(),
                params,
                ret_ty: Type::Bool,
                requires: Vec::new(),
                requires_locs: Vec::new(),
                ensures: Vec::new(),
                ensures_locs: Vec::new(),
                decreases: Vec::new(),
                decreases_locs: Vec::new(),
                assume_pure: false,
                is_method: false,
                is_static: false,
                body: Some(FnBody::Expr(cond_clean)),
                loc: Some(self.loc_at(module, line)),
            });
            Expr::Call { callee: name, args }
        } else {
            cond_clean
        };

        let mut used_binders = HashSet::new();
        collect_binder_names(&cond_clean, &mut used_binders);
        collect_binder_names(&elt_clean, &mut used_binders);

        let helper_name = self.alloc_helper_name("filter");
        let xs_name = pick_non_colliding_name_avoiding("xs", &cap_params, &loop_var, &used_binders);
        let prev_name =
            pick_non_colliding_name_avoiding("prev", &cap_params, &loop_var, &used_binders);
        let i_name = pick_non_colliding_name_avoiding("i", &cap_params, &loop_var, &used_binders);
        used_binders.insert(i_name.clone());
        let k_name = pick_non_colliding_name_avoiding("k", &cap_params, &loop_var, &used_binders);

        let mut params = vec![Param {
            name: xs_name.clone(),
            py_name: xs_name.clone(),
            ty: Type::Seq(elem_ty.clone()),
            default: None,
        }];
        params.extend(cap_params);

        let ret_ty = Type::Seq(Box::new(elt_ty));

        let xs_var = Expr::Var(xs_name.clone());
        let last_idx = Expr::BinOp {
            op: BinOp::Sub,
            left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
            right: Box::new(Expr::IntLit(1)),
        };
        let prefix_slice = Expr::Slice {
            target: Box::new(xs_var.clone()),
            start: None,
            end: Some(Box::new(last_idx.clone())),
        };
        let mut rec_args = vec![prefix_slice];
        for p in &params[1..] {
            rec_args.push(Expr::Var(p.name.clone()));
        }

        let body = Expr::If {
            cond: Box::new(Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                right: Box::new(Expr::IntLit(0)),
            }),
            then_br: Box::new(Expr::SeqLit(Vec::new())),
            else_br: Box::new(Expr::Let {
                var: prev_name.clone(),
                val: Box::new(Expr::Call {
                    callee: helper_name.clone(),
                    args: rec_args,
                }),
                body: Box::new(Expr::Let {
                    var: loop_var.clone(),
                    val: Box::new(Expr::Index {
                        target: Box::new(xs_var.clone()),
                        index: Box::new(last_idx),
                    }),
                    body: Box::new(Expr::If {
                        cond: Box::new(cond_clean.clone()),
                        then_br: Box::new(Expr::BinOp {
                            op: BinOp::Add,
                            left: Box::new(Expr::Var(prev_name.clone())),
                            right: Box::new(Expr::SeqLit(vec![elt_clean.clone()])),
                        }),
                        else_br: Box::new(Expr::Var(prev_name)),
                    }),
                }),
            }),
        };

        // Build clean, fast, warning-free built-in `ensures` clauses.
        let xs_i = Expr::Index {
            target: Box::new(xs_var),
            index: Box::new(Expr::Var(i_name.clone())),
        };
        // A union projection can be direct or wrapped. Its field path is
        // unknown until finalize_unions has seen every standalone use.
        // A string iterator yields single-character strings. Carry that fact
        // through the recursive filter and prove it at every call site.
        let requires = if self.python_mode
            && *elem_ty == Type::Str
            && matches!(&iter_expr, Expr::SeqMap {body, ..}
                if matches!(body.as_ref(), Expr::Slice {start: Some(start), end: Some(end), ..}
                    if matches!(end.as_ref(), Expr::BinOp {op: BinOp::Add,left,right}
                        if left == start && matches!(right.as_ref(), Expr::IntLit(1)))))
        {
            vec![format!(
                "forall {i_name} :: 0 <= {i_name} < |{xs_name}| ==> |{xs_name}[{i_name}]| == 1"
            )]
        } else {
            Vec::new()
        };
        self.generator_specs.insert(
            helper_name.clone(),
            GeneratorSpec::Filter {
                i_name,
                k_name,
                xs_name,
                cond: subst_expr(&cond_clean, &loop_var, &xs_i),
                elt: subst_expr(&elt_clean, &loop_var, &xs_i),
            },
        );
        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: ret_ty.clone(),
            requires,
            requires_locs: Vec::new(),
            ensures: Vec::new(),
            ensures_locs: Vec::new(),
            decreases: Vec::new(),
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });

        let mut call_args = vec![iter_expr];
        call_args.extend(cap_args);
        Ok((
            Expr::Call {
                callee: helper_name,
                args: call_args,
            },
            ret_ty,
        ))
    }

    pub(super) fn coerce_next_default(
        &self,
        value: Expr,
        actual: &Type,
        expected: &Type,
        line: usize,
    ) -> Result<Expr, VerifyError> {
        // Optional lifting turns NoneOnly into a literal. Do not lose the
        // proof obligations of an expression that computes None.
        if self.python_mode && *actual == Type::NoneOnly && !matches!(value, Expr::NoneLit) {
            return Err(VerifyError::new(format!(
                "line {line}: unsupported computed None default for next"
            )));
        }
        self.coerce_expr(value, actual, expected, line)
    }

    pub(super) fn lower_next_call(
        &mut self,
        module: &str,
        gen_expr: &py::ExprGenerator,
        default_ast: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        if self.python_mode {
            self.check_builtin(module, "next", env, line)?;
        }
        if gen_expr.generators.len() != 1 {
            return Err(VerifyError::new(format!(
                "line {line}: multi-generator `next(...)` is not supported"
            )));
        }
        let comp = &gen_expr.generators[0];
        let (iter_expr, iter_ty, loop_var, cond, elt_expr, elt_ty) =
            self.lower_generator_clauses(module, comp, &gen_expr.elt, env, false, line)?;
        let Type::Seq(elem_ty) = iter_ty else {
            return Err(VerifyError::new(format!(
                "line {line}: `next(...)` requires a sequence iterable"
            )));
        };

        let (def_expr, def_ty) = self.lower_expr(module, default_ast, env, None)?;
        let is_none_default = def_ty == Type::NoneOnly;
        let ret_ty = if is_none_default {
            match &elt_ty {
                Type::Option(_) => elt_ty.clone(),
                other => Type::Option(Box::new(other.clone())),
            }
        } else {
            elt_ty.clone()
        };
        let def_coerced = self.coerce_next_default(def_expr, &def_ty, &ret_ty, line)?;
        let elt_coerced = self.coerce_expr(elt_expr.clone(), &elt_ty, &ret_ty, line)?;

        let cond_expr = cond.unwrap_or(Expr::BoolLit(true));
        // Python evaluates the default in the caller, even on an immediate
        // match. A generated name cannot shadow a Python identifier.
        let eager = self.python_mode && !is_none_default;
        let mut captures = vec![&cond_expr, &elt_coerced];
        if !eager {
            captures.push(&def_coerced);
        }
        let (mut cap_params, mut cap_args, narrowed_vars, self_param) =
            self.collect_helper_captures(&captures, &loop_var, env);
        let cond_clean = rewrite_captures(&cond_expr, &narrowed_vars, self_param.as_deref());
        let elt_clean = rewrite_captures(&elt_coerced, &narrowed_vars, self_param.as_deref());
        let raw_elt_clean = rewrite_captures(&elt_expr, &narrowed_vars, self_param.as_deref());
        let fallback = "next'default";
        let def_clean = if eager {
            cap_params.push(Param {
                name: fallback.into(),
                py_name: fallback.into(),
                ty: ret_ty.clone(),
                default: None,
            });
            cap_args.push(def_coerced);
            Expr::Var(fallback.into())
        } else {
            rewrite_captures(&def_coerced, &narrowed_vars, self_param.as_deref())
        };

        let mut used_binders = HashSet::new();
        collect_binder_names(&cond_clean, &mut used_binders);
        collect_binder_names(&elt_clean, &mut used_binders);
        collect_binder_names(&raw_elt_clean, &mut used_binders);
        collect_binder_names(&def_clean, &mut used_binders);

        let helper_name = self.alloc_helper_name("find_first");
        let xs_name = pick_non_colliding_name_avoiding("xs", &cap_params, &loop_var, &used_binders);
        let idx_name =
            pick_non_colliding_name_avoiding("idx", &cap_params, &loop_var, &used_binders);
        let i_name = pick_non_colliding_name_avoiding("i", &cap_params, &loop_var, &used_binders);
        used_binders.insert(i_name.clone());
        let j_name = pick_non_colliding_name_avoiding("j", &cap_params, &loop_var, &used_binders);

        let mut params = vec![
            Param {
                name: xs_name.clone(),
                py_name: xs_name.clone(),
                ty: Type::Seq(elem_ty),
                default: None,
            },
            Param {
                name: idx_name.clone(),
                py_name: idx_name.clone(),
                ty: Type::Int,
                default: None,
            },
        ];
        params.extend(cap_params);

        let xs_var = Expr::Var(xs_name.clone());
        let idx_var = Expr::Var(idx_name.clone());
        let elem_at_idx = Expr::Index {
            target: Box::new(xs_var.clone()),
            index: Box::new(idx_var.clone()),
        };

        let mut rec_args = vec![
            xs_var.clone(),
            Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(idx_var.clone()),
                right: Box::new(Expr::IntLit(1)),
            },
        ];
        for p in &params[2..] {
            rec_args.push(Expr::Var(p.name.clone()));
        }

        let body = Expr::If {
            cond: Box::new(Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(idx_var),
                right: Box::new(Expr::Len(Box::new(xs_var.clone()))),
            }),
            then_br: Box::new(def_clean),
            else_br: Box::new(Expr::Let {
                var: loop_var.clone(),
                val: Box::new(elem_at_idx),
                body: Box::new(Expr::If {
                    cond: Box::new(cond_clean.clone()),
                    then_br: Box::new(elt_clean),
                    else_br: Box::new(Expr::Call {
                        callee: helper_name.clone(),
                        args: rec_args,
                    }),
                }),
            }),
        };

        let requires = vec![format!("0 <= {idx_name} <= |{xs_name}|")];
        let decreases = vec![format!("|{xs_name}| - {idx_name}")];
        let mut ensures = Vec::new();
        // Projected integers (including enumerate indices) come from an
        // actual element or the supplied default. Prove this recursively;
        // the caller knows whether its sequence implies any index bounds.
        if eager
            && ret_ty == Type::Int
            && let Expr::TupleIndex { target, index } = &raw_elt_clean
            && matches!(target.as_ref(), Expr::Var(v) if v == &loop_var)
        {
            ensures.push(format!(
                "result == {fallback} || (exists {i_name} :: {idx_name} <= {i_name} < |{xs_name}| && result == {xs_name}[{i_name}].{index})"
            ));
        }
        if is_none_default && !matches!(elt_ty, Type::Option(_)) {
            let xs_i = Expr::Index {
                target: Box::new(xs_var.clone()),
                index: Box::new(Expr::Var(i_name.clone())),
            };
            let xs_j = Expr::Index {
                target: Box::new(xs_var),
                index: Box::new(Expr::Var(j_name.clone())),
            };
            self.generator_specs.insert(
                helper_name.clone(),
                GeneratorSpec::Find {
                    i_name,
                    j_name,
                    idx_name,
                    xs_name,
                    cond_i: subst_expr(&cond_clean, &loop_var, &xs_i),
                    cond_j: subst_expr(&cond_clean, &loop_var, &xs_j),
                    elt_i: subst_expr(&raw_elt_clean, &loop_var, &xs_i),
                },
            );
        }

        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: ret_ty.clone(),
            requires,
            requires_locs: Vec::new(),
            ensures,
            ensures_locs: Vec::new(),
            decreases,
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });

        let mut call_args = vec![iter_expr, Expr::IntLit(0)];
        call_args.extend(cap_args);
        Ok((
            Expr::Call {
                callee: helper_name,
                args: call_args,
            },
            ret_ty,
        ))
    }

    pub(super) fn lower_sum_call(
        &mut self,
        module: &str,
        arg: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let py::Expr::Generator(gen_expr) = arg else {
            // Also support `sum(seq_of_int)` / `sum(seq_of_real)` / `sum(seq_of_bool)` directly.
            let (seq_expr, seq_ty) = self.lower_iterable_expr(module, arg, env, None)?;
            let Type::Seq(elem_ty) = seq_ty else {
                return Err(VerifyError::new(format!(
                    "line {line}: `sum(...)` expects a generator or sequence"
                )));
            };
            let (zero, ret_ty) = match elem_ty.as_ref() {
                Type::Int | Type::Bool => (Expr::IntLit(0), Type::Int),
                Type::Real => (Expr::RealLit("0.0".into()), Type::Real),
                other => {
                    return Err(VerifyError::new(format!(
                        "line {line}: `sum(...)` requires numeric or bool elements, got `{}`",
                        other.dafny_name()
                    )));
                }
            };
            let key = ((*elem_ty).clone(), String::new());
            let helper_name = if let Some(existing) = self.sum_field_helpers.get(&key) {
                existing.clone()
            } else {
                let name = match elem_ty.as_ref() {
                    Type::Int => "sum_int".to_string(),
                    Type::Bool => "sum_bool".to_string(),
                    _ => "sum_real".to_string(),
                };
                self.used_helper_names.insert(name.clone());
                self.sum_field_helpers.insert(key, name.clone());
                let xs_var = Expr::Var("xs".into());
                let last_idx = Expr::BinOp {
                    op: BinOp::Sub,
                    left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                    right: Box::new(Expr::IntLit(1)),
                };
                let last_elem = Expr::Index {
                    target: Box::new(xs_var.clone()),
                    index: Box::new(last_idx.clone()),
                };
                let last_val = if *elem_ty == Type::Bool {
                    Expr::If {
                        cond: Box::new(last_elem),
                        then_br: Box::new(Expr::IntLit(1)),
                        else_br: Box::new(Expr::IntLit(0)),
                    }
                } else {
                    last_elem
                };
                let body = Expr::If {
                    cond: Box::new(Expr::BinOp {
                        op: BinOp::Eq,
                        left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                        right: Box::new(Expr::IntLit(0)),
                    }),
                    then_br: Box::new(zero),
                    else_br: Box::new(Expr::BinOp {
                        op: BinOp::Add,
                        left: Box::new(Expr::Call {
                            callee: name.clone(),
                            args: vec![Expr::Slice {
                                target: Box::new(xs_var),
                                start: None,
                                end: Some(Box::new(last_idx)),
                            }],
                        }),
                        right: Box::new(last_val),
                    }),
                };
                let sum_ensures = if *elem_ty == Type::Bool {
                    vec!["0 <= result <= |xs|".to_string()]
                } else {
                    Vec::new()
                };
                self.helper_functions.push(FunctionDecl {
                    name: name.clone(),
                    params: vec![Param {
                        name: "xs".into(),
                        py_name: "xs".into(),
                        ty: Type::Seq(elem_ty),
                        default: None,
                    }],
                    ret_ty: ret_ty.clone(),
                    requires: Vec::new(),
                    requires_locs: Vec::new(),
                    ensures: sum_ensures,
                    ensures_locs: Vec::new(),
                    decreases: Vec::new(),
                    decreases_locs: Vec::new(),
                    assume_pure: false,
                    is_method: false,
                    is_static: false,
                    body: Some(FnBody::Expr(body)),
                    loc: Some(self.loc_at(module, line)),
                });
                name
            };
            return Ok((
                Expr::Call {
                    callee: helper_name,
                    args: vec![seq_expr],
                },
                ret_ty,
            ));
        };

        if gen_expr.generators.len() != 1 {
            return Err(VerifyError::new(format!(
                "line {line}: multi-generator `sum(...)` is not supported"
            )));
        }
        let comp = &gen_expr.generators[0];
        let (iter_expr, iter_ty, loop_var, cond, raw_elt_expr, raw_elt_ty) =
            self.lower_generator_clauses(module, comp, &gen_expr.elt, env, false, line)?;
        let Type::Seq(elem_ty) = iter_ty else {
            return Err(VerifyError::new(format!(
                "line {line}: `sum(...)` generator requires a sequence iterable"
            )));
        };
        let is_bool_sum = raw_elt_ty == Type::Bool;
        let (elt_expr, elt_ty, zero) = match raw_elt_ty {
            Type::Int => (raw_elt_expr, Type::Int, Expr::IntLit(0)),
            Type::Real => (raw_elt_expr, Type::Real, Expr::RealLit("0.0".into())),
            Type::Bool => (
                Expr::If {
                    cond: Box::new(raw_elt_expr),
                    then_br: Box::new(Expr::IntLit(1)),
                    else_br: Box::new(Expr::IntLit(0)),
                },
                Type::Int,
                Expr::IntLit(0),
            ),
            ref other => {
                return Err(VerifyError::new(format!(
                    "line {line}: `sum(...)` requires numeric or bool elements, got `{}`",
                    other.dafny_name()
                )));
            }
        };

        let mut check_exprs = vec![&elt_expr];
        if let Some(ref c) = cond {
            check_exprs.push(c);
        }
        let (cap_params, cap_args, narrowed_vars, self_param) =
            self.collect_helper_captures(&check_exprs, &loop_var, env);

        // Deduplicate simple field sums like `sum(q.pending for q in queues)` -> `sum_pending(queues)`.
        if cond.is_none()
            && cap_params.is_empty()
            && let Expr::FieldAccess { target, field } = &elt_expr
            && matches!(target.as_ref(), Expr::Var(v) if v == &loop_var)
        {
            let key = ((*elem_ty).clone(), field.clone());
            let helper_name = if let Some(existing) = self.sum_field_helpers.get(&key) {
                existing.clone()
            } else {
                let simple_name = format!("sum_{field}");
                let name = if self.used_helper_names.insert(simple_name.clone()) {
                    simple_name
                } else {
                    let qual = format!("sum_{}_{field}", elem_ty.union_member_name());
                    self.used_helper_names.insert(qual.clone());
                    qual
                };
                self.sum_field_helpers.insert(key, name.clone());
                let xs_var = Expr::Var("xs".into());
                let last_idx = Expr::BinOp {
                    op: BinOp::Sub,
                    left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                    right: Box::new(Expr::IntLit(1)),
                };
                let body = Expr::If {
                    cond: Box::new(Expr::BinOp {
                        op: BinOp::Eq,
                        left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                        right: Box::new(Expr::IntLit(0)),
                    }),
                    then_br: Box::new(zero),
                    else_br: Box::new(Expr::BinOp {
                        op: BinOp::Add,
                        left: Box::new(Expr::Call {
                            callee: name.clone(),
                            args: vec![Expr::Slice {
                                target: Box::new(xs_var.clone()),
                                start: None,
                                end: Some(Box::new(last_idx.clone())),
                            }],
                        }),
                        right: Box::new(Expr::FieldAccess {
                            target: Box::new(Expr::Index {
                                target: Box::new(xs_var),
                                index: Box::new(last_idx),
                            }),
                            field: field.clone(),
                        }),
                    }),
                };
                self.helper_functions.push(FunctionDecl {
                    name: name.clone(),
                    params: vec![Param {
                        name: "xs".into(),
                        py_name: "xs".into(),
                        ty: Type::Seq(elem_ty),
                        default: None,
                    }],
                    ret_ty: elt_ty.clone(),
                    requires: Vec::new(),
                    requires_locs: Vec::new(),
                    ensures: Vec::new(),
                    ensures_locs: Vec::new(),
                    decreases: Vec::new(),
                    decreases_locs: Vec::new(),
                    assume_pure: false,
                    is_method: false,
                    is_static: false,
                    body: Some(FnBody::Expr(body)),
                    loc: Some(self.loc_at(module, line)),
                });
                name
            };
            return Ok((
                Expr::Call {
                    callee: helper_name,
                    args: vec![iter_expr],
                },
                elt_ty,
            ));
        }

        // General generator sum with filter or captures
        let elt_clean = rewrite_captures(&elt_expr, &narrowed_vars, self_param.as_deref());
        let cond_clean = cond
            .as_ref()
            .map(|c| rewrite_captures(c, &narrowed_vars, self_param.as_deref()));

        let helper_name = self.alloc_helper_name("sum");
        let xs_name = pick_non_colliding_name("xs", &cap_params, &loop_var);
        let prev_name = pick_non_colliding_name("prev", &cap_params, &loop_var);
        let mut params = vec![Param {
            name: xs_name.clone(),
            py_name: xs_name.clone(),
            ty: Type::Seq(elem_ty),
            default: None,
        }];
        params.extend(cap_params);

        let xs_var = Expr::Var(xs_name.clone());
        let last_idx = Expr::BinOp {
            op: BinOp::Sub,
            left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
            right: Box::new(Expr::IntLit(1)),
        };
        let mut rec_args = vec![Expr::Slice {
            target: Box::new(xs_var.clone()),
            start: None,
            end: Some(Box::new(last_idx.clone())),
        }];
        for p in &params[1..] {
            rec_args.push(Expr::Var(p.name.clone()));
        }

        let mut requires = Vec::new();
        if self.python_mode {
            // Generated helpers are verified in isolation. Transfer the domain
            // of each direct division into a checked precondition. Dafny checks
            // both the caller's guard and every recursive prefix call.
            let idx = self.fresh_index_name_avoiding(env, &HashSet::new());
            if let Some(predicate) =
                sum_domain(&elt_clean, &loop_var, &xs_name, &idx, cond_clean.as_ref())
            {
                requires.push(predicate);
            }
        }
        let step = if let Some(c) = cond_clean {
            Expr::If {
                cond: Box::new(c),
                then_br: Box::new(Expr::BinOp {
                    op: BinOp::Add,
                    left: Box::new(Expr::Var(prev_name.clone())),
                    right: Box::new(elt_clean),
                }),
                else_br: Box::new(Expr::Var(prev_name.clone())),
            }
        } else {
            Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(Expr::Var(prev_name.clone())),
                right: Box::new(elt_clean),
            }
        };

        let body = Expr::If {
            cond: Box::new(Expr::BinOp {
                op: BinOp::Eq,
                left: Box::new(Expr::Len(Box::new(xs_var.clone()))),
                right: Box::new(Expr::IntLit(0)),
            }),
            then_br: Box::new(zero),
            else_br: Box::new(Expr::Let {
                var: prev_name,
                val: Box::new(Expr::Call {
                    callee: helper_name.clone(),
                    args: rec_args,
                }),
                body: Box::new(Expr::Let {
                    var: loop_var,
                    val: Box::new(Expr::Index {
                        target: Box::new(xs_var),
                        index: Box::new(last_idx),
                    }),
                    body: Box::new(step),
                }),
            }),
        };

        let gen_ensures = if is_bool_sum {
            vec![format!("0 <= result <= |{xs_name}|")]
        } else {
            Vec::new()
        };
        self.helper_functions.push(FunctionDecl {
            name: helper_name.clone(),
            params,
            ret_ty: elt_ty.clone(),
            requires_locs: vec![Some(self.loc_at(module, line)); requires.len()],
            requires,
            ensures: gen_ensures,
            ensures_locs: Vec::new(),
            decreases: Vec::new(),
            decreases_locs: Vec::new(),
            assume_pure: false,
            is_method: false,
            is_static: false,
            body: Some(FnBody::Expr(body)),
            loc: Some(self.loc_at(module, line)),
        });

        let mut call_args = vec![iter_expr];
        call_args.extend(cap_args);
        Ok((
            Expr::Call {
                callee: helper_name,
                args: call_args,
            },
            elt_ty,
        ))
    }

    pub(super) fn lower_any_all_call(
        &mut self,
        module: &str,
        gen_expr: &py::ExprGenerator,
        is_any: bool,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let nested = gen_expr.generators.len() > 1;
        let comp = &gen_expr.generators[0];

        // Direct quantifier lowering over `m.items()` / `m.values()`:
        // emits `forall k :: k in m ==> pred(k, m[k])` / `exists k :: k in m && pred(k, m[k])`,
        // avoiding Dafny triggerless quantifier warnings on intermediate set comprehensions.
        if !nested
            && let py::Expr::Call(iter_call) = &comp.iter
            && iter_call.arguments.args.is_empty()
            && iter_call.arguments.keywords.is_empty()
            && let py::Expr::Attribute(attr) = iter_call.func.as_ref()
            && matches!(attr.attr.as_str(), "items" | "values")
        {
            let m_kind = attr.attr.as_str();
            let (map_expr, map_ty) = self.lower_expr(module, &attr.value, env, None)?;
            if let Type::Map(k_ty, v_ty) = map_ty {
                let mut inner_env = env.clone();
                let (k_dafny, v_dafny): (String, Option<String>) = if m_kind == "items" {
                    let py::Expr::Tuple(t) = &comp.target else {
                        return Err(self.err_at(
                            module,
                            line,
                            "`any`/`all` over `.items()` requires a 2-tuple target `k, v`",
                        ));
                    };
                    if t.elts.len() != 2 {
                        return Err(self.err_at(
                            module,
                            line,
                            "`any`/`all` over `.items()` requires exactly 2 target variables",
                        ));
                    }
                    let (py::Expr::Name(kn), py::Expr::Name(vn)) = (&t.elts[0], &t.elts[1]) else {
                        return Err(self.err_at(
                            module,
                            line,
                            "`any`/`all` over `.items()` targets must be simple variable names",
                        ));
                    };
                    let k_py = kn.id.as_str();
                    let v_py = vn.id.as_str();
                    let kd = if k_py == "_" {
                        self.fresh_local_name(env, "k")
                    } else {
                        let d = sanitize_ident(k_py);
                        inner_env.insert(k_py.to_string(), d.clone(), (*k_ty).clone());
                        d
                    };
                    let vd = if v_py == "_" {
                        None
                    } else {
                        let d = sanitize_ident(v_py);
                        inner_env.insert(v_py.to_string(), d.clone(), (*v_ty).clone());
                        Some(d)
                    };
                    (kd, vd)
                } else {
                    let py::Expr::Name(vn) = &comp.target else {
                        return Err(self.err_at(
                            module,
                            line,
                            "`any`/`all` over `.values()` target must be a simple variable name",
                        ));
                    };
                    let v_py = vn.id.as_str();
                    let kd = self.fresh_local_name(env, "k");
                    let vd = if v_py == "_" {
                        None
                    } else {
                        let d = sanitize_ident(v_py);
                        inner_env.insert(v_py.to_string(), d.clone(), (*v_ty).clone());
                        Some(d)
                    };
                    (kd, vd)
                };

                let (cond, bindings) =
                    self.comprehension_filters(module, comp, &[&gen_expr.elt], &mut inner_env)?;
                let elt_expr = self.lower_as_bool(module, &gen_expr.elt, &inner_env)?;
                let elt_expr = bindings.project(elt_expr);
                let combined_body = match cond {
                    Some(g) => Expr::BinOp {
                        op: if is_any { BinOp::And } else { BinOp::Implies },
                        left: Box::new(g),
                        right: Box::new(elt_expr),
                    },
                    None => elt_expr,
                };

                let (map_bind, map_ref) = if is_cheap_scrutinee(&map_expr) {
                    (None, map_expr)
                } else {
                    let m_tmp = self.fresh_local_name(env, "m");
                    (Some((m_tmp.clone(), map_expr)), Expr::Var(m_tmp))
                };

                let mut used_binders = HashSet::new();
                collect_binder_names(&combined_body, &mut used_binders);
                collect_binder_names(&map_ref, &mut used_binders);
                let var_name = if used_binders.contains(&k_dafny) {
                    let mut cand = format!("{k_dafny}_1");
                    let mut n = 2usize;
                    while used_binders.contains(&cand) || env.has_dafny_name(&cand) {
                        cand = format!("{k_dafny}_{n}");
                        n += 1;
                    }
                    cand
                } else {
                    k_dafny.clone()
                };
                let mut final_body = combined_body;
                if let Some(ref vd) = v_dafny {
                    let val_lookup = Expr::Index {
                        target: Box::new(map_ref.clone()),
                        index: Box::new(Expr::Var(var_name.clone())),
                    };
                    final_body = subst_expr(&final_body, vd, &val_lookup);
                }
                if var_name != k_dafny {
                    final_body = subst_expr(&final_body, &k_dafny, &Expr::Var(var_name.clone()));
                }
                let mut quant = if is_any {
                    Expr::Exists {
                        var: var_name,
                        iter: Box::new(map_ref),
                        is_seq: false,
                        body: Box::new(final_body),
                    }
                } else {
                    Expr::Forall {
                        var: var_name,
                        iter: Box::new(map_ref),
                        is_seq: false,
                        body: Box::new(final_body),
                    }
                };
                if let Some((var, val)) = map_bind {
                    quant = Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(quant),
                    };
                }
                return Ok((quant, Type::Bool));
            }
        }

        let (iter_expr, iter_ty, loop_var, cond, elt_expr, _) = self.generator_scope(
            module,
            comp,
            &gen_expr.elt,
            env,
            line,
            if nested {
                GeneratorBody::Nested(gen_expr, is_any)
            } else {
                GeneratorBody::Predicate
            },
        )?;

        let combined_body = match cond {
            Some(g) => Expr::BinOp {
                op: if is_any { BinOp::And } else { BinOp::Implies },
                left: Box::new(g),
                right: Box::new(elt_expr),
            },
            None => elt_expr,
        };

        match iter_ty {
            Type::Seq(_) => {
                let mut used_binders = HashSet::new();
                collect_binder_names(&combined_body, &mut used_binders);
                collect_binder_names(&iter_expr, &mut used_binders);
                let idx_var = self.fresh_index_name_avoiding(env, &used_binders);
                // A match, conditional or constructor inside xs[i] can leave
                // Dafny without a trigger. Bind the sequence once outside the
                // quantifier. Use a distinct name even for nested generators.
                let (binding, iter_expr) = if matches!(
                    iter_expr,
                    Expr::SeqMap { .. }
                        | Expr::Match { .. }
                        | Expr::If { .. }
                        | Expr::OptionOrElse { .. }
                ) || matches!(&iter_expr, Expr::Call { callee, .. } if callee == "PySlice")
                {
                    let name = format!("quant'{}", comp.iter.range().start().to_usize());
                    (Some((name.clone(), iter_expr)), Expr::Var(name))
                } else {
                    (None, iter_expr)
                };
                let elem_at_i = Expr::Index {
                    target: Box::new(iter_expr.clone()),
                    index: Box::new(Expr::Var(idx_var.clone())),
                };
                let body = subst_expr(&combined_body, &loop_var, &elem_at_i);
                let quant = if is_any {
                    Expr::Exists {
                        var: idx_var,
                        iter: Box::new(iter_expr),
                        is_seq: true,
                        body: Box::new(body),
                    }
                } else {
                    Expr::Forall {
                        var: idx_var,
                        iter: Box::new(iter_expr),
                        is_seq: true,
                        body: Box::new(body),
                    }
                };
                let quant = if let Some((var, val)) = binding {
                    Expr::Let {
                        var,
                        val: Box::new(val),
                        body: Box::new(quant),
                    }
                } else {
                    quant
                };
                Ok((quant, Type::Bool))
            }
            Type::Set(_) => {
                let mut used_binders = HashSet::new();
                collect_binder_names(&combined_body, &mut used_binders);
                let (var_name, final_body) = if used_binders.contains(&loop_var) {
                    let mut cand = format!("{loop_var}_1");
                    let mut n = 2usize;
                    while used_binders.contains(&cand) || env.has_dafny_name(&cand) {
                        cand = format!("{loop_var}_{n}");
                        n += 1;
                    }
                    let renamed = subst_expr(&combined_body, &loop_var, &Expr::Var(cand.clone()));
                    (cand, renamed)
                } else {
                    (loop_var, combined_body)
                };
                let quant = if is_any {
                    Expr::Exists {
                        var: var_name,
                        iter: Box::new(iter_expr),
                        is_seq: false,
                        body: Box::new(final_body),
                    }
                } else {
                    Expr::Forall {
                        var: var_name,
                        iter: Box::new(iter_expr),
                        is_seq: false,
                        body: Box::new(final_body),
                    }
                };
                Ok((quant, Type::Bool))
            }
            other => Err(VerifyError::new(format!(
                "line {line}: `any`/`all` requires a sequence or set, got `{}`",
                other.dafny_name()
            ))),
        }
    }
}

fn sum_domain(elt: &Expr, var: &str, xs: &str, idx: &str, cond: Option<&Expr>) -> Option<String> {
    let value = match elt {
        Expr::MathCeil(e) | Expr::IntFromReal(e) => e.as_ref(),
        _ => elt,
    };
    let (Expr::BinOp {
        op: BinOp::Div,
        right,
        ..
    }
    | Expr::FloorDiv { right, .. }) = value
    else {
        return None;
    };
    let denominator = match right.as_ref() {
        Expr::IntToReal(e) => e.as_ref(),
        e => e,
    };
    let mut base = denominator;
    while let Expr::FieldAccess { target, .. } = base {
        base = target;
    }
    if !matches!(base,Expr::Var(v) if v==var) {
        return None;
    }
    let at = Expr::Index {
        target: Box::new(Expr::Var(xs.into())),
        index: Box::new(Expr::Var(idx.into())),
    };
    let render = |expr| format_expr_for_spec(&subst_expr(expr, var, &at));
    let guard = cond
        .map(|c| format!(" && ({})", render(c)))
        .unwrap_or_default();
    Some(format!(
        "forall {idx} :: 0 <= {idx} < |{xs}|{guard} ==> {} != 0",
        render(denominator)
    ))
}

fn references_name(arg: &py::Expr, name: &str) -> bool {
    use ruff_python_ast::visitor::{self, Visitor};
    struct References<'a>(&'a str, bool);
    impl<'a> Visitor<'a> for References<'_> {
        fn visit_expr(&mut self, expr: &'a py::Expr) {
            if matches!(expr,py::Expr::Name(n) if n.id.as_str()==self.0) {
                self.1 = true;
            }
            visitor::walk_expr(self, expr);
        }
    }
    let mut scan = References(name, false);
    scan.visit_expr(arg);
    scan.1
}
