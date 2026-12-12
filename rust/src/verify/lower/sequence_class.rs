//! Lists and variadic tuples share a Dafny sequence representation, but
//! Python equality also compares the runtime container class.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SequenceClass {
    List,
    Tuple,
}

pub(super) fn annotation(expr: &py::Expr) -> Option<SequenceClass> {
    if let py::Expr::BinOp(b) = expr
        && b.op == py::Operator::BitOr
    {
        return match (b.left.as_ref(), b.right.as_ref()) {
            (node, py::Expr::NoneLiteral(_)) | (py::Expr::NoneLiteral(_), node) => annotation(node),
            _ => None,
        };
    }
    let py::Expr::Subscript(s) = expr else {
        return None;
    };
    match expr_path(&s.value)?.as_str() {
        "Optional" | "typing.Optional" => annotation(&s.slice),
        "list" | "List" | "typing.List" => Some(SequenceClass::List),
        "tuple" | "Tuple" | "typing.Tuple" => Some(SequenceClass::Tuple),
        _ => None,
    }
}

impl LocalEnv {
    pub(super) fn sequence_parameters(&mut self, func: &py::StmtFunctionDef) {
        self.returned_sequence = func.returns.as_deref().and_then(annotation);
        for p in func.parameters.iter() {
            if let Some(kind) = p.annotation().and_then(annotation) {
                self.sequences.insert(p.name().to_string(), kind);
            }
        }
    }
}

impl Lowerer {
    pub(super) fn sequence_class(
        &self,
        module: &str,
        env: &LocalEnv,
        source: &py::Expr,
        value: &Expr,
    ) -> Option<SequenceClass> {
        use SequenceClass::*;
        if let Some(path) = expr_path(source)
            && let Some(v) = env.narrowed_variant.get(&path)
            && v.union_name == "PyObject"
            && v.ctor_name == "PyList"
        {
            return Some(List);
        }
        match source {
            py::Expr::List(_) | py::Expr::ListComp(_) => Some(List),
            py::Expr::Tuple(_) => Some(Tuple),
            py::Expr::Name(n) => env.sequences.get(n.id.as_str()).copied(),
            py::Expr::Attribute(a) => {
                let py::Expr::Name(base) = a.value.as_ref() else {
                    return None;
                };
                let (_, Type::Dataclass(name)) = env.vars.get(base.id.as_str())? else {
                    return None;
                };
                let meta = self.dataclass_meta.get(name)?;
                let py::Stmt::ClassDef(class) =
                    &self.loader.get(&meta.module).stmts[meta.class_stmt_idx]
                else {
                    return None;
                };
                class.body.iter().find_map(|stmt| {
                    let py::Stmt::AnnAssign(field) = stmt else {
                        return None;
                    };
                    let py::Expr::Name(id) = field.target.as_ref() else {
                        return None;
                    };
                    if id.id.as_str() != a.attr.as_str() {
                        return None;
                    }
                    annotation(&field.annotation)
                })
            }
            py::Expr::Subscript(s) if matches!(s.slice.as_ref(), py::Expr::Slice(_)) => {
                self.sequence_class(module, env, &s.value, value)
            }
            py::Expr::Call(c) => {
                // Inlined sequence parsers return tuple(generator), so the
                // expression no longer has a call signature to consult.
                if !self.tuple_parser_calls.is_empty()
                    && self
                        .tuple_parser_calls
                        .contains(&(module.to_owned(), c.range()))
                {
                    return Some(Tuple);
                }
                if self.python_mode
                    && matches!(value, Expr::SeqLit(_))
                    && self
                        .loader
                        .get(module)
                        .imported_call(&c.func, env, "typing", "get_args")
                {
                    return Some(Tuple);
                }
                if let py::Expr::Name(n) = c.func.as_ref()
                    && !env.vars.contains_key(n.id.as_str())
                {
                    match n.id.as_str() {
                        "list" | "sorted" => return Some(List),
                        "tuple" => return Some(Tuple),
                        _ => {}
                    }
                }
                let Expr::Call { callee, .. } = value else {
                    return None;
                };
                let meta = self.fn_meta.values().find(|f| f.name == *callee)?;
                let f = Self::get_fn_def_stmt(
                    self.loader.get(&meta.module),
                    meta.stmt_idx,
                    meta.class_body_idx,
                );
                annotation(f.returns.as_deref()?)
            }
            _ => None,
        }
    }

    pub(super) fn track_sequence(
        &self,
        module: &str,
        env: &LocalEnv,
        next: &mut LocalEnv,
        name: &str,
        source: &py::Expr,
        value: &Expr,
    ) {
        if self.python_mode
            && matches!(next.vars.get(name), Some((_, Type::Seq(inner))) if **inner == Type::Real)
            && self.decimal_items(module, env, source)
        {
            next.decimal_sequences.insert(name.to_owned());
        }
        if self.python_mode
            && matches!(next.vars.get(name), Some((_, Type::Seq(_))))
            && let Some(kind) = self.sequence_class(module, env, source, value)
        {
            next.sequences.insert(name.to_owned(), kind);
        }
    }

    pub(super) fn check_sequence_return(
        &self,
        module: &str,
        env: &LocalEnv,
        source: &py::Expr,
        value: &Expr,
        line: usize,
    ) -> Result<(), VerifyError> {
        if self.python_mode
            && let Some(expected) = env.returned_sequence
            && let Some(actual) = self.sequence_class(module, env, source, value)
            && actual != expected
        {
            return Err(VerifyError::new(format!(
                "line {line}: return value changes Python sequence class"
            )));
        }
        Ok(())
    }

    pub(super) fn accepts_finilei_list(
        &self,
        module: &str,
        env: &LocalEnv,
        source: &py::Expr,
        value: &Expr,
        actual: &Type,
    ) -> bool {
        match actual {
            Type::Tuple(_) => true,
            Type::Seq(_) => self.sequence_class(module, env, source, value).is_some(),
            _ => false,
        }
    }

    pub(super) fn check_sequence_arguments(
        &self,
        module: &str,
        meta: &FnMeta,
        env: &LocalEnv,
        call: &py::ExprCall,
        args: &[Expr],
        line: usize,
    ) -> Result<(), VerifyError> {
        // The Finilei VM converts list and tuple inputs to its own List.
        if !self.python_mode
            || meta.module.starts_with("fini'")
            || !meta
                .params
                .iter()
                .any(|p| matches!(p.ty, Type::Seq(_) | Type::Option(_)))
        {
            return Ok(());
        }
        let f = Self::get_fn_def_stmt(
            self.loader.get(&meta.module),
            meta.stmt_idx,
            meta.class_body_idx,
        );
        for (i, (p, ir)) in f.parameters.iter().zip(args).enumerate() {
            let Some(expected) = p.annotation().and_then(annotation) else {
                continue;
            };
            let source = call.arguments.args.get(i).or_else(|| {
                call.arguments
                    .keywords
                    .iter()
                    .find(|kw| kw.arg.as_deref() == Some(p.name().as_str()))
                    .map(|kw| &kw.value)
            });
            if let Some(ast) = source
                && let Some(actual) = self.sequence_class(module, env, ast, ir)
                && actual != expected
            {
                return Err(VerifyError::new(format!(
                    "line {line}: argument changes Python sequence class"
                )));
            }
        }
        Ok(())
    }

    pub(super) fn check_sequence_equality(
        &self,
        module: &str,
        env: &LocalEnv,
        left: (&py::Expr, &Expr, &Type),
        right: (&py::Expr, &Expr, &Type),
        line: usize,
    ) -> Result<(), VerifyError> {
        let kind = |(ast, value, ty): (&py::Expr, &Expr, &Type)| match ty {
            Type::Tuple(_) => Some(SequenceClass::Tuple),
            _ => self.sequence_class(module, env, ast, value),
        };
        match (kind(left), kind(right)) {
            (Some(a), Some(b)) if a == b => Ok(()),
            _ => Err(VerifyError::new(format!(
                "line {line}: sequence equality requires matching Python list or tuple classes"
            ))),
        }
    }
}
