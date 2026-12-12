//! Concrete PEP 695 record specializations for Python proofs. Python erases
//! type arguments at runtime, so only static annotations may introduce one.
use super::*;

impl Lowerer {
    // NewType returns its input unchanged. Recognize only direct imports
    // with an unshadowed primitive base and a matching literal name.
    pub(super) fn primitive_newtype(
        &mut self,
        module: &str,
        stmt_idx: usize,
    ) -> Result<Option<Type>, VerifyError> {
        let pm = self.loader.get(module);
        let py::Stmt::Assign(a) = &pm.stmts[stmt_idx] else {
            return Ok(None);
        };
        let ([py::Expr::Name(name)], py::Expr::Call(call)) =
            (a.targets.as_slice(), a.value.as_ref())
        else {
            return Ok(None);
        };
        let (py::Expr::Name(factory), [py::Expr::StringLiteral(label), py::Expr::Name(base)]) =
            (call.func.as_ref(), call.arguments.args.as_ref())
        else {
            return Ok(None);
        };
        if !call.arguments.keywords.is_empty()
            || label.value.to_str() != name.id.as_str()
            || !pm
                .imports
                .get(factory.id.as_str())
                .is_some_and(|imp| imp.module == "typing" && imp.name == "NewType")
        {
            return Ok(None);
        }
        for n in [name, factory, base] {
            pm.require_unique(n.id.as_str())?;
        }
        let ty = match base.id.as_str() {
            "int" => Type::Int,
            "str" => Type::Str,
            "bool" => Type::Bool,
            _ => return Ok(None),
        };
        let base = base.id.to_string();
        if pm.module_imports.contains_key(&base)
            || self.loader.resolve_symbol(module, &base)?.is_some()
        {
            return Ok(None);
        }
        Ok(Some(ty))
    }

    pub(super) fn specialization_name(
        &self,
        module: &str,
        stmt_idx: usize,
        class: &py::StmtClassDef,
        args: Option<&[Type]>,
    ) -> Result<String, VerifyError> {
        let base = sanitize_ident(class.name.as_str());
        let err = |why: &str| {
            self.err_node(
                module,
                class.name.range(),
                format!("generic dataclass `{base}`: {why}"),
            )
        };
        let mut existing = self
            .dataclass_meta
            .iter()
            .filter(|(_, m)| m.module == module && m.class_stmt_idx == stmt_idx);
        let Some(args) = args else {
            // Bare constructor/classmethod references cannot select among
            // multiple specializations. Never choose by registration order.
            let (name, _) = existing
                .next()
                .ok_or_else(|| err("no concrete specialization for class reference"))?;
            if existing.next().is_some() {
                return Err(err("ambiguous class reference across specializations"));
            }
            return Ok(name.clone());
        };
        if args.is_empty() {
            return Err(err("explicit type arguments are required"));
        }
        if let Some((name, _)) = existing.clone().find(|(_, meta)| meta.type_args == args) {
            return Ok(name.clone());
        }
        // Registration installs a placeholder before lowering fields.
        // Expanding e.g. Node[T] -> Node[list[T]] would never bottom out.
        if existing.any(|(name, _)| !self.dataclass_indices.contains_key(name)) {
            return Err(err("recursive specialization changes type arguments"));
        }
        let suffix = args
            .iter()
            .map(Type::union_member_name)
            .collect::<Vec<_>>()
            .join("_");
        Ok(format!("{base}_{suffix}"))
    }

    pub(super) fn validate_generic_record(
        &mut self,
        module: &str,
        class: &py::StmtClassDef,
    ) -> Result<(), VerifyError> {
        let invalid = |why: &str| {
            VerifyError::new(format!(
                "{module}: unsupported generic dataclass `{}`: {why}",
                class.name
            ))
        };
        let [decorator] = class.decorator_list.as_slice() else {
            return Err(invalid("expected one dataclass decorator"));
        };
        let Some(dc) = decorator.expression.as_call_expr() else {
            return Err(invalid("expected frozen=True"));
        };
        let standard = match dc.func.as_ref() {
            py::Expr::Name(n) => {
                self.loader.get(module).require_unique(n.id.as_str())?;
                matches!(self.loader.resolve_symbol(module, n.id.as_str())?, Some(ResolvedSymbol::Stdlib(path)) if path=="dataclasses.dataclass")
            }
            py::Expr::Attribute(attr) if attr.attr.as_str() == "dataclass" => {
                let Some(root) = attr.value.as_name_expr() else {
                    return Err(invalid("unsupported decorator path"));
                };
                let pm = self.loader.get(module);
                pm.require_unique(root.id.as_str())?;
                pm.module_imports
                    .get(root.id.as_str())
                    .is_some_and(|m| m == "dataclasses")
            }
            _ => false,
        };
        if !standard
            || !dc.arguments.args.is_empty()
            || !dc
                .arguments
                .keywords
                .iter()
                .any(|kw| kw.arg.as_ref().is_some_and(|n| n.as_str() == "frozen"))
            || !dc.arguments.keywords.iter().all(|kw| {
                kw.arg
                    .as_ref()
                    .is_some_and(|n| matches!(n.as_str(), "slots" | "frozen"))
                    && matches!(&kw.value,py::Expr::BooleanLiteral(b) if b.value)
            })
        {
            return Err(invalid(
                "expected @dataclass(frozen=True) with optional slots=True",
            ));
        }
        let mut names = HashSet::new();
        for stmt in &class.body {
            let name = match stmt {
                py::Stmt::AnnAssign(a) => a
                    .target
                    .as_name_expr()
                    .ok_or_else(|| invalid("non-field assignment"))?
                    .id
                    .as_str(),
                py::Stmt::FunctionDef(f) => {
                    if f.is_async
                        || f.type_params.is_some()
                        || f.parameters.vararg.is_some()
                        || f.parameters.kwarg.is_some()
                        || !matches!(f.decorator_list.as_slice(), [d] if matches!(&d.expression, py::Expr::Name(n) if matches!(n.id.as_str(),"property"|"classmethod")))
                    {
                        return Err(invalid(
                            "only synchronous properties and classmethods are supported",
                        ));
                    }
                    let role = if has_decorator(f, "property") {
                        "property"
                    } else {
                        "classmethod"
                    };
                    self.loader.get(module).require_unique(role)?;
                    if self.loader.get(module).module_imports.contains_key(role)
                        || self.loader.resolve_symbol(module, role)?.is_some()
                        || names.contains(role)
                    {
                        return Err(invalid("shadowed method decorator"));
                    }
                    let receiver = if role == "property" { "self" } else { "cls" };
                    if !f
                        .parameters
                        .args
                        .first()
                        .is_some_and(|p| p.name().as_str() == receiver)
                        || !f.parameters.posonlyargs.is_empty()
                        || (role == "property" && f.parameters.len() != 1)
                    {
                        return Err(invalid("unsupported method signature"));
                    }
                    f.name.as_str()
                }
                py::Stmt::Pass(_) => continue,
                _ if is_docstring_stmt(stmt) => continue,
                _ => return Err(invalid("unsupported class statement")),
            };
            if name.starts_with("__") || !names.insert(sanitize_ident(name)) {
                return Err(invalid("custom behavior or duplicate member"));
            }
        }
        Ok(())
    }

    pub(super) fn method_bindings(&self, meta: &DataclassMeta) -> HashMap<String, Type> {
        let py::Stmt::ClassDef(class) = &self.loader.get(&meta.module).stmts[meta.class_stmt_idx]
        else {
            unreachable!()
        };
        class
            .type_params
            .iter()
            .flat_map(|params| &params.type_params)
            .zip(&meta.type_args)
            .filter_map(|(param, ty)| match param {
                py::TypeParam::TypeVar(v) => Some((v.name.to_string(), ty.clone())),
                _ => None,
            })
            .collect()
    }

    pub(super) fn check_erased_unions(&self) -> Result<(), VerifyError> {
        for union in &self.unions {
            let mut seen = HashSet::new();
            for member in &union.member_types {
                if let Type::Dataclass(name) = member
                    && let Some(meta) = self.dataclass_meta.get(name)
                    && !meta.type_args.is_empty()
                    && !seen.insert((&meta.module, meta.class_stmt_idx))
                {
                    return Err(VerifyError::new(format!(
                        "union `{}` contains specializations of the same runtime class",
                        union.name
                    )));
                }
            }
        }
        Ok(())
    }
}
