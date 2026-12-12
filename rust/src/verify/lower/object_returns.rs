//! Refine a broad return annotation before callers are lowered. This is
//! a candidate signature, not a proof: the ordinary body lowering must
//! still check every return, fallthrough, match and exception path.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};

#[derive(Default)]
struct Returns<'a> {
    values: Vec<&'a py::StmtReturn>,
    aliases: HashMap<&'a str, Option<&'a py::Expr>>,
    locals: HashSet<&'a str>,
}

impl<'a> Visitor<'a> for Returns<'a> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        let alias = match stmt {
            py::Stmt::AnnAssign(a) => a.value.as_deref().map(|value| (a.target.as_ref(), value)),
            py::Stmt::Assign(a) if a.targets.len() == 1 => Some((&a.targets[0], a.value.as_ref())),
            _ => None,
        };
        if let Some((py::Expr::Name(n), value)) = alias {
            self.aliases
                .entry(n.id.as_str())
                .and_modify(|slot| *slot = None)
                .or_insert(Some(value));
        }
        match stmt {
            py::Stmt::FunctionDef(f) => {
                self.locals.insert(f.name.as_str());
            }
            py::Stmt::ClassDef(c) => {
                self.locals.insert(c.name.as_str());
            }
            py::Stmt::Return(r) => {
                self.values.push(r);
                visitor::walk_stmt(self, stmt);
            }
            _ => visitor::walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if let py::Expr::Name(n) = expr
            && n.ctx == py::ExprContext::Store
        {
            self.locals.insert(n.id.as_str());
        }
        visitor::walk_expr(self, expr);
    }

    fn visit_pattern(&mut self, pattern: &'a py::Pattern) {
        let binding = match pattern {
            py::Pattern::MatchAs(p) => &p.name,
            py::Pattern::MatchStar(p) => &p.name,
            py::Pattern::MatchMapping(p) => &p.rest,
            _ => &None,
        };
        if let Some(id) = binding {
            self.locals.insert(id.as_str());
        }
        visitor::walk_pattern(self, pattern);
    }
}

impl Lowerer {
    // Keep an annotated local alias transparent when its source is a
    // parameter or field. Candidate types are validated at every return.
    fn projected_return(
        &self,
        expr: &py::Expr,
        params: &[FnParamMeta],
        facts: &Returns<'_>,
    ) -> Option<Type> {
        let expr = if let py::Expr::Name(n) = expr {
            if let Some(p) = params.iter().find(|p| p.py_name == n.id.as_str()) {
                return (!self.contains_dynamic_object(&p.ty)).then(|| p.ty.clone());
            }
            facts.aliases.get(n.id.as_str())?.as_ref().copied()?
        } else {
            expr
        };
        let py::Expr::Attribute(a) = expr else {
            return None;
        };
        let py::Expr::Name(root) = a.value.as_ref() else {
            return None;
        };
        let p = params.iter().find(|p| p.py_name == root.id.as_str())?;
        let subject = match &p.ty {
            Type::Option(t) => t.as_ref(),
            ty => ty,
        };
        let variants = match subject {
            Type::Union(name) => self.unions[*self.union_indices.get(name)?]
                .member_types
                .as_slice(),
            ty => std::slice::from_ref(ty),
        };
        let mut candidate = None;
        for variant in variants {
            let Type::Dataclass(name) = variant else {
                continue;
            };
            let Some(field) = self
                .dataclass_meta
                .get(name)?
                .fields
                .iter()
                .find(|f| f.py_name == a.attr.as_str())
            else {
                continue;
            };
            if self.contains_dynamic_object(&field.ty)
                || candidate.is_some_and(|ty| ty != &field.ty)
            {
                return None;
            }
            candidate = Some(&field.ty);
        }
        candidate.cloned()
    }

    pub(super) fn refine_helper_return(&mut self, meta: &mut FnMeta) -> Result<(), VerifyError> {
        let result = match &mut meta.ret_ty {
            Type::Result(ok, _) => ok.as_mut(),
            other => other,
        };
        if !Self::dynamic_object(result) || meta.class_body_idx.is_some() {
            return Ok(());
        }
        let function =
            Self::get_fn_def_stmt(self.loader.get(&meta.module), meta.stmt_idx, None).clone();
        if let Some(ty) = self.concrete_object_return(&meta.module, &function, &meta.params)? {
            *result = ty;
        }
        Ok(())
    }

    pub(super) fn concrete_object_return(
        &mut self,
        module: &str,
        function: &py::StmtFunctionDef,
        params: &[FnParamMeta],
    ) -> Result<Option<Type>, VerifyError> {
        self.infer_returns(module, function, params, &mut 32)
    }

    fn infer_returns(
        &mut self,
        module: &str,
        function: &py::StmtFunctionDef,
        params: &[FnParamMeta],
        budget: &mut usize,
    ) -> Result<Option<Type>, VerifyError> {
        // Count every helper descent, including repeated calls and cycles.
        if *budget == 0 {
            return Ok(None);
        }
        *budget -= 1;
        let mut returns = Returns::default();
        returns.visit_body(&function.body);
        returns.locals.extend(
            function
                .parameters
                .iter()
                .map(|param| param.name().as_str()),
        );
        let mut inferred = None;
        let mut nullable = false;
        let Some(mut pending) = returns
            .values
            .iter()
            .map(|r| r.value.as_deref())
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        while let Some(expr) = pending.pop() {
            let expr = if let py::Expr::Name(n) = expr {
                returns
                    .aliases
                    .get(n.id.as_str())
                    .copied()
                    .flatten()
                    .unwrap_or(expr)
            } else {
                expr
            };
            if let py::Expr::If(i) = expr {
                pending.extend([i.body.as_ref(), i.orelse.as_ref()]);
                continue;
            }
            if matches!(expr, py::Expr::NoneLiteral(_)) {
                nullable = true;
                continue;
            }
            let ty = if let Some(value) = self.projected_return(expr, params, &returns) {
                value
            } else if let Some(ty) =
                self.return_candidate(module, expr, &returns.locals, params, budget)?
            {
                ty
            } else {
                return Ok(None);
            };
            if let Some(prev) = &inferred
                && prev != &ty
            {
                let Some(pair) = self.paired_finilei_options(prev, &ty)? else {
                    return Ok(None);
                };
                inferred = Some(pair);
            } else {
                inferred = Some(ty);
            }
        }
        Ok(inferred.map(|ty| {
            if nullable && !matches!(ty, Type::Option(_) | Type::NoneOnly) {
                Type::Option(Box::new(ty))
            } else {
                ty
            }
        }))
    }

    fn return_candidate(
        &mut self,
        module: &str,
        expr: &py::Expr,
        locals: &HashSet<&str>,
        params: &[FnParamMeta],
        budget: &mut usize,
    ) -> Result<Option<Type>, VerifyError> {
        let target = match expr {
            py::Expr::Call(c) => c.func.as_ref(),
            py::Expr::Attribute(a) => a.value.as_ref(),
            _ => return Ok(None),
        };
        let Some(path) = expr_path(target) else {
            return Ok(None);
        };
        let root = path.split('.').next().unwrap_or_default();
        if locals.contains(root) {
            return Ok(None);
        }
        if let (py::Expr::Call(call), py::Expr::Attribute(attr)) = (expr, target)
            && matches!(attr.attr.as_str(), "Some" | "Nothing")
            && matches!(attr.value.as_ref(), py::Expr::Name(_))
        {
            self.resolve_finilei(module, root)?;
            if let Some(path) = self
                .loader
                .get(module)
                .module_imports
                .get(root)
                .filter(|p| p.starts_with("fini'"))
                .cloned()
            {
                let class = match (attr.attr.as_str(), call.arguments.args.as_ref()) {
                    ("Nothing", []) => "FiniNothing".to_string(),
                    ("Some", [arg]) => {
                        let ty = match arg {
                            py::Expr::Name(n) => params
                                .iter()
                                .find(|p| p.py_name == n.id.as_str())
                                .map(|p| p.ty.clone()),
                            py::Expr::Call(c) if matches!(c.func.as_ref(),py::Expr::Name(n) if n.id.as_str()=="str") => {
                                Some(Type::Str)
                            }
                            py::Expr::Call(c) if matches!(c.func.as_ref(),py::Expr::Name(n) if n.id.as_str()=="int") => {
                                Some(Type::Int)
                            }
                            _ => self.return_candidate(module, arg, locals, params, budget)?,
                        };
                        let Some(ty) = ty else { return Ok(None) };
                        let payload = match &ty {
                            Type::Option(inner) => inner.as_ref(),
                            other => other,
                        };
                        let Some(name) = self.finilei_some_class(&path, payload) else {
                            return Ok(None);
                        };
                        name
                    }
                    _ => return Ok(None),
                };
                let Some(&idx) = self.loader.get(&path).classes.get(&class) else {
                    return Ok(None);
                };
                return self.register_class_type(&path, idx).map(Some);
            }
        }
        let symbol = match target {
            py::Expr::Name(n) => {
                self.loader.get(module).require_unique(root)?;
                self.loader.resolve_symbol(module, n.id.as_str())?
            }
            py::Expr::Attribute(a) => self.workspace_member(module, a, &LocalEnv::default())?,
            _ => None,
        };
        // Read only a concrete annotation here. Registering the callee's
        // signature recursively would loop on recursive object helpers.
        let symbol = match symbol {
            Some(ResolvedSymbol::Function {
                module: source,
                stmt_idx,
            }) if matches!(expr, py::Expr::Call(_)) => {
                let f = Self::get_fn_def_stmt(self.loader.get(&source), stmt_idx, None);
                if f.type_params.is_some() || !f.decorator_list.is_empty() || f.is_async {
                    return Ok(None);
                }
                // A translated payload constructor returns its complete
                // closed union. All constructor bodies are still checked.
                if source.starts_with("fini'")
                    && let Some(annotation @ py::Expr::BinOp(_)) = f.returns.as_deref()
                {
                    let annotation = annotation.clone();
                    return self.lower_type(&source, &annotation).map(Some);
                }
                let Some(py::Expr::Name(n)) = f.returns.as_deref() else {
                    return Ok(None);
                };
                if n.id.as_str() == "object" {
                    let f = f.clone();
                    return self.infer_returns(&source, &f, &[], budget);
                }
                let name = n.id.to_string();
                self.loader.get(&source).require_unique(&name)?;
                self.loader.resolve_symbol(&source, &name)?
            }
            other => other,
        };
        let Some(ResolvedSymbol::Class {
            module: source,
            stmt_idx,
        }) = symbol
        else {
            return Ok(None);
        };
        let py::Stmt::ClassDef(c) = &self.loader.get(&source).stmts[stmt_idx] else {
            return Ok(None);
        };
        if c.type_params.is_some() || (!is_dataclass(c) && enum_class_kind(c).is_none()) {
            return Ok(None);
        }
        let ty = self.register_class_type(&source, stmt_idx)?;
        match (&ty, expr) {
            (Type::Enum(name), py::Expr::Attribute(a)) => {
                let member = sanitize_ident(a.attr.as_str());
                let known = self.enums[self.enum_indices[name]]
                    .members
                    .iter()
                    .any(|(m, _)| m == &member);
                Ok(known.then_some(ty))
            }
            (Type::Enum(_) | Type::Dataclass(_), py::Expr::Call(_)) => Ok(Some(ty)),
            _ => Ok(None),
        }
    }
}
