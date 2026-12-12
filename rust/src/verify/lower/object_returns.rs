//! Refine a broad return annotation before callers are lowered. This is
//! a candidate signature, not a proof: the ordinary body lowering must
//! still check every return, fallthrough, match and exception path.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};

#[derive(Default)]
struct Returns<'a> {
    values: Vec<&'a py::StmtReturn>,
    locals: HashSet<&'a str>,
}

impl<'a> Visitor<'a> for Returns<'a> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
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
    pub(super) fn concrete_object_return(
        &mut self,
        module: &str,
        function: &py::StmtFunctionDef,
    ) -> Result<Option<Type>, VerifyError> {
        let mut returns = Returns::default();
        returns.visit_body(&function.body);
        returns.locals.extend(
            function
                .parameters
                .iter()
                .map(|param| param.name().as_str()),
        );
        let mut inferred = None;
        for ret in returns.values {
            let Some(expr) = ret.value.as_deref() else {
                return Ok(None);
            };
            let Some(ty) = self.return_candidate(module, expr, &returns.locals)? else {
                return Ok(None);
            };
            if inferred.as_ref().is_some_and(|prev| prev != &ty) {
                return Ok(None);
            }
            inferred = Some(ty);
        }
        Ok(inferred)
    }

    fn return_candidate(
        &mut self,
        module: &str,
        expr: &py::Expr,
        locals: &HashSet<&str>,
    ) -> Result<Option<Type>, VerifyError> {
        let target = match expr {
            py::Expr::If(i) => {
                let left = self.return_candidate(module, &i.body, locals)?;
                if left.is_some() && left == self.return_candidate(module, &i.orelse, locals)? {
                    return Ok(left);
                }
                return Ok(None);
            }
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
