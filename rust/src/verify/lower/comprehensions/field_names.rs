//! Static name projection only. Never model a Field object or run a factory.
use super::*;
use ruff_python_ast::visitor::{self, Visitor};

fn root_name(expr: &py::Expr) -> Option<&str> {
    let root = match expr {
        py::Expr::Attribute(a) => &a.value,
        other => other,
    };
    root.as_name_expr().map(|n| n.id.as_str())
}

fn imported(pm: &ParsedModule, expr: &py::Expr, module: &str, name: &str) -> bool {
    root_name(expr).is_some_and(|root| pm.require_unique(root).is_ok())
        && pm.imported_call(expr, &LocalEnv::default(), module, name)
}

// An assignment anywhere in the function can shadow an import even before
// that statement is lowered. Include uninitialized annotations and deletes.
struct Writes<'a> {
    roots: [&'a str; 2],
    found: bool,
}
impl<'a> Visitor<'a> for Writes<'_> {
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if let py::Expr::Name(n) = expr
            && n.ctx != py::ExprContext::Load
            && self.roots.contains(&n.id.as_str())
        {
            self.found = true;
        }
        visitor::walk_expr(self, expr);
    }
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        match stmt {
            py::Stmt::FunctionDef(f) => self.found |= self.roots.contains(&f.name.as_str()),
            py::Stmt::ClassDef(c) => self.found |= self.roots.contains(&c.name.as_str()),
            _ => visitor::walk_stmt(self, stmt),
        }
    }
    fn visit_alias(&mut self, a: &'a py::Alias) {
        self.found |= self
            .roots
            .contains(&a.asname.as_ref().unwrap_or(&a.name).as_str());
    }
}

fn plain_record(pm: &ParsedModule, class: &py::StmtClassDef, meta: &DataclassMeta) -> bool {
    let [decorator] = class.decorator_list.as_slice() else {
        return false;
    };
    let decorator = match &decorator.expression {
        py::Expr::Call(c) => &c.func,
        other => other,
    };
    if !imported(pm, decorator, "dataclasses", "dataclass")
        || class.arguments.is_some()
        || class.type_params.is_some()
        || pm.require_unique(class.name.as_str()).is_err()
    {
        return false;
    }
    // Cross-check registered fields against simple annotations. Exclude only
    // real ClassVars. Reject pseudo-fields, duplicate and mangled names, or
    // dynamic class bodies that could change the annotation table.
    let mut fields = meta.fields.iter();
    let mut seen = HashSet::new();
    for stmt in &class.body {
        match stmt {
            py::Stmt::AnnAssign(a) if a.simple => {
                let py::Expr::Name(n) = &*a.target else {
                    return false;
                };
                let name = n.id.as_str();
                if name.starts_with("__") || name == "classmethod" || !seen.insert(name) {
                    return false;
                }
                let head = match &*a.annotation {
                    py::Expr::Subscript(s) => &s.value,
                    other => other,
                };
                if imported(pm, head, "typing", "ClassVar") {
                    if root_name(head).is_some_and(|alias| seen.contains(alias)) {
                        return false;
                    }
                    continue;
                }
                if imported(pm, head, "dataclasses", "InitVar")
                    || imported(pm, head, "dataclasses", "KW_ONLY")
                    || fields.next().is_none_or(|f| f.py_name != name)
                {
                    return false;
                }
            }
            py::Stmt::FunctionDef(f) if f.name.as_str() != "classmethod" => (),
            py::Stmt::Pass(_) => (),
            _ if is_docstring_stmt(stmt) => (),
            _ => return false,
        }
    }
    fields.next().is_none()
}

impl Lowerer {
    pub(super) fn field_names(
        &mut self,
        module: &str,
        comp: &py::Comprehension,
        elt: &py::Expr,
        env: &LocalEnv,
    ) -> Result<Option<Vec<Expr>>, VerifyError> {
        let (py::Expr::Call(c), py::Expr::Name(target), py::Expr::Attribute(attr)) =
            (&comp.iter, &comp.target, elt)
        else {
            return Ok(None);
        };
        let pm = self.loader.get(module);
        if comp.is_async
            || !comp.ifs.is_empty()
            || attr.attr.as_str() != "name"
            || !matches!(&*attr.value, py::Expr::Name(n) if n.id == target.id)
            || !imported(pm, &c.func, "dataclasses", "fields")
        {
            return Ok(None);
        }
        let invalid = || {
            self.err_node(
                module,
                c.range(),
                "dataclasses.fields requires an unshadowed, concrete dataclass without inheritance",
            )
        };
        let [py::Expr::Name(arg)] = &c.arguments.args[..] else {
            return Err(invalid());
        };
        let root = root_name(&c.func).ok_or_else(invalid)?;
        let name = arg.id.as_str();
        let mut writes = Writes {
            roots: [root, name],
            found: false,
        };
        let Some(f) = pm.stmts.iter().find_map(|s| match s {
            py::Stmt::FunctionDef(f) if f.range.contains_range(c.range()) => Some(f),
            py::Stmt::ClassDef(cl) if cl.range.contains_range(c.range()) => {
                cl.body.iter().find_map(|s| match s {
                    py::Stmt::FunctionDef(f) if f.range.contains_range(c.range()) => Some(f),
                    _ => None,
                })
            }
            _ => None,
        }) else {
            return Err(invalid());
        };
        for s in &f.body {
            writes.visit_stmt(s);
        }
        if writes.found
            || matches!(root, "cls" | "self")
            || name == "self"
            || !c.arguments.keywords.is_empty()
            || writes
                .roots
                .iter()
                .any(|&r| env.vars.contains_key(r) || env.local_fns.contains_key(r))
        {
            return Err(invalid());
        }
        let dc = if name == "cls" {
            if !matches!(f.decorator_list.as_slice(), [d] if matches!(&d.expression, py::Expr::Name(n) if n.id.as_str()=="classmethod"))
                || f.parameters
                    .iter()
                    .next()
                    .is_none_or(|p| p.name().as_str() != "cls")
                || self
                    .check_builtin(
                        module,
                        "classmethod",
                        env,
                        pm.line_index.line_of(c.range().start().to_usize()),
                    )
                    .is_err()
            {
                return Err(invalid());
            }
            env.current_cls.clone().ok_or_else(invalid)?
        } else {
            pm.require_unique(name)?;
            let Some(ResolvedSymbol::Class {
                module: def,
                stmt_idx,
            }) = self.loader.resolve_symbol(module, name)?
            else {
                return Err(self.err_node(
                    module,
                    c.range(),
                    "dataclasses.fields requires a static class reference",
                ));
            };
            let Type::Dataclass(dc) = self.register_class_type(&def, stmt_idx)? else {
                return Err(self.err_node(
                    module,
                    c.range(),
                    "dataclasses.fields requires a dataclass",
                ));
            };
            dc
        };
        if let Some(meta) = self.dataclass_meta.get(&dc)
            && let Some(owner) = self.loader.modules.get(&meta.module)
            && let Some(py::Stmt::ClassDef(class)) = owner.stmts.get(meta.class_stmt_idx)
            && plain_record(owner, class, meta)
        {
            return Ok(Some(
                meta.fields
                    .iter()
                    .map(|f| Expr::StrLit(f.py_name.clone()))
                    .collect(),
            ));
        }
        Err(self.err_node(
            module,
            c.range(),
            "dataclasses.fields requires a plain dataclass without inheritance",
        ))
    }
}
