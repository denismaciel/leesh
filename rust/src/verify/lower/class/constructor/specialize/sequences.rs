//! Preserve the reference to the original constant in the record. Only
//! specialize length guards when its immutable literal origin is unambiguous.
use super::*;

struct Global<'a>(&'a str, bool);

impl<'a> Visitor<'a> for Global<'_> {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        if let py::Stmt::Global(g) = stmt
            && g.names.iter().any(|n| n.as_str() == self.0)
        {
            self.1 = true;
        } else {
            visitor::walk_stmt(self, stmt);
        }
    }
}

fn unique(module: &ParsedModule, name: &str) -> Option<()> {
    module.require_unique(name).ok()?;
    let mut global = Global(name, false);
    global.visit_body(&module.stmts);
    (!global.1).then_some(())
}

fn origin<'a>(
    ctx: &'a GuardContext<'_>,
    lowerer: &'a Lowerer,
    id: &'a str,
) -> Option<(&'a ParsedModule, &'a str)> {
    let caller = ctx.caller;
    unique(caller, id)?;
    if let Some(import) = caller.imports.get(id) {
        let module = lowerer.loader.modules.get(&import.module)?;
        unique(module, &import.name)?;
        Some((module, import.name.as_str()))
    } else {
        Some((caller, id))
    }
}

impl Path<'_, '_> {
    pub(super) fn literal_length(&mut self, arg: &py::Expr) -> Option<usize> {
        let Expr::Some(inner) = self.value(arg)? else {
            return None;
        };
        let id = match inner.as_ref() {
            Expr::SeqLit(items) => {
                // A fixed tuple coerced to a sequence is emitted as
                // [C.0, C.1, ...]. Reject ambiguous bindings here too.
                for item in items {
                    if let Expr::TupleIndex { target, .. } = item
                        && let Expr::Var(id) = target.as_ref()
                        && !self.ctx.env.has_dafny_name(id)
                    {
                        origin(self.ctx, self.lowerer, id)?;
                    }
                }
                return Some(items.len());
            }
            Expr::Var(id) => id.as_str(),
            _ => return None,
        };
        // Parameters, locals and constants share the same IR variable node.
        if self.ctx.env.has_dafny_name(id)
            || self.ctx.env.vars.contains_key(id)
            || self.ctx.env.local_fns.contains_key(id)
        {
            return None;
        }
        let (module, key) = origin(self.ctx, self.lowerer, id)?;
        let stmt = &module.stmts[*module.constants.get(key)?];
        let value = match stmt {
            py::Stmt::Assign(a) if a.targets.len() == 1 => a.value.as_ref(),
            py::Stmt::AnnAssign(a) => a.value.as_deref()?,
            _ => return None,
        };
        if matches!(value, py::Expr::List(_)) {
            self.ctx.refusal = Some(format!(
                "cannot assume the contents of mutable module list `{key}`"
            ));
            return None;
        }
        let py::Expr::Tuple(literal) = value else {
            return None;
        };
        let mut candidates = self.lowerer.constants.iter().filter(|c| c.name == id);
        let constant = candidates.next()?;
        let location = constant.loc.as_ref()?;
        let Expr::SeqLit(items) = &constant.value else {
            return None;
        };
        let (_, Type::Option(field)) = self.ctx.field(arg)? else {
            return None;
        };
        if candidates.next().is_some()
            || location.path != module.display_path
            || location.line != module.line_index.line_of(stmt.range().start().to_usize())
            || constant.ty != **field
            || items.len() != literal.elts.len()
            || !items
                .iter()
                .all(|v| matches!(v, Expr::BoolLit(_) | Expr::IntLit(_) | Expr::StrLit(_)))
            || !literal.elts.iter().all(|v| {
                matches!(
                    v,
                    py::Expr::BooleanLiteral(_)
                        | py::Expr::NumberLiteral(_)
                        | py::Expr::StringLiteral(_)
                )
            })
        {
            return None;
        }
        Some(items.len())
    }
}
