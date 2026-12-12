//! Runtime typing.get_args on direct string Literal assignments. A PEP 695
//! type statement creates a TypeAliasType, whose runtime args differ.
use super::*;

fn imported(pm: &ParsedModule, node: &py::Expr, env: &LocalEnv, symbol: &str) -> bool {
    let root = match node {
        py::Expr::Attribute(a) => &a.value,
        other => other,
    };
    matches!(root, py::Expr::Name(n) if pm.require_unique(n.id.as_str()).is_ok())
        && pm.imported_call(node, env, "typing", symbol)
}

impl Lowerer {
    pub(super) fn literal_args(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let pm = self.loader.get(module);
        if !imported(pm, &call.func, env, "get_args") {
            return Ok(None);
        }
        let unsupported = || {
            VerifyError::new(
                "typing.get_args requires a direct string Literal or its assignment alias",
            )
        };
        let [arg] = call.arguments.args.as_ref() else {
            return Err(unsupported());
        };
        if !call.arguments.keywords.is_empty() {
            return Err(unsupported());
        }
        let globals = LocalEnv::default();
        let (pm, value, scope) = if let py::Expr::Name(n) = arg {
            let name = n.id.as_str();
            pm.require_unique(name)?;
            if env.vars.contains_key(name) || env.local_fns.contains_key(name) {
                return Err(unsupported());
            }
            let Some(
                ResolvedSymbol::TypeAlias {
                    module: owner,
                    stmt_idx,
                }
                | ResolvedSymbol::Constant {
                    module: owner,
                    stmt_idx,
                },
            ) = self.loader.resolve_symbol(module, name)?
            else {
                return Err(unsupported());
            };
            let pm = self.loader.get(&owner);
            let py::Stmt::Assign(a) = &pm.stmts[stmt_idx] else {
                return Err(unsupported());
            };
            let [py::Expr::Name(target)] = a.targets.as_slice() else {
                return Err(unsupported());
            };
            pm.require_unique(target.id.as_str())?;
            (pm, a.value.as_ref(), &globals)
        } else {
            (self.loader.get(module), arg, env)
        };
        let py::Expr::Subscript(sub) = value else {
            return Err(unsupported());
        };
        if !imported(pm, &sub.value, scope, "Literal") {
            return Err(unsupported());
        }
        let mut choices = Vec::new();
        for item in unpack_subscript_tuple(&sub.slice) {
            let py::Expr::StringLiteral(s) = item else {
                return Err(unsupported());
            };
            let choice = Expr::StrLit(s.value.to_str().to_owned());
            if !choices.contains(&choice) {
                choices.push(choice);
            }
        }
        if choices.is_empty() {
            return Err(unsupported());
        }
        Ok(Some((
            Expr::SeqLit(choices),
            Type::Seq(Box::new(Type::Str)),
        )))
    }
}
