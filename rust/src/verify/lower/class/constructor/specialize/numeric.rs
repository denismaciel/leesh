//! Only normalize numeric literals whose Python float conversion is exact.
//! The real-valued IR already contains this value, so no update is needed.
use super::*;

fn name(expr: &py::Expr) -> Option<&str> {
    Some(expr.as_name_expr()?.id.as_str())
}

pub(super) fn compare<T: Ord>(left: T, op: py::CmpOp, right: T) -> Option<bool> {
    Some(match op {
        py::CmpOp::Lt => left < right,
        py::CmpOp::LtE => left <= right,
        py::CmpOp::Gt => left > right,
        py::CmpOp::GtE => left >= right,
        py::CmpOp::Eq => left == right,
        py::CmpOp::NotEq => left != right,
        _ => return None,
    })
}

fn local_paths(loader: &ModuleLoader, module: &str) -> usize {
    let path = module.replace('.', "/");
    loader
        .src_roots
        .iter()
        .flat_map(|root| {
            [
                root.join(format!("{path}.py")),
                root.join(&path).join("__init__.py"),
            ]
        })
        .filter(|p| p.is_file())
        .count()
}

fn simple_raise(stmt: &py::Stmt) -> bool {
    matches!(stmt, py::Stmt::Raise(r)
        if r.cause.as_deref().is_none_or(|v| name(v).is_some())
        && matches!(r.exc.as_deref(), Some(py::Expr::Call(c))
            if name(&c.func) == Some("ValueError")
            && c.arguments.keywords.is_empty()
            && matches!(c.arguments.args.as_ref(), [] | [py::Expr::StringLiteral(_)])))
}

// A checked wrapper may guard the conversion with isinstance and translate
// OverflowError. Both error paths are unreachable for exact small integers.
// Constrain even dead code to exclude yield and local builtin rebinding.
fn float_wrapper(loader: &ModuleLoader, module: &ParsedModule, symbol: &str) -> Option<()> {
    module.require_unique(symbol).ok()?;
    let py::Stmt::FunctionDef(f) = &module.stmts[*module.functions.get(symbol)?] else {
        return None;
    };
    let p = &f.parameters;
    let [param] = p.args.as_slice() else {
        return None;
    };
    let input = param.parameter.name.as_str();
    if f.is_async
        || f.type_params.is_some()
        || !f.decorator_list.is_empty()
        || !p.posonlyargs.is_empty()
        || !p.kwonlyargs.is_empty()
        || p.vararg.is_some()
        || p.kwarg.is_some()
        || param.default.is_some()
        || input == "float"
        || !builtin(module, "float")
    {
        return None;
    }
    let body = match f.body.as_ref() {
        [py::Stmt::If(branch), error]
            if branch.elif_else_clauses.is_empty() && simple_raise(error) =>
        {
            let py::Expr::Call(test) = branch.test.as_ref() else {
                return None;
            };
            let [value, py::Expr::Tuple(kinds)] = test.arguments.args.as_ref() else {
                return None;
            };
            if name(&test.func) != Some("isinstance")
                || !test.arguments.keywords.is_empty()
                || name(value) != Some(input)
                || !builtin(module, "isinstance")
                || input == "isinstance"
            {
                return None;
            }
            // The IR can erase int, float or Decimal to a real. Require the
            // wrapper to accept every possible original numeric class.
            let mut accepted = HashSet::new();
            for kind in &kinds.elts {
                let key = name(kind)?;
                if key == input {
                    return None;
                }
                module.require_unique(key).ok()?;
                if matches!(key, "int" | "str" | "float") && builtin(module, key) {
                    accepted.insert(key);
                } else if module.imports.get(key).is_some_and(|i| {
                    i.module == "decimal"
                        && i.name == "Decimal"
                        && local_paths(loader, "decimal") == 0
                }) {
                    accepted.insert("Decimal");
                } else {
                    return None;
                }
            }
            if !["int", "float", "Decimal"]
                .iter()
                .all(|k| accepted.contains(k))
            {
                return None;
            }
            &branch.body
        }
        _ => &f.body,
    };
    let body = if let [py::Stmt::Try(t)] = body.as_ref() {
        let [py::ExceptHandler::ExceptHandler(h)] = t.handlers.as_slice() else {
            return None;
        };
        if !t.finalbody.is_empty()
            || !t.orelse.is_empty()
            || t.is_star
            || h.type_.as_deref().and_then(name) != Some("OverflowError")
            || h.name.as_ref().is_some_and(|n| {
                matches!(
                    n.as_str(),
                    "float" | "isinstance" | "int" | "str" | "Decimal"
                ) || module.imports.contains_key(n.as_str())
            })
            || !matches!(h.body.as_ref(),[error] if simple_raise(error))
        {
            return None;
        }
        &t.body
    } else {
        body
    };
    let [py::Stmt::Return(r)] = body.as_ref() else {
        return None;
    };
    let py::Expr::Call(call) = r.value.as_deref()? else {
        return None;
    };
    (name(&call.func) == Some("float")
        && call.arguments.keywords.is_empty()
        && matches!(call.arguments.args.as_ref(), [arg] if name(arg) == Some(input)))
    .then_some(())
}

impl Path<'_, '_> {
    pub(super) fn check_number(&mut self, arg: &py::Expr) -> Option<i64> {
        let (field, Type::Option(t)) = self.ctx.field(arg)? else {
            return None;
        };
        let Expr::Some(value) = self.value(arg)? else {
            return None;
        };
        let Expr::IntToReal(integer) = value.as_ref() else {
            return None;
        };
        let Expr::IntLit(n) = integer.as_ref() else {
            return None;
        };
        let n = *n;
        if **t != Type::Real
            || n.unsigned_abs() > 1 << 53
            || !self.ctx.unshadowed("float")
            || name(self.optional_annotation(&self.ctx.data_field(arg)?.py_name)?) != Some("float")
        {
            return None;
        }
        self.steps.push(Step::Check(format!(
            "{field}.Some? && {field}.value == {n}.0"
        )));
        Some(n)
    }

    pub(super) fn normalize_float(
        &mut self,
        key: &str,
        factory: &str,
        call: &py::ExprCall,
    ) -> Option<()> {
        let [arg] = call.arguments.args.as_ref() else {
            return None;
        };
        if self.ctx.data_field(arg)?.py_name != key || !call.arguments.keywords.is_empty() {
            return None;
        }
        self.check_number(arg)?;
        let module = self.ctx.module;
        module.require_unique(factory).ok()?;
        let loader = &self.lowerer.loader;
        if let Some(import) = module.imports.get(factory) {
            if local_paths(loader, &import.module) != 1 {
                return None;
            }
            if let Some(target) = loader.modules.get(&import.module) {
                float_wrapper(loader, target, &import.name)?;
            } else {
                // Reachable guards can reference a helper absent from the
                // ordinary call graph. Parse it with the same workspace roots.
                let mut local =
                    ModuleLoader::new(loader.src_roots.clone(), loader.workspace_root.clone());
                local.load_module(&import.module).ok()?;
                float_wrapper(loader, local.modules.get(&import.module)?, &import.name)?;
            }
        } else if factory != "float" || !builtin(module, "float") {
            float_wrapper(loader, module, factory)?;
        }
        Some(())
    }

    pub(super) fn finite_test(
        &self,
        scope: &Scope,
        filtered: &HashMap<String, Vec<i64>>,
        call: &py::ExprCall,
    ) -> Option<bool> {
        let [py::Expr::Generator(genr)] = call.arguments.args.as_ref() else {
            return None;
        };
        let [comp] = genr.generators.as_slice() else {
            return None;
        };
        let py::Expr::Call(test) = genr.elt.as_ref() else {
            return None;
        };
        let py::Expr::Attribute(method) = test.func.as_ref() else {
            return None;
        };
        let math = name(&method.value)?;
        let item = name(&comp.target)?;
        let module = self.ctx.module;
        module.require_unique(math).ok()?;
        if name(&call.func) != Some("all")
            || !self.ctx.unshadowed("all")
            || scope.locals.contains("all")
            || !call.arguments.keywords.is_empty()
            || comp.is_async
            || !comp.ifs.is_empty()
            || !filtered.contains_key(name(&comp.iter)?)
            || method.attr.as_str() != "isfinite"
            || math == "self"
            || math == item
            || scope.locals.contains(math)
            || module.module_imports.get(math)?.as_str() != "math"
            || local_paths(&self.lowerer.loader, "math") != 0
            || !test.arguments.keywords.is_empty()
            || !matches!(test.arguments.args.as_ref(), [v] if name(v) == Some(item))
        {
            return None;
        }
        // Every element came from check_number. The exact integer range
        // is finite in binary64, even if the filtered list was empty.
        Some(true)
    }
}

pub(super) fn item(
    filtered: &HashMap<String, Vec<i64>>,
    subscript: &py::ExprSubscript,
) -> Option<i64> {
    let py::Expr::NumberLiteral(index) = subscript.slice.as_ref() else {
        return None;
    };
    let py::Number::Int(i) = &index.value else {
        return None;
    };
    filtered
        .get(name(&subscript.value)?)?
        .get(i.to_string().parse::<usize>().ok()?)
        .copied()
}
