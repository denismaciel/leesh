//! Exception constructors that retain keyword context and literal class metadata.
use super::*;

#[derive(Default)]
pub(super) struct Context {
    metadata: Vec<(String, Type, Expr)>,
    default: Option<String>,
    member: Option<(String, String, String)>,
}

// The value occupies exactly one typed slot. Sequences preserve keyword order.
fn context_entry(key: String, ty: &Type, value: Expr) -> Option<Expr> {
    let slot = match ty {
        Type::Str => 1,
        Type::Int => 2,
        Type::Bool => 3,
        Type::Seq(inner) if **inner == Type::Str => 4,
        _ => return None,
    };
    let mut entry = vec![Expr::NoneLit; 5];
    entry[0] = Expr::StrLit(key);
    entry[slot] = Expr::Some(Box::new(value));
    Some(Expr::TupleLit(entry))
}

fn metadata(stmt: &py::Stmt) -> Option<(String, Type, Expr)> {
    let (key, ann, value) = match stmt {
        py::Stmt::Assign(a) if a.targets.len() == 1 => (&a.targets[0], None, a.value.as_ref()),
        py::Stmt::AnnAssign(a) => (
            a.target.as_ref(),
            Some(expr_path(&a.annotation)?),
            a.value.as_deref()?,
        ),
        _ => return None,
    };
    let py::Expr::Name(key) = key else {
        return None;
    };
    let name = key.id.as_str();
    if name.starts_with('_')
        || matches!(
            name,
            "args" | "context" | "with_traceback" | "add_note" | "to_dict" | "super"
        )
    {
        return None;
    }
    let (expected, ty, value) = match value {
        py::Expr::StringLiteral(s) => ("str", Type::Str, Expr::StrLit(s.value.to_str().into())),
        py::Expr::BooleanLiteral(b) => ("bool", Type::Bool, Expr::BoolLit(b.value)),
        py::Expr::NumberLiteral(n) => {
            let py::Number::Int(i) = &n.value else {
                return None;
            };
            ("int", Type::Int, Expr::IntLit(i.as_i64()?))
        }
        _ => return None,
    };
    if ann.is_some_and(|a| a != expected) {
        return None;
    }
    Some((name.into(), ty, value))
}

fn matches_function(stmt: &py::Stmt, source: &str) -> bool {
    let Ok(parsed) = ruff_python_parser::parse_module(source) else {
        return false;
    };
    parsed.syntax().body.len() == 1
        && ComparableStmt::from(stmt) == ComparableStmt::from(&parsed.syntax().body[0])
}

// Check the complete constructor, including forwarding order. The enum and
// parameter tokens below come only from parsed identifiers, never source text.
pub(super) fn context_class(
    module: &ParsedModule,
    c: &py::StmtClassDef,
    parent: Option<Box<Context>>,
) -> Option<Context> {
    let root = parent.is_none();
    let mut spec = *parent.unwrap_or_default();
    let mut names = HashSet::new();
    if !["super", "str", "object", "bool", "int", "dict"]
        .iter()
        .all(|n| builtin(module, n))
    {
        return None;
    }
    for stmt in &c.body {
        if matches!(stmt, py::Stmt::Pass(_)) || is_docstring_stmt(stmt) {
            continue;
        }
        let py::Stmt::FunctionDef(f) = stmt else {
            let item = metadata(stmt)?;
            if spec
                .member
                .as_ref()
                .is_some_and(|(key, _, _)| key == &item.0)
            {
                return None;
            }
            if !names.insert(item.0.clone()) {
                return None;
            }
            spec.metadata.retain(|(n, _, _)| n != &item.0);
            spec.metadata.push(item);
            continue;
        };
        if !names.insert(f.name.to_string()) {
            return None;
        }
        let mut stmt = stmt.clone();
        let py::Stmt::FunctionDef(f) = &mut stmt else {
            unreachable!()
        };
        if f.body.first().is_some_and(is_docstring_stmt) {
            f.body.remove(0);
        }
        if f.name.as_str() == "to_dict"
            && matches_function(
                &stmt,
                r#"def to_dict(self) -> dict[str, object]:
    return {"error_code": self.error_code, "message": str(self), "context": self.context}
"#,
            )
        {
            continue;
        }
        if root {
            if !matches_function(
                &stmt,
                "def __init__(self, message: str, **context: object) -> None:\n    super().__init__(message)\n    self.context = context",
            ) {
                return None;
            }
            continue;
        }
        let py::Stmt::FunctionDef(f) = &mut stmt else {
            unreachable!()
        };
        if spec.member.is_some() {
            return None;
        }
        if let [_, param] = f.parameters.args.as_mut_slice() {
            spec.default = match param.default.take().as_deref() {
                Some(py::Expr::StringLiteral(s)) => Some(s.value.to_str().into()),
                None => None,
                _ => return None,
            };
            if !matches_function(
                &stmt,
                "def __init__(self, message: str, **context: object) -> None:\n    super().__init__(message, **context)",
            ) {
                return None;
            }
        } else {
            let [_, param, _] = f.parameters.args.as_slice() else {
                return None;
            };
            let py::Expr::Name(annotation) = param.parameter.annotation.as_deref()? else {
                return None;
            };
            let enum_name = annotation.id.to_string();
            let key = param.parameter.name.to_string();
            if enum_name.starts_with("__")
                || key.starts_with('_')
                || matches!(
                    key.as_str(),
                    "args"
                        | "self"
                        | "message"
                        | "context"
                        | "super"
                        | "add_note"
                        | "with_traceback"
                        | "to_dict"
                )
                || spec.metadata.iter().any(|(name, _, _)| name == &key)
                || !matches_function(
                    &stmt,
                    &format!(
                        "def __init__(self, {key}: {enum_name}, message: str) -> None:\n    super().__init__(message, {key}={key}.value)\n    self.{key} = {key}"
                    ),
                )
            {
                return None;
            }
            spec.member = Some((key, module.module_name.clone(), enum_name));
            spec.default = None;
        }
    }
    if root && !names.contains("__init__") {
        return None;
    }
    Some(spec)
}

impl Lowerer {
    fn context_member(
        &mut self,
        module: &str,
        env: &LocalEnv,
        spec: (String, String, String),
        arg: &py::Expr,
    ) -> Result<(Expr, Expr), VerifyError> {
        let (key, owner, alias) = spec;
        let error = self.err_node(module, arg.range(), "unsupported exception enum payload");
        let bad = || error.clone();
        self.loader.get(&owner).require_unique(&alias)?;
        let Some(ResolvedSymbol::Class {
            module: def,
            stmt_idx,
        }) = self.loader.resolve_symbol(&owner, &alias)?
        else {
            return Err(bad());
        };
        let origin = self.loader.get(&def);
        let py::Stmt::ClassDef(c) = &origin.stmts[stmt_idx] else {
            unreachable!()
        };
        origin.require_unique(c.name.as_str())?;
        let class = format!("{def}.{}", c.name);
        let members = enum_members(origin, stmt_idx).ok_or_else(bad)?;
        if members.is_empty() || members.contains_key("value") {
            return Err(bad());
        }
        if let py::Expr::Attribute(a) = arg
            && let py::Expr::Name(n) = a.value.as_ref()
        {
            let base = n.id.as_str();
            self.loader.get(module).require_unique(base)?;
            if env.vars.contains_key(base)
                || env.local_fns.contains_key(base)
                || !members.contains_key(a.attr.as_str())
                || !matches!(
                    self.loader.resolve_symbol(module,base)?,
                    Some(ResolvedSymbol::Class{module:m,stmt_idx:i}) if m==def&&i==stmt_idx
                )
            {
                return Err(bad());
            }
        }
        let (value, ty) = self.lower_expr(module, arg, env, None)?;
        let Type::Enum(name) = ty else {
            return Err(bad());
        };
        if !self
            .enum_meta
            .get(&name)
            .is_some_and(|meta| meta.module == def && meta.class_stmt_idx == stmt_idx)
        {
            return Err(bad());
        }
        let decl = &mut self.enums[self.enum_indices[&name]];
        decl.emit_value_fn = true;
        let mut arms = Vec::new();
        for (ctor, raw) in &decl.members {
            let (member, _) = members.iter().find(|(_, s)| *s == raw).ok_or_else(bad)?;
            arms.push((
                MatchPattern::Ctor(ctor.clone()),
                Expr::StrLit(member.clone()),
            ));
        }
        let member = Expr::Match {
            scrutinee: Box::new(value.clone()),
            arms,
        };
        let raw = Expr::EnumValue {
            enum_name: name,
            expr: Box::new(value),
        };
        let context = context_entry(key.clone(), &Type::Str, raw.clone()).ok_or_else(bad)?;
        let payload = Expr::Some(Box::new(Expr::TupleLit(vec![
            Expr::StrLit(key),
            Expr::StrLit(class),
            member,
            raw,
        ])));
        Ok((payload, context))
    }

    pub(super) fn context_error(
        &mut self,
        module: &str,
        env: &LocalEnv,
        class: String,
        spec: Context,
        call: &py::Arguments,
    ) -> Result<Expr, VerifyError> {
        let error = self.err_node(
            module,
            call.range(),
            "unsupported exception payload or context",
        );
        let bad = || error.clone();
        let mut context = Vec::new();
        let mut payload = Expr::NoneLit;
        let message = if let Some(member) = spec.member {
            let [arg, message] = call.args.as_ref() else {
                return Err(bad());
            };
            if !call.keywords.is_empty() {
                return Err(bad());
            }
            let (data, entry) = self.context_member(module, env, member, arg)?;
            payload = data;
            context.push(entry);
            Some(message)
        } else {
            match call.args.as_ref() {
                [] => None,
                [message] => Some(message),
                _ => return Err(bad()),
            }
        };
        let message = if let Some(message) = message {
            let (msg, ty) = self.lower_expr(module, message, env, Some(&Type::Str))?;
            if ty != Type::Str {
                return Err(bad());
            }
            msg
        } else {
            Expr::StrLit(spec.default.ok_or_else(bad)?)
        };
        let mut names = HashSet::new();
        for kw in &call.keywords {
            let key = kw.arg.as_ref().ok_or_else(bad)?.as_str();
            if matches!(key, "message" | "self") || !names.insert(key) {
                return Err(bad());
            }
            let (value, ty) = self.lower_expr(module, &kw.value, env, None)?;
            context.push(context_entry(key.into(), &ty, value).ok_or_else(bad)?);
        }
        let metadata = spec
            .metadata
            .into_iter()
            .map(|(key, ty, value)| context_entry(key, &ty, value).ok_or_else(bad))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Expr::Err(Box::new(Expr::DataclassCtor {
            type_name: CONTEXT_FAMILY.into(),
            qualified: false,
            args: vec![
                message,
                Expr::StrLit(class),
                Expr::BoolLit(true),
                Expr::SeqLit(vec![]),
                payload,
                Expr::SeqLit(context),
                Expr::SeqLit(metadata),
            ],
        })))
    }
}
