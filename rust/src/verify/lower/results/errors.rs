//! Preserve concrete exception identity and constructor arguments in Python results.
use super::*;
use py::comparable::ComparableStmt;

struct Exception {
    class: String,
    payload: Payload,
}

enum Payload {
    Context(Box<Context>),
    Message,
    Pairs,
    Enum(Box<EnumPayload>),
}

// Only evaluate a closed constructor over a statically known string enum.
// Preserve both enum identity and value, including when two members select
// the same message.
struct EnumPayload {
    module: String,
    index: usize,
    class: String,
    field: String,
    members: HashMap<String, String>,
    expected: String,
    yes: String,
    no: String,
}

fn enum_members(module: &ParsedModule, index: usize) -> Option<HashMap<String, String>> {
    let py::Stmt::ClassDef(c) = &module.stmts[index] else {
        return None;
    };
    let [py::Expr::Name(base)] = c.bases() else {
        return None;
    };
    let base = base.id.as_str();
    module.require_unique(base).ok()?;
    let import = module.imports.get(base)?;
    if import.module != "enum"
        || !matches!(import.name.as_str(), "StrEnum" | "Enum")
        || !c.keywords().is_empty()
        || !c.decorator_list.is_empty()
        || c.type_params.is_some()
    {
        return None;
    }
    let mut members = HashMap::new();
    let mut values = HashSet::new();
    for stmt in &c.body {
        if is_docstring_stmt(stmt) {
            continue;
        }
        let py::Stmt::Assign(a) = stmt else {
            return None;
        };
        let ([py::Expr::Name(name)], py::Expr::StringLiteral(value)) =
            (a.targets.as_slice(), a.value.as_ref())
        else {
            return None;
        };
        let name = name.id.as_str();
        let value = value.value.to_str();
        if name.starts_with('_')
            || name == "mro"
            || !values.insert(value)
            || members.insert(name.into(), value.into()).is_some()
        {
            return None;
        }
    }
    Some(members)
}

fn enum_constructor(module: &ParsedModule, stmt: &py::Stmt) -> Option<EnumPayload> {
    let py::Stmt::FunctionDef(f) = stmt else {
        return None;
    };
    let params = &f.parameters;
    let [this, param] = params.args.as_slice() else {
        return None;
    };
    let py::Expr::Name(annotation) = param.parameter.annotation.as_deref()? else {
        return None;
    };
    let class = annotation.id.as_str();
    let arg = param.parameter.name.as_str();
    if f.name.as_str() != "__init__"
        || f.is_async
        || f.type_params.is_some()
        || !f.decorator_list.is_empty()
        || !matches!(f.returns.as_deref(), None | Some(py::Expr::NoneLiteral(_)))
        || !params.posonlyargs.is_empty()
        || !params.kwonlyargs.is_empty()
        || params.vararg.is_some()
        || params.kwarg.is_some()
        || this.parameter.name.as_str() != "self"
        || this.parameter.annotation.is_some()
        || this.default.is_some()
        || param.default.is_some()
        || matches!(arg, "self" | "super" | "__class__")
        || matches!(class, "self" | "super")
        || class.starts_with("__")
        || class == arg
    {
        return None;
    }
    let [py::Stmt::Assign(store), py::Stmt::Expr(init)] = f.body.as_slice() else {
        return None;
    };
    let [py::Expr::Attribute(field)] = store.targets.as_slice() else {
        return None;
    };
    let attr = field.attr.as_str();
    if attr.starts_with('_')
        || matches!(attr, "args" | "add_note" | "with_traceback")
        || expr_path(&field.value).as_deref() != Some("self")
        || expr_path(&store.value).as_deref() != Some(arg)
    {
        return None;
    }
    let py::Expr::Call(call) = init.value.as_ref() else {
        return None;
    };
    let py::Expr::Attribute(method) = call.func.as_ref() else {
        return None;
    };
    let py::Expr::Call(parent) = method.value.as_ref() else {
        return None;
    };
    if method.attr.as_str() != "__init__"
        || expr_path(&parent.func).as_deref() != Some("super")
        || !parent.arguments.is_empty()
        || !call.arguments.keywords.is_empty()
    {
        return None;
    }
    let [py::Expr::If(choice)] = call.arguments.args.as_ref() else {
        return None;
    };
    let (py::Expr::Compare(test), py::Expr::StringLiteral(yes), py::Expr::StringLiteral(no)) = (
        choice.test.as_ref(),
        choice.body.as_ref(),
        choice.orelse.as_ref(),
    ) else {
        return None;
    };
    let [left, py::Expr::Attribute(member)] = test.operands.as_ref() else {
        return None;
    };
    if !matches!(test.ops.as_ref(), [py::CmpOp::Eq | py::CmpOp::Is])
        || expr_path(left).as_deref() != Some(arg)
        || expr_path(&member.value).as_deref() != Some(class)
    {
        return None;
    }
    module.require_unique(class).ok()?;
    let index = *module.classes.get(class)?;
    let members = enum_members(module, index)?;
    members.get(member.attr.as_str())?;
    Some(EnumPayload {
        module: module.module_name.clone(),
        index,
        class: format!("{}.{class}", module.module_name),
        field: attr.into(),
        members,
        expected: member.attr.to_string(),
        yes: yes.value.to_str().into(),
        no: no.value.to_str().into(),
    })
}

const CONTEXT_FAMILY: &str = "PythonException";

mod context;
use context::{Context, context_class};

fn builtin(module: &ParsedModule, name: &str) -> bool {
    module.require_unique(name).is_ok()
        && !module.functions.contains_key(name)
        && !module.classes.contains_key(name)
        && !module.constants.contains_key(name)
        && !module.imports.contains_key(name)
        && !module.module_imports.contains_key(name)
        && !module.type_aliases.contains_key(name)
}

// Compare syntax trees, including the complete constructor body, not
// textual snippets. Any extra calls, assignments or decorators are rejected.
fn pair_constructor(stmt: &py::Stmt) -> bool {
    let source = r#"def __init__(self, errors: tuple[tuple[str, str], ...]) -> None:
    super().__init__("; ".join(f"{path}: {message}" if path else message for path, message in errors))
    self.errors = errors
"#;
    let Ok(parsed) = ruff_python_parser::parse_module(source) else {
        return false;
    };
    ComparableStmt::from(stmt) == ComparableStmt::from(&parsed.syntax().body[0])
}

fn literal_errors(expr: &py::Expr) -> Option<(Expr, Vec<Expr>)> {
    let py::Expr::Tuple(items) = expr else {
        return None;
    };
    let mut messages = Vec::new();
    let mut details = Vec::new();
    for item in &items.elts {
        let py::Expr::Tuple(pair) = item else {
            return None;
        };
        let [
            py::Expr::StringLiteral(path),
            py::Expr::StringLiteral(message),
        ] = pair.elts.as_slice()
        else {
            return None;
        };
        let path = path.value.to_str();
        let message = message.value.to_str();
        messages.push(if path.is_empty() {
            message.to_string()
        } else {
            format!("{path}: {message}")
        });
        details.push(Expr::TupleLit(vec![
            Expr::StrLit(path.into()),
            Expr::StrLit(message.into()),
        ]));
    }
    Some((Expr::StrLit(messages.join("; ")), details))
}

impl Lowerer {
    fn exception_class(
        &mut self,
        module: &str,
        name: &str,
    ) -> Result<Option<Exception>, VerifyError> {
        self.exception_base(module, name, &mut HashSet::new())
    }

    fn exception_base(
        &mut self,
        module: &str,
        name: &str,
        seen: &mut HashSet<(String, usize)>,
    ) -> Result<Option<Exception>, VerifyError> {
        let pm = self.loader.get(module);
        if name == "ValueError" {
            if !builtin(pm, name) {
                return Err(VerifyError::new(format!("{module}: shadowed ValueError")));
            }
            return Ok(Some(Exception {
                class: "builtins.ValueError".into(),
                payload: Payload::Message,
            }));
        }
        let Some(ResolvedSymbol::Class {
            module: def,
            stmt_idx,
        }) = self.loader.resolve_symbol(module, name)?
        else {
            return Ok(None);
        };
        if !seen.insert((def.clone(), stmt_idx)) {
            return Err(VerifyError::new(format!(
                "{module}: cyclic exception hierarchy"
            )));
        }
        let py::Stmt::ClassDef(c) = &self.loader.get(&def).stmts[stmt_idx] else {
            unreachable!()
        };
        let [py::Expr::Name(base)] = c.bases() else {
            return Err(self.err_node(
                &def,
                c.name.range(),
                "unsupported exception hierarchy: expected a single named base such as ValueError",
            ));
        };
        let base = base.id.to_string();
        let root = base == "Exception" && builtin(self.loader.get(&def), "Exception");
        let parent = if root {
            None
        } else {
            self.exception_base(&def, &base, seen)?
        };
        if !root && parent.is_none() {
            return Ok(None);
        }
        let origin = self.loader.get(&def);
        let py::Stmt::ClassDef(c) = &origin.stmts[stmt_idx] else {
            unreachable!()
        };
        self.loader.get(module).require_unique(name)?;
        origin.require_unique(c.name.as_str())?;
        let unsupported = || {
            self.err_node(
                &def,
                c.name.range(),
                "unsupported ValueError subclass constructor",
            )
        };
        if !c.keywords().is_empty() || !c.decorator_list.is_empty() || c.type_params.is_some() {
            return Err(unsupported());
        }
        let mut payload = match parent.map(|p| p.payload) {
            ctx @ (None | Some(Payload::Context(_))) => {
                let inherited = if let Some(Payload::Context(spec)) = ctx {
                    Some(spec)
                } else {
                    None
                };
                if root
                    && !c.body.iter().any(
                        |s| matches!(s,py::Stmt::FunctionDef(f) if f.name.as_str()=="__init__"),
                    )
                {
                    return Ok(None);
                }
                let data = context_class(origin, c, inherited).ok_or_else(|| {
                    self.err_node(
                        &def,
                        c.name.range(),
                        "unsupported exception context constructor",
                    )
                })?;
                return Ok(Some(Exception {
                    class: format!("{def}.{}", c.name),
                    payload: Payload::Context(Box::new(data)),
                }));
            }
            Some(other) => other,
        };
        for stmt in &c.body {
            if matches!(stmt, py::Stmt::Pass(_)) || is_docstring_stmt(stmt) {
                continue;
            }
            if !matches!(payload, Payload::Message) || !builtin(origin, "super") {
                return Err(unsupported());
            }
            payload = if pair_constructor(stmt) {
                Payload::Pairs
            } else {
                Payload::Enum(Box::new(
                    enum_constructor(origin, stmt).ok_or_else(unsupported)?,
                ))
            };
        }
        Ok(Some(Exception {
            class: format!("{def}.{}", c.name),
            payload,
        }))
    }

    pub(in crate::verify::lower) fn result_error_family<'a>(
        &self,
        names: &'a [String],
    ) -> Option<&'a str> {
        // Context records can carry a full direct ValueError payload, in either raise order.
        if self.python_mode && names.iter().any(|name| name == CONTEXT_FAMILY) {
            Some(CONTEXT_FAMILY)
        } else {
            names.first().map(String::as_str)
        }
    }

    pub(in crate::verify::lower) fn error_family(
        &mut self,
        module: &str,
        name: String,
    ) -> Result<String, VerifyError> {
        if self.python_mode
            && let Some(kind) = self.exception_class(module, &name)?
        {
            Ok(if matches!(kind.payload, Payload::Context(_)) {
                CONTEXT_FAMILY
            } else {
                "ValueError"
            }
            .into())
        } else {
            Ok(name)
        }
    }

    pub(in crate::verify::lower) fn error_fields(&self, name: &str) -> Vec<DataclassField> {
        let field = |name: &str, ty: Type| DataclassField {
            name: name.into(),
            py_name: name.into(),
            ty,
            default: None,
        };
        let mut fields = vec![field("message", Type::Str)];
        if self.python_mode && matches!(name, "ValueError" | CONTEXT_FAMILY) {
            fields.extend([
                field("exception_class", Type::Str),
                field("has_argument", Type::Bool),
                field(
                    "errors",
                    Type::Seq(Box::new(Type::Tuple(vec![Type::Str, Type::Str]))),
                ),
                field(
                    "enum_payload",
                    Type::Option(Box::new(Type::Tuple(vec![Type::Str; 4]))),
                ),
            ]);
        }
        if self.python_mode && name == CONTEXT_FAMILY {
            let option = |ty| Type::Option(Box::new(ty));
            let entries = Type::Seq(Box::new(Type::Tuple(vec![
                Type::Str,
                option(Type::Str),
                option(Type::Int),
                option(Type::Bool),
                option(Type::Seq(Box::new(Type::Str))),
            ])));
            fields.extend([
                field("context", entries.clone()),
                field("metadata", entries),
            ]);
        }
        fields
    }

    pub(in crate::verify::lower) fn value_error(
        &self,
        class: String,
        message: Option<Expr>,
        details: Vec<Expr>,
    ) -> Expr {
        self.build_value_error("ValueError", class, message, details, Expr::NoneLit)
    }

    fn build_value_error(
        &self,
        family: &str,
        class: String,
        message: Option<Expr>,
        details: Vec<Expr>,
        payload: Expr,
    ) -> Expr {
        let supplied = message.is_some();
        let mut args = vec![message.unwrap_or_else(|| Expr::StrLit(String::new()))];
        if self.python_mode {
            args.extend([
                Expr::StrLit(class),
                Expr::BoolLit(supplied),
                Expr::SeqLit(details),
                payload,
            ]);
        }
        if family == CONTEXT_FAMILY {
            args.extend([Expr::SeqLit(vec![]), Expr::SeqLit(vec![])]);
        }
        Expr::Err(Box::new(Expr::DataclassCtor {
            type_name: family.into(),
            qualified: false,
            args,
        }))
    }

    pub(in crate::verify::lower) fn python_exception(
        &mut self,
        module: &str,
        raise: &py::StmtRaise,
        env: &LocalEnv,
        err_type: &str,
    ) -> Result<Option<Expr>, VerifyError> {
        let location = self.err_node(
            module,
            raise.range(),
            "unsupported ValueError constructor or payload",
        );
        let bad = || location.clone();
        let (target, args) = match raise.exc.as_deref() {
            Some(py::Expr::Call(c)) => (c.func.as_ref(), Some(&c.arguments)),
            Some(expr) => (expr, None),
            None if matches!(err_type, "ValueError" | CONTEXT_FAMILY) => return Err(bad()),
            None => return Ok(None),
        };
        let py::Expr::Name(n) = target else {
            return Err(self.err_node(
                module,
                raise.range(),
                "expected a named exception constructor",
            ));
        };
        let name = n.id.as_str();
        let kind = self.exception_class(module, name)?;
        if kind.is_none() && name == CONTEXT_FAMILY {
            return Err(bad());
        }
        let family = match &kind {
            Some(Exception {
                payload: Payload::Context(_),
                ..
            }) => CONTEXT_FAMILY,
            Some(_) if err_type == CONTEXT_FAMILY => CONTEXT_FAMILY,
            Some(_) => "ValueError",
            None => name,
        };
        if sanitize_ident(family) != err_type {
            return Err(self.err_node(module, raise.range(), format!(
                "cannot represent mixed exception families `{err_type}` and `{family}` in one result"
            )));
        }
        let Some(kind) = kind else {
            // The legacy exception model has a single message field. Never
            // discard the remaining arguments or a chained cause.
            if args.is_some_and(|a| a.args.len() > 1 || !a.keywords.is_empty())
                || raise.cause.is_some()
                || env.vars.contains_key(name)
                || env.local_fns.contains_key(name)
            {
                return Err(self.err_node(
                    module,
                    raise.range(),
                    "unsupported exception payload or cause",
                ));
            }
            return Ok(None);
        };
        if env.vars.contains_key(name) || env.local_fns.contains_key(name) || raise.cause.is_some()
        {
            return Err(bad());
        }
        if let Payload::Context(spec) = kind.payload {
            return self
                .context_error(module, env, kind.class, *spec, args.ok_or_else(bad)?)
                .map(Some);
        }
        if args.is_some_and(|a| !a.keywords.is_empty()) {
            return Err(bad());
        }
        let args = args.map_or(&[][..], |a| a.args.as_ref());
        let (message, details) = match (kind.payload, args) {
            (Payload::Enum(spec), [py::Expr::Attribute(member)]) => {
                let py::Expr::Name(base) = member.value.as_ref() else {
                    return Err(bad());
                };
                let alias = base.id.as_str();
                self.loader.get(module).require_unique(alias)?;
                if env.vars.contains_key(alias)
                    || env.local_fns.contains_key(alias)
                    || !matches!(self.loader.resolve_symbol(module,alias)?,Some(ResolvedSymbol::Class{module:owner,stmt_idx}) if owner==spec.module && stmt_idx==spec.index)
                {
                    return Err(bad());
                }
                let name = member.attr.as_str();
                let value = spec.members.get(name).ok_or_else(bad)?;
                let message = if name == spec.expected {
                    spec.yes
                } else {
                    spec.no
                };
                let payload = Expr::Some(Box::new(Expr::TupleLit(vec![
                    Expr::StrLit(spec.field),
                    Expr::StrLit(spec.class),
                    Expr::StrLit(name.into()),
                    Expr::StrLit(value.clone()),
                ])));
                return Ok(Some(self.build_value_error(
                    err_type,
                    kind.class,
                    Some(Expr::StrLit(message)),
                    Vec::new(),
                    payload,
                )));
            }
            (Payload::Pairs, [arg]) => {
                let (message, details) = literal_errors(arg).ok_or_else(bad)?;
                (Some(message), details)
            }
            (Payload::Message, []) => (None, Vec::new()),
            (Payload::Message, [arg]) => {
                let (message, ty) = self.lower_expr(module, arg, env, Some(&Type::Str))?;
                if ty != Type::Str {
                    return Err(bad());
                }
                (Some(message), Vec::new())
            }
            _ => return Err(bad()),
        };
        Ok(Some(self.build_value_error(
            err_type,
            kind.class,
            message,
            details,
            Expr::NoneLit,
        )))
    }
}
