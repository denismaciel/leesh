//! Python post-init behavior at direct and replacement construction sites.
//! Each supported statement must be total or emit a checked assertion.
use super::*;

mod body;
mod frozen_children;
mod specialize;

enum Step {
    Check(String),
    Bind(String, Expr),
}

/// A closed, total expression subset for post-init guards. Only read data
/// fields on the already constructed record, never methods or properties.
struct GuardContext<'a> {
    meta: &'a DataclassMeta,
    module: &'a ParsedModule,
    record: String,
    hook_line: usize,
    caller: &'a ParsedModule,
    env: &'a LocalEnv,
    refusal: Option<String>,
}

fn builtin(module: &ParsedModule, name: &str) -> bool {
    module.require_unique(name).is_ok()
        && !module.functions.contains_key(name)
        && !module.classes.contains_key(name)
        && !module.constants.contains_key(name)
        && !module.type_aliases.contains_key(name)
        && !module.imports.contains_key(name)
        && !module.module_imports.contains_key(name)
}

impl GuardContext<'_> {
    fn data_field(&self, expr: &py::Expr) -> Option<&DataclassFieldMeta> {
        let py::Expr::Attribute(a) = expr else {
            return None;
        };
        if !matches!(a.value.as_ref(), py::Expr::Name(n) if n.id.as_str() == "self")
            || self.meta.methods.contains_key(a.attr.as_str())
        {
            return None;
        }
        self.meta
            .fields
            .iter()
            .find(|f| f.py_name == a.attr.as_str())
    }

    fn field(&self, expr: &py::Expr) -> Option<(String, &Type)> {
        let field = self.data_field(expr)?;
        Some((format!("{}.{}", self.record, field.name), &field.ty))
    }

    fn unshadowed(&self, name: &str) -> bool {
        builtin(self.module, name)
    }

    fn stripped_field(&self, expr: &py::Expr) -> Option<&DataclassFieldMeta> {
        let py::Expr::Call(c) = expr else { return None };
        let py::Expr::Attribute(method) = c.func.as_ref() else {
            return None;
        };
        if method.attr.as_str() != "strip"
            || !c.arguments.args.is_empty()
            || !c.arguments.keywords.is_empty()
        {
            return None;
        }
        self.data_field(&method.value)
            .filter(|field| field.ty == Type::Str)
    }

    // Built-in container freezes preserve the IR's value exactly. Require
    // tuple annotations explicitly: an abstract Sequence could be a list,
    // whose equality with a tuple differs even for equal contents.
    fn freezes_same_value(&self, key: &str, rhs: &py::Expr) -> bool {
        let py::Expr::Call(call) = rhs else {
            return false;
        };
        let py::Expr::Name(factory) = call.func.as_ref() else {
            return false;
        };
        let [arg] = call.arguments.args.as_ref() else {
            return false;
        };
        let Some(field) = self.data_field(arg) else {
            return false;
        };
        let name = factory.id.as_str();
        if field.py_name != key || !call.arguments.keywords.is_empty() || !self.unshadowed(name) {
            return false;
        }
        match (name, &field.ty) {
            ("frozenset", Type::Set(_)) | ("frozendict", Type::Map(..)) => true,
            ("tuple", Type::Tuple(_) | Type::Seq(_)) if self.unshadowed("tuple") => {
                let py::Stmt::ClassDef(class) = &self.module.stmts[self.meta.class_stmt_idx] else {
                    return false;
                };
                class.body.iter().any(|stmt|matches!(stmt,py::Stmt::AnnAssign(a)
                    if matches!(a.target.as_ref(), py::Expr::Name(n) if n.id.as_str()==key)
                    && matches!(a.annotation.as_ref(),py::Expr::Subscript(sub)
                        if matches!(sub.value.as_ref(),py::Expr::Name(n) if n.id.as_str()=="tuple"))))
            }
            _ => false,
        }
    }

    fn optional_annotation(&self, key: &str) -> Option<&py::Expr> {
        let py::Stmt::ClassDef(class) = &self.module.stmts[self.meta.class_stmt_idx] else {
            return None;
        };
        let mut declarations = class.body.iter().filter_map(|stmt| {
            let py::Stmt::AnnAssign(a) = stmt else {
                return None;
            };
            matches!(a.target.as_ref(), py::Expr::Name(n) if n.id.as_str() == key)
                .then_some(a.annotation.as_ref())
        });
        let py::Expr::BinOp(union) = declarations.next()? else {
            return None;
        };
        if declarations.next().is_some()
            || union.op != py::Operator::BitOr
            || !matches!(union.right.as_ref(), py::Expr::NoneLiteral(_))
        {
            return None;
        }
        Some(union.left.as_ref())
    }

    fn optional_freeze(
        &mut self,
        key: &str,
        choice: &py::ExprIf,
        finite: bool,
        steps: &mut Vec<Step>,
    ) -> Option<()> {
        let test = choice.test.as_compare_expr()?;
        let [field, py::Expr::NoneLiteral(_)] = test.operands.as_ref() else {
            return None;
        };
        let call = choice.body.as_call_expr()?;
        let factory = call.func.as_name_expr()?.id.as_str();
        let [arg] = call.arguments.args.as_slice() else {
            return None;
        };
        if test.ops.as_ref() != [py::CmpOp::IsNot]
            || self.data_field(field)?.py_name != key
            || !matches!(choice.orelse.as_ref(), py::Expr::NoneLiteral(_))
            || !self.unshadowed(factory)
            || !call.arguments.keywords.is_empty()
        {
            return None;
        }
        let recursive = freeze::mapping(&choice.body);
        let source = recursive.map_or(arg, |(src, _)| src);
        if self.data_field(source)?.py_name != key {
            return None;
        }
        let Type::Option(inner) = self.field(source)?.1 else {
            return None;
        };
        let collection = self.optional_annotation(key)?.as_subscript_expr()?;
        let name = collection.value.as_name_expr()?.id.as_str();
        if factory == "tuple"
            && name == "tuple"
            && matches!(inner.as_ref(), Type::Seq(_) | Type::Tuple(_))
        {
            return Some(());
        }
        self.module.require_unique(name).ok()?;
        let import = self.module.imports.get(name)?;
        if !matches!(import.module.as_str(), "collections.abc" | "typing") {
            return None;
        }
        match (factory, import.name.as_str(), inner.as_ref()) {
            ("tuple", "Sequence", Type::Seq(_)) if finite => Some(()),
            ("frozendict", "Mapping", Type::Map(k, v)) => {
                if let Some((_, helper)) = recursive {
                    if **k != Type::Str
                        || !matches!(v.as_ref(), Type::Opaque(n) if n == "PyObject")
                        || helper == "self"
                    {
                        return None;
                    }
                    let py::Stmt::FunctionDef(f) =
                        &self.module.stmts[*self.module.functions.get(helper)?]
                    else {
                        return None;
                    };
                    freeze::recognizes(self.module, f)?;
                    let field = self.data_field(source)?.name.clone();
                    let previous = Expr::Var(self.record.clone());
                    let original = Expr::FieldAccess {
                        target: Box::new(previous.clone()),
                        field: field.clone(),
                    };
                    let mapping = Expr::OptionValue(Box::new(original.clone()));
                    let var = "freeze'key".to_string();
                    let frozen = Expr::MapComp {
                        var: var.clone(),
                        map: Box::new(mapping.clone()),
                        cond: None,
                        val: Box::new(freeze::apply(Expr::Index {
                            target: Box::new(mapping),
                            index: Box::new(Expr::Var(var)),
                        })),
                    };
                    let replacement = Expr::If {
                        cond: Box::new(Expr::OptionIsSome(Box::new(original))),
                        then_br: Box::new(Expr::Some(Box::new(frozen))),
                        else_br: Box::new(Expr::NoneLit),
                    };
                    self.record.push('\'');
                    steps.push(Step::Bind(
                        self.record.clone(),
                        Expr::DatatypeUpdate {
                            target: Box::new(previous),
                            updates: vec![(field, replacement)],
                        },
                    ));
                }
                Some(())
            }
            _ => None,
        }
    }

    fn normalize(&mut self, expr: &py::Expr, steps: &mut Vec<Step>) -> Option<()> {
        let py::Expr::Call(c) = expr else { return None };
        let py::Expr::Attribute(method) = c.func.as_ref() else {
            return None;
        };
        let [py::Expr::Name(receiver), py::Expr::StringLiteral(key), rhs] =
            c.arguments.args.as_ref()
        else {
            return None;
        };
        if method.attr.as_str() != "__setattr__"
            || !matches!(method.value.as_ref(),py::Expr::Name(n) if n.id.as_str()=="object")
            || !self.unshadowed("object")
            || receiver.id.as_str() != "self"
            || !c.arguments.keywords.is_empty()
        {
            return None;
        }
        if let py::Expr::If(choice) = rhs {
            return self.optional_freeze(key.value.to_str(), choice, false, steps);
        }
        if self.freezes_same_value(key.value.to_str(), rhs) {
            return Some(());
        }
        let field = self.stripped_field(rhs)?;
        if field.py_name != key.value.to_str() {
            return None;
        }
        let previous = Expr::Var(self.record.clone());
        let stripped = Expr::Strip(Box::new(Expr::FieldAccess {
            target: Box::new(previous.clone()),
            field: field.name.clone(),
        }));
        let updated = Expr::DatatypeUpdate {
            target: Box::new(previous),
            updates: vec![(field.name.clone(), stripped)],
        };
        self.record.push('\'');
        steps.push(Step::Bind(self.record.clone(), updated));
        Some(())
    }

    fn length(&self, expr: &py::Expr) -> Option<String> {
        if let Some(field) = self.stripped_field(expr) {
            return Some(format!("|Strip({}.{})|", self.record, field.name));
        }
        if let py::Expr::BoolOp(b) = expr
            && b.op == py::BoolOp::Or
            && let [value, py::Expr::StringLiteral(empty)] = b.values.as_slice()
            && empty.value.to_str().is_empty()
            && let (name, Type::Option(inner)) = self.field(value)?
            && **inner == Type::Str
        {
            return Some(format!("(if {name}.Some? then |{name}.value| else 0)"));
        }
        let (name, ty) = self.field(expr)?;
        match ty {
            Type::Str | Type::Seq(_) | Type::Set(_) | Type::Map(_, _) => Some(format!("|{name}|")),
            _ => None,
        }
    }

    fn integer(&self, expr: &py::Expr) -> Option<String> {
        match expr {
            py::Expr::Attribute(_) => {
                let (name, ty) = self.field(expr)?;
                match ty {
                    Type::Int => Some(name),
                    Type::Option(inner) if **inner == Type::Int => Some(format!("{name}.value")),
                    _ => None,
                }
            }
            py::Expr::Name(n) => {
                let name = n.id.as_str();
                self.module.require_unique(name).ok()?;
                let idx = self.module.constants.get(name)?;
                let py::Stmt::Assign(a) = &self.module.stmts[*idx] else {
                    return None;
                };
                if !matches!(a.value.as_ref(), py::Expr::NumberLiteral(_)) {
                    return None;
                }
                self.integer(&a.value)
            }
            py::Expr::NumberLiteral(n) => match &n.value {
                py::Number::Int(i) => Some(i.to_string()),
                _ => None,
            },
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::USub => {
                Some(format!("(-{})", self.integer(&u.operand)?))
            }
            py::Expr::BinOp(b) => {
                let op = match b.op {
                    py::Operator::Add => "+",
                    py::Operator::Sub => "-",
                    _ => return None,
                };
                Some(format!(
                    "({} {op} {})",
                    self.integer(&b.left)?,
                    self.integer(&b.right)?
                ))
            }
            py::Expr::Call(call)
                if matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "len")
                    && call.arguments.keywords.is_empty()
                    && self.unshadowed("len") =>
            {
                let [arg] = call.arguments.args.as_ref() else {
                    return None;
                };
                self.length(arg)
            }
            _ => None,
        }
    }

    fn string(&self, expr: &py::Expr) -> Option<String> {
        if let py::Expr::StringLiteral(s) = expr {
            return Some(format_expr_for_spec(&Expr::StrLit(
                s.value.to_str().to_string(),
            )));
        }
        let (field, ty) = self.field(expr)?;
        (*ty == Type::Str).then_some(field)
    }

    fn boolean(&self, expr: &py::Expr) -> Option<String> {
        match expr {
            py::Expr::BooleanLiteral(b) => Some(b.value.to_string()),
            py::Expr::Compare(_) => self.test(expr),
            _ => {
                let (name, ty) = self.field(expr)?;
                (*ty == Type::Bool).then_some(name)
            }
        }
    }

    fn comparison(&self, left: &py::Expr, op: py::CmpOp, right: &py::Expr) -> Option<String> {
        if matches!(op, py::CmpOp::Is | py::CmpOp::IsNot) {
            let field = match (left, right) {
                (py::Expr::NoneLiteral(_), other) | (other, py::Expr::NoneLiteral(_)) => other,
                _ => return None,
            };
            let (name, Type::Option(_)) = self.field(field)? else {
                return None;
            };
            let variant = if op == py::CmpOp::Is { "None" } else { "Some" };
            return Some(format!("{name}.{variant}?"));
        }
        let operator = match op {
            py::CmpOp::Lt => "<",
            py::CmpOp::LtE => "<=",
            py::CmpOp::Gt => ">",
            py::CmpOp::GtE => ">=",
            py::CmpOp::Eq => "==",
            py::CmpOp::NotEq => "!=",
            _ => return None,
        };
        let (lhs, rhs) = if let Some(lhs) = self.integer(left) {
            (lhs, self.integer(right)?)
        } else if matches!(op, py::CmpOp::Eq | py::CmpOp::NotEq) {
            if let Some(lhs) = self.string(left) {
                (lhs, self.string(right)?)
            } else {
                (self.boolean(left)?, self.boolean(right)?)
            }
        } else {
            return None;
        };
        Some(format!("{lhs} {operator} {rhs}"))
    }

    fn test(&self, expr: &py::Expr) -> Option<String> {
        match expr {
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => {
                Some(format!("!({})", self.test(&u.operand)?))
            }
            py::Expr::BoolOp(b) => {
                let join = match b.op {
                    py::BoolOp::And => " && ",
                    py::BoolOp::Or => " || ",
                };
                let clauses = b
                    .values
                    .iter()
                    .map(|v| self.test(v))
                    .collect::<Option<Vec<_>>>()?;
                Some(format!("({})", clauses.join(join)))
            }
            py::Expr::Attribute(_) => {
                let (name, ty) = self.field(expr)?;
                match ty {
                    Type::Bool => Some(name),
                    Type::Int => Some(format!("({name} != 0)")),
                    Type::Option(inner) => {
                        let truth = match inner.as_ref() {
                            Type::Bool => format!("{name}.value"),
                            Type::Int => format!("{name}.value != 0"),
                            Type::Seq(_) | Type::Str | Type::Map(..) | Type::Set(_) => {
                                format!("|{name}.value| > 0")
                            }
                            _ => return None,
                        };
                        Some(format!("({name}.Some? && {truth})"))
                    }
                    _ => Some(format!("({} > 0)", self.length(expr)?)),
                }
            }
            py::Expr::Call(_) => Some(format!("({} > 0)", self.length(expr)?)),
            py::Expr::Compare(test) => {
                let mut clauses = Vec::new();
                for (pair, op) in test.operands.windows(2).zip(&test.ops) {
                    clauses.push(self.comparison(&pair[0], *op, &pair[1])?);
                }
                Some(format!("({})", clauses.join(" && ")))
            }
            _ => None,
        }
    }
}

fn plain_method(hook: &py::StmtFunctionDef) -> bool {
    hook.decorator_list.is_empty() && self_only(hook)
}

fn self_only(hook: &py::StmtFunctionDef) -> bool {
    let params = &hook.parameters;
    let [param] = params.args.as_slice() else {
        return false;
    };
    !hook.is_async
        && hook.type_params.is_none()
        && param.default.is_none()
        && param.parameter.name.as_str() == "self"
        && params.posonlyargs.is_empty()
        && params.kwonlyargs.is_empty()
        && params.vararg.is_none()
        && params.kwarg.is_none()
}

fn constructor_steps(hook: &py::StmtFunctionDef, ctx: &mut GuardContext<'_>) -> Option<Vec<Step>> {
    ctx.hook_line = ctx
        .module
        .line_index
        .line_of(hook.name.range().start().to_usize());
    if !plain_method(hook) {
        return None;
    }
    let mut steps = Vec::new();
    let mut normalized = false;
    for stmt in &hook.body {
        ctx.hook_line = ctx
            .module
            .line_index
            .line_of(stmt.range().start().to_usize());
        match stmt {
            py::Stmt::Assert(a)
                if a.msg
                    .as_deref()
                    .is_none_or(|m| matches!(m, py::Expr::StringLiteral(_))) =>
            {
                steps.push(Step::Check(ctx.test(&a.test)?));
            }
            py::Stmt::If(branch) if branch.elif_else_clauses.is_empty() => {
                let [py::Stmt::Raise(raise)] = branch.body.as_ref() else {
                    return None;
                };
                let py::Expr::Call(call) = raise.exc.as_deref()? else {
                    return None;
                };
                if raise.cause.is_some()
                    || !matches!(call.func.as_ref(), py::Expr::Name(n) if n.id.as_str() == "ValueError")
                    || !call.arguments.keywords.is_empty()
                    || !matches!(
                        call.arguments.args.as_ref(),
                        [] | [py::Expr::StringLiteral(_)]
                    )
                {
                    return None;
                }
                steps.push(Step::Check(format!("!({})", ctx.test(&branch.test)?)));
            }
            py::Stmt::Expr(e) if !is_docstring_stmt(stmt) => {
                ctx.normalize(&e.value, &mut steps)?;
                normalized = true;
            }
            _ if is_docstring_stmt(stmt) => (),
            _ => return None,
        }
    }
    (normalized || !steps.is_empty()).then_some(steps)
}

fn checked_steps(
    lowerer: &Lowerer,
    hook: &py::StmtFunctionDef,
    ctx: &mut GuardContext<'_>,
    value: &Expr,
) -> Option<Vec<Step>> {
    if let Some(steps) = frozen_children::steps(ctx, hook) {
        return Some(steps);
    }
    let original = ctx.record.clone();
    if let Some(steps) = constructor_steps(hook, ctx) {
        return Some(steps);
    }
    // Retry from the original argument list. A partially lowered update must
    // never be visible to the concrete path checker.
    ctx.record = original;
    specialize::steps(lowerer, ctx, hook, value)
}

impl Lowerer {
    /// Check the completed record once. Replacement calls also run __post_init__,
    /// including when the guarded field comes from the original instance.
    pub(in crate::verify::lower) fn checked_construction(
        &mut self,
        module: &str,
        line: usize,
        env: &LocalEnv,
        dc: &str,
        value: Expr,
    ) -> Result<Expr, VerifyError> {
        if !self.python_mode {
            return Ok(value);
        }
        let meta = &self.dataclass_meta[dc];
        let unsupported = |what: &str| {
            self.err_at(
                module,
                line,
                format!("unsupported Python dataclass construction: {what}"),
            )
        };
        let Some(py::Stmt::ClassDef(class)) = self
            .loader
            .modules
            .get(&meta.module)
            .and_then(|pm| pm.stmts.get(meta.class_stmt_idx))
        else {
            return Err(unsupported("missing class definition"));
        };
        if !is_dataclass(class) || class.decorator_list.len() != 1 || class.arguments.is_some() {
            return Err(unsupported(
                "expected a dataclass without base classes or extra decorators",
            ));
        }
        let disabled = match &class.decorator_list[0].expression {
            py::Expr::Call(dec) => dec.arguments.keywords.iter().any(|kw| {
                kw.arg.is_none()
                    || kw.arg.as_deref() == Some("init")
                        && !matches!(&kw.value, py::Expr::BooleanLiteral(b) if b.value)
            }),
            _ => false,
        };
        if disabled || meta.fields.iter().any(|field| !field.init) {
            return Err(unsupported("custom or disabled __init__"));
        }
        let name = self.fresh_local_name(env, "post_init_value");
        if self
            .loader
            .get(&meta.module)
            .runtime
            .records
            .contains_key(&meta.class_stmt_idx)
        {
            let checks = self.runtime_invariants(dc, &name)?;
            let mut body = Expr::Var(name.clone());
            for expr in checks.into_iter().rev() {
                body = Expr::Assert {
                    expr,
                    body: Box::new(body),
                    loc: Some(self.loc_at(module, line)),
                };
            }
            return Ok(Expr::Let {
                var: name,
                val: Box::new(value),
                body: Box::new(body),
            });
        }
        let mut hook = None;
        let mut ctx = GuardContext {
            meta,
            module: self.loader.get(&meta.module),
            record: name.clone(),
            hook_line: 0,
            caller: self.loader.get(module),
            env,
            refusal: None,
        };
        for stmt in &class.body {
            match stmt {
                py::Stmt::FunctionDef(f) if f.name.as_str() == "__post_init__" && hook.is_none() => {
                    hook = Some(f);
                }
                py::Stmt::FunctionDef(f)
                    if matches!(f.name.as_str(), "__init__" | "__post_init__" | "__new__" | "__setattr__" | "__getattribute__") =>
                {
                    return Err(unsupported(f.name.as_str()));
                }
                py::Stmt::FunctionDef(_) | py::Stmt::Pass(_) => (),
                py::Stmt::AnnAssign(a) if matches!(a.target.as_ref(), py::Expr::Name(n) if !n.id.as_str().starts_with("__")) => (),
                py::Stmt::Assign(a) if a.targets.iter().all(|target| matches!(target, py::Expr::Name(n) if !n.id.as_str().starts_with("__"))) => (),
                _ if is_docstring_stmt(stmt) => (),
                _ => return Err(unsupported("dynamic class body or assigned hook")),
            }
        }
        let Some(hook) = hook else {
            return Ok(value);
        };
        let Some(steps) = checked_steps(self, hook, &mut ctx, &value) else {
            let reason = unsupported(&format!(
                "{} in `{}.__post_init__` at {}:{}",
                ctx.refusal
                    .as_deref()
                    .unwrap_or("unrecognized __post_init__ guard or normalization"),
                class.name,
                ctx.module.display_path,
                ctx.hook_line
            ));
            if !body::supported(self, &ctx, hook) {
                return Err(reason);
            }
            let owner = meta.module.clone();
            let hook = hook.clone();
            let body = self
                .lower_hook_body(&owner, dc, &hook, &name)
                .map_err(|e| VerifyError::new(format!("{} ({})", reason.message, e.message)))?;
            return Ok(Expr::Let {
                var: name,
                val: Box::new(value),
                body: Box::new(body),
            });
        };
        if steps.is_empty() {
            return Ok(value);
        }
        let mut body = Expr::Var(ctx.record);
        for step in steps.into_iter().rev() {
            body = match step {
                Step::Check(expr) => Expr::Assert {
                    expr,
                    loc: Some(self.loc_at(module, line)),
                    body: Box::new(body),
                },
                Step::Bind(var, val) => Expr::Let {
                    var,
                    val: Box::new(val),
                    body: Box::new(body),
                },
            };
        }
        Ok(Expr::Let {
            var: name,
            val: Box::new(value),
            body: Box::new(body),
        })
    }
}
