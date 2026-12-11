//! Local declarations only. No imports, constructors or custom hooks are executed.
use super::*;

pub(super) fn declaration<'a>(
    imports: &Imports<'_>,
    class: &'a py::StmtClassDef,
) -> Result<Symbol<'a>, String> {
    if class.type_params.is_some() {
        return Err("generic strategy classes are unsupported".into());
    }
    if let Some(args) = &class.arguments
        && let [base] = args.args.as_slice()
        && args.keywords.is_empty()
        && class.decorator_list.is_empty()
        && resolve(base, imports).as_deref() == Some("enum.Enum")
    {
        let mut members = HashSet::new();
        let mut values = HashSet::new();
        let mut rendered = HashSet::new();
        for stmt in &class.body {
            let py::Stmt::Assign(a) = stmt else {
                return Err("expected literal enum members".into());
            };
            let [target] = a.targets.as_slice() else {
                return Err("expected a single enum name".into());
            };
            let name = ident(target).ok_or("expected enum member name")?;
            let value = match a.value.as_ref() {
                py::Expr::StringLiteral(s) => format!("str:{}", s.value.to_str()),
                e => bound(e)?.ok_or("expected enum value")?.to_string(),
            };
            if name.starts_with('_')
                || !rendered.insert(sanitize_ident(name))
                || !members.insert(name)
                || !values.insert(value)
            {
                return Err("duplicate, aliased or special enum member".into());
            }
        }
        return Ok(Symbol::Enum(members));
    }
    if class.arguments.as_ref().is_none_or(|a| a.is_empty())
        && let [decorator] = class.decorator_list.as_slice()
        && let Some(call) = decorator.expression.as_call_expr()
        && resolve(&call.func, imports).as_deref() == Some("dataclasses.dataclass")
        && call.arguments.args.is_empty()
        && let [frozen] = call.arguments.keywords.as_slice()
        && frozen.arg.as_ref().is_some_and(|n| n.as_str() == "frozen")
        && matches!(&frozen.value, py::Expr::BooleanLiteral(b) if b.value)
    {
        let mut fields = vec![];
        let mut names = HashSet::new();
        for stmt in &class.body {
            let py::Stmt::AnnAssign(a) = stmt else {
                return Err("expected dataclass fields without hooks".into());
            };
            let name = ident(&a.target).ok_or("expected field name")?;
            let mut check = DynamicHeader(false, None);
            check.visit_annotation(&a.annotation);
            if check.0
                || a.value.is_some()
                || !names.insert(sanitize_ident(name))
                || name.starts_with("__")
            {
                return Err("expected simple, distinct dataclass fields without defaults".into());
            }
            fields.push((name, a.annotation.as_ref()));
        }
        return Ok(Symbol::Record(fields));
    }
    Err("expected a local enum.Enum or @dataclass(frozen=True)".into())
}

pub(super) struct Part<'a> {
    pub target: String,
    pub ty: &'a py::Expr,
    pub value: &'a py::Expr,
}

pub(super) fn parts<'a>(
    imports: &Imports<'a>,
    target: &str,
    annotation: &py::Expr,
    record: &py::Expr,
    positional: &'a [py::Expr],
    keywords: &'a [py::Keyword],
) -> Result<Vec<Part<'a>>, String> {
    let name = ident(record).ok_or("expected a local dataclass")?;
    let Some(Symbol::Record(fields)) = imports.get(name) else {
        return Err("expected a local frozen dataclass".into());
    };
    if ident(annotation) != Some(name) || positional.len() + keywords.len() != fields.len() {
        return Err("builds() must match the annotated record and supply every field".into());
    }
    let mut out = vec![];
    for (i, (field, ty)) in fields.iter().enumerate() {
        let expr = positional
            .get(i)
            .or_else(|| {
                keywords
                    .iter()
                    .find(|kw| kw.arg.as_ref().is_some_and(|n| n.as_str() == *field))
                    .map(|kw| &kw.value)
            })
            .ok_or_else(|| format!("missing field {field}"))?;
        out.push(Part {
            target: format!("{target}.{}", sanitize_ident(field)),
            ty,
            value: expr,
        });
    }
    Ok(out)
}
