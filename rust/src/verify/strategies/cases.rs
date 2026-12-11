//! Finite domains preserve correlations between columns in each pytest row.
use super::*;

pub(super) fn values(expr: &py::Expr) -> Result<&[py::Expr], String> {
    let values = match expr {
        py::Expr::List(xs) => xs.elts.as_slice(),
        py::Expr::Tuple(xs) => xs.elts.as_slice(),
        _ => return Err("expected a literal list or tuple".into()),
    };
    if values.is_empty() {
        return Err("empty domains cannot be verified".into());
    }
    Ok(values)
}

pub(super) fn literal(
    imports: &Imports<'_>,
    annotation: &py::Expr,
    expr: &py::Expr,
) -> Result<String, String> {
    match (ident(annotation), expr) {
        (Some("int"), _) => bound(expr)?
            .map(|v| v.to_string())
            .ok_or_else(|| "expected int".into()),
        (Some("bool"), py::Expr::BooleanLiteral(b)) => Ok(b.value.to_string()),
        (Some("str"), py::Expr::StringLiteral(s)) => {
            // Dafny strings are seq<char>. Encode code points, never source text.
            let chars = s
                .value
                .to_str()
                .chars()
                .map(|c| format!("({} as char)", u32::from(c)))
                .collect::<Vec<_>>();
            Ok(format!("[{}]", chars.join(", ")))
        }
        (Some(name), py::Expr::Attribute(a))
            if ident(&a.value) == Some(name)
                && matches!(imports.get(name), Some(Symbol::Enum(members)) if members.contains(a.attr.as_str())) =>
        {
            Ok(format!(
                "{}.{}",
                sanitize_ident(name),
                sanitize_ident(a.attr.as_str())
            ))
        }
        _ => Err("expected a literal matching the parameter annotation".into()),
    }
}

pub(super) fn parametrize(
    imports: &Imports<'_>,
    params: &py::Parameters,
    args: &py::Arguments,
) -> Result<Vec<String>, String> {
    let [names, rows] = args.args.as_slice() else {
        return Err("parametrize requires literal names and rows".into());
    };
    if !args.keywords.is_empty() {
        return Err("parametrize options are unsupported".into());
    }
    let names = match names {
        py::Expr::StringLiteral(names) => names
            .value
            .to_str()
            .split(',')
            .map(str::trim)
            .collect::<Vec<_>>(),
        expr => values(expr)?
            .iter()
            .map(|n| {
                n.as_string_literal_expr()
                    .map(|s| s.value.to_str())
                    .ok_or("expected literal parameter names")
            })
            .collect::<Result<_, _>>()?,
    };
    let scalar = names.len() == 1 && matches!(&args.args[0], py::Expr::StringLiteral(_));
    if names.len() != params.args.len() || names.iter().collect::<HashSet<_>>().len() != names.len()
    {
        return Err("parametrize must cover each parameter exactly once".into());
    }
    let columns = names
        .iter()
        .map(|&name| {
            let ty = params
                .args
                .iter()
                .find(|p| p.name().as_str() == name)
                .and_then(|p| p.annotation())
                .ok_or_else(|| format!("unknown or untyped parameter {name}"))?;
            Ok((sanitize_ident(name), ty))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut alternatives = vec![];
    for row in values(rows)? {
        let cells = if scalar {
            std::slice::from_ref(row)
        } else {
            values(row)?
        };
        if cells.len() != columns.len() {
            return Err("parametrize row does not match the column count".into());
        }
        let mut constraints = vec![];
        for ((target, ty), cell) in columns.iter().zip(cells) {
            constraints.push(format!("{target} == {}", literal(imports, ty, cell)?));
        }
        alternatives.push(format!("({})", constraints.join(" && ")));
    }
    Ok(vec![format!("({})", alternatives.join(" || "))])
}
