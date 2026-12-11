//! Hypothesis text and lists are sequences in the proof model.
use super::*;

pub(super) fn sequence(
    imports: &Imports<'_>,
    target: &str,
    annotation: &py::Expr,
    args: &py::Arguments,
    text: bool,
    depth: usize,
) -> Result<Vec<String>, String> {
    let element = if text {
        if ident(annotation) != Some("str") {
            return Err("text() requires a str annotation".into());
        }
        None
    } else {
        let py::Expr::Subscript(sub) = annotation else {
            return Err("lists() requires a list[T] annotation".into());
        };
        if ident(&sub.value) != Some("list") {
            return Err("lists() requires a list[T] annotation".into());
        }
        Some(sub.slice.as_ref())
    };

    let mut item = args.args.first();
    if args.args.len() > 1 {
        return Err("min_size and max_size must be named".into());
    }
    let mut min = None;
    let mut max = None;
    for kw in &args.keywords {
        match kw.arg.as_ref().map(|n| n.as_str()) {
            Some("alphabet") if text && item.is_none() => item = Some(&kw.value),
            Some("elements") if !text && item.is_none() => item = Some(&kw.value),
            Some("min_size") if min.is_none() => {
                min = Some(bound(&kw.value)?.ok_or("min_size must be an integer")?);
            }
            Some("max_size") if max.is_none() => max = Some(bound(&kw.value)?),
            _ => return Err("unsupported or repeated text()/lists() argument".into()),
        }
    }
    let min = min.unwrap_or(0);
    let max = max.flatten();
    if min < 0 || max.is_some_and(|hi| hi < min) {
        return Err("invalid or empty size range".into());
    }
    let mut out = Vec::new();
    if min > 0 {
        out.push(format!("|{target}| >= {min}"));
    }
    if let Some(max) = max {
        out.push(format!("|{target}| <= {max}"));
    }

    // Use a fresh index even when a test parameter has the same spelling.
    let mut index = format!("leeshIndex{depth}");
    while target.contains(&index) {
        index.push('_');
    }
    let value = format!("{target}[{index}]");
    let constraints = match (element, item) {
        (Some(ty), Some(expr)) => strategy(imports, &value, ty, expr, depth + 1)?,
        (Some(_), None) => return Err("lists() requires an element strategy".into()),
        // Dafny 4.11 uses Unicode scalar values by default, as does text().
        (None, None) => vec![],
        (None, Some(py::Expr::StringLiteral(alphabet))) if !alphabet.value.to_str().is_empty() => {
            let codes = alphabet
                .value
                .to_str()
                .chars()
                .map(|ch| u32::from(ch).to_string())
                .collect::<Vec<_>>();
            vec![format!("({value} as int) in {{{}}}", codes.join(", "))]
        }
        _ => return Err("text() alphabet must be a non-empty literal string".into()),
    };
    if !constraints.is_empty() {
        out.push(format!(
            "(forall {index} :: 0 <= {index} < |{target}| ==> ({}))",
            constraints.join(" && ")
        ));
    }
    Ok(out)
}
