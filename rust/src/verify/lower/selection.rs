//! Select ordinary Python functions without rewriting source or line numbers.
use super::*;
use crate::verify::strategies;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Selection {
    Contracts,
    Automatic,
    Verified,
    PythonTests,
}

fn prepare_test(
    f: &mut py::StmtFunctionDef,
    source: &str,
    spec: &mut FnSpec,
    line: usize,
) -> Result<(), String> {
    let domains = strategies::domains(source, f)?.predicates();
    if f.is_async
        || f.type_params.is_some()
        || f.parameters
            .iter_non_variadic_params()
            .any(|p| p.default.is_some())
    {
        return Err("expected a synchronous test without generic or default parameters".into());
    }
    if !matches!(f.returns.as_deref(), None | Some(py::Expr::NoneLiteral(_))) {
        return Err("test must return None".into());
    }
    // A fixture, early return, or conditional can make the property vacuous.
    // Keep the proof language small: straight-line computations followed by assertions.
    if !matches!(f.body.last(), Some(py::Stmt::Assert(_)))
        || !f.body.iter().enumerate().all(|(i, s)| {
            matches!(
                s,
                py::Stmt::Assign(_) | py::Stmt::AnnAssign(_) | py::Stmt::Assert(_)
            ) || (i == 0 && is_docstring_stmt(s))
        })
    {
        return Err("expected assignments and assertions ending in an unconditional assert".into());
    }
    if spec.assume_pure || !spec.requires.is_empty() || !spec.ensures.is_empty() {
        return Err(
            "test domains must come from Python parameters or supported decorators, not proof directives".into(),
        );
    }
    f.decorator_list.clear();
    if f.returns.is_none() {
        f.returns = Some(Box::new(py::Expr::NoneLiteral(py::ExprNoneLiteral {
            range: f.name.range(),
            ..Default::default()
        })));
    }
    spec.requires_lines = vec![line; domains.len()];
    spec.requires = domains;
    Ok(())
}

pub(super) fn select(
    pm: &mut ParsedModule,
    mode: Selection,
    names: &[String],
) -> Result<Vec<String>, VerifyError> {
    for spec in pm.specs.fn_specs.values_mut() {
        spec.verify = false;
    }
    let mut selected = Vec::new();
    for (idx, stmt) in pm.stmts.iter_mut().enumerate() {
        let py::Stmt::FunctionDef(f) = stmt else {
            continue;
        };
        let name = f.name.as_str().to_string();
        if (mode == Selection::PythonTests && !name.starts_with("test_"))
            || (!names.is_empty() && !names.contains(&name))
        {
            continue;
        }
        let line = pm.line_index.line_of(f.name.range().start().to_usize());
        let err =
            |why: &str| VerifyError::new(format!("{}:{line}: {name}: {why}", pm.display_path));
        if selected.contains(&name) {
            return Err(err("duplicate function name"));
        }
        let spec = pm.specs.fn_specs.entry(line).or_default();
        if mode == Selection::PythonTests {
            if pm.runtime.functions.contains_key(&idx) {
                return Err(err(
                    "runtime decorators cannot restrict a Python test domain",
                ));
            }
            prepare_test(f, &pm.source, spec, line).map_err(|why| err(&why))?;
        } else if !f.decorator_list.is_empty() || spec.assume_pure {
            return Err(err("automatic targets cannot be decorated or assumed pure"));
        }
        spec.verify = true;
        selected.push(name);
    }
    if let Some(name) = names.iter().find(|n| !selected.contains(n)) {
        return Err(VerifyError::new(format!(
            "{}: no matching top-level target '{name}'",
            pm.display_path
        )));
    }
    if selected.is_empty() {
        return Err(VerifyError::new(format!(
            "{}: no matching top-level Python targets",
            pm.display_path
        )));
    }
    Ok(selected)
}
