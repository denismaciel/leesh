//! Infer proof domains from a closed subset of Hypothesis, without executing Python.
use ruff_python_ast as py;
use ruff_python_ast::visitor::Visitor;
use std::collections::HashMap;

type Imports<'a> = HashMap<&'a str, String>;

fn resolve(expr: &py::Expr, imports: &Imports<'_>) -> Option<String> {
    match expr {
        py::Expr::Name(n) => imports.get(n.id.as_str()).cloned(),
        py::Expr::Attribute(a) => Some(format!("{}.{}", resolve(&a.value, imports)?, a.attr)),
        _ => None,
    }
}

// Decorators are evaluated in the enclosing scope at the definition site.
// Limit the module prefix to bindings we can account for statically.
fn imports_before<'a>(
    body: &'a [py::Stmt],
    function: &py::StmtFunctionDef,
) -> Result<Imports<'a>, String> {
    let mut imports = HashMap::new();
    for stmt in body {
        match stmt {
            py::Stmt::Import(i) => {
                for alias in &i.names {
                    let name = alias.name.as_str();
                    if let Some(local) = &alias.asname {
                        imports.insert(local.as_str(), name.to_owned());
                    } else {
                        let root = name.split('.').next().unwrap();
                        imports.insert(root, root.to_owned());
                    }
                }
            }
            py::Stmt::ImportFrom(i) => {
                for alias in &i.names {
                    if alias.name.as_str() == "*" {
                        return Err("cannot resolve @given after a wildcard import".into());
                    }
                    let local = alias.asname.as_ref().unwrap_or(&alias.name);
                    let path = match &i.module {
                        Some(module) if i.level == 0 => format!("{module}.{}", alias.name),
                        _ => String::new(),
                    };
                    imports.insert(local.as_str(), path);
                }
            }
            py::Stmt::FunctionDef(f) if f.range == function.range && f.name == function.name => {
                if imports.contains_key("int") || imports.contains_key("bool") {
                    return Err("@given requires unshadowed int and bool annotations".into());
                }
                return Ok(imports);
            }
            py::Stmt::FunctionDef(f) => {
                // Earlier decorators, defaults and annotations execute at definition time.
                // Accept previous @given tests under exactly the same restrictions.
                if !f.decorator_list.is_empty() {
                    infer(&imports, f)?;
                }
                let mut check = DynamicHeader(false);
                check.visit_parameters(&f.parameters);
                if let Some(ret) = &f.returns {
                    check.visit_annotation(ret);
                }
                if check.0 {
                    return Err("cannot resolve @given after a dynamic binding".into());
                }
                imports.insert(f.name.as_str(), String::new());
            }
            py::Stmt::Expr(e) if matches!(e.value.as_ref(), py::Expr::StringLiteral(_)) => {}
            _ => return Err("cannot resolve @given after unsupported module statements".into()),
        }
    }
    Err("@given requires a module-level function".into())
}

struct DynamicHeader(bool);
impl<'a> Visitor<'a> for DynamicHeader {
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        self.0 |= matches!(expr, py::Expr::Named(_) | py::Expr::Call(_));
        py::visitor::walk_expr(self, expr);
    }
}

fn bound(expr: &py::Expr) -> Result<Option<i64>, String> {
    let (literal, sign) = match expr {
        py::Expr::NoneLiteral(_) => return Ok(None),
        py::Expr::UnaryOp(op) if op.op == py::UnaryOp::USub => (op.operand.as_ref(), -1),
        py::Expr::UnaryOp(op) if op.op == py::UnaryOp::UAdd => (op.operand.as_ref(), 1),
        _ => (expr, 1),
    };
    if let py::Expr::NumberLiteral(n) = literal
        && let py::Number::Int(i) = &n.value
        && let Some(value) = i.as_i64()
    {
        return Ok(Some(sign * value));
    }
    Err("integers() bounds must be signed integer literals in verifier range or None".into())
}

fn integers(name: &str, args: &py::Arguments, out: &mut Vec<String>) -> Result<(), String> {
    let [mut min, mut max] = [args.args.first(), args.args.get(1)];
    if args.args.len() > 2 {
        return Err("integers() accepts at most two arguments".into());
    }
    for kw in &args.keywords {
        match kw.arg.as_ref().map(|n| n.as_str()) {
            Some("min_value") if min.is_none() => min = Some(&kw.value),
            Some("max_value") if max.is_none() => max = Some(&kw.value),
            _ => return Err("unknown or repeated integers() bound".into()),
        }
    }
    let min = min.map(bound).transpose()?.flatten();
    let max = max.map(bound).transpose()?.flatten();
    if let (Some(lo), Some(hi)) = (min, max)
        && lo > hi
    {
        return Err(format!("empty integers() domain for {name}"));
    }
    if let Some(lo) = min {
        out.push(format!("{name} >= {lo}"));
    }
    if let Some(hi) = max {
        out.push(format!("{name} <= {hi}"));
    }
    Ok(())
}

pub(super) fn domains(
    source: &str,
    function: &py::StmtFunctionDef,
) -> Result<Option<Vec<String>>, String> {
    if function.decorator_list.is_empty() {
        return Ok(None);
    }
    let module = ruff_python_parser::parse_module(source).map_err(|e| e.to_string())?;
    let imports = imports_before(&module.syntax().body, function)?;
    infer(&imports, function).map(Some)
}

fn infer(imports: &Imports<'_>, function: &py::StmtFunctionDef) -> Result<Vec<String>, String> {
    let [decorator] = function.decorator_list.as_slice() else {
        return Err("only a single @given decorator is supported".into());
    };
    let Some(given) = decorator.expression.as_call_expr() else {
        return Err("expected @given(...)".into());
    };
    if resolve(&given.func, imports).as_deref() != Some("hypothesis.given")
        || !given.arguments.args.is_empty()
    {
        return Err("expected imported hypothesis.given with named strategies".into());
    }
    let params = &function.parameters;
    if function.is_async
        || function.type_params.is_some()
        || !params.posonlyargs.is_empty()
        || !params.kwonlyargs.is_empty()
        || params.vararg.is_some()
        || params.kwarg.is_some()
        || params.args.is_empty()
        || params.args.iter().any(|p| p.default.is_some())
    {
        return Err(
            "@given requires ordinary positional-or-keyword parameters without defaults".into(),
        );
    }
    let mut strategies = HashMap::new();
    for kw in &given.arguments.keywords {
        let Some(name) = &kw.arg else {
            return Err("@given does not support unpacking".into());
        };
        if strategies.insert(name.as_str(), &kw.value).is_some() {
            return Err(format!("duplicate @given parameter {name}"));
        }
    }
    if strategies.len() != params.args.len() {
        return Err("@given must cover exactly the function parameters".into());
    }
    let mut predicates = Vec::new();
    for p in &params.args {
        let name = p.name().as_str();
        let strategy = strategies
            .get(name)
            .and_then(|e| e.as_call_expr())
            .ok_or_else(|| format!("expected @given strategy call for {name}"))?;
        let annotation = p
            .annotation()
            .and_then(|e| e.as_name_expr())
            .map(|n| n.id.as_str());
        match (resolve(&strategy.func, imports).as_deref(), annotation) {
            (Some("hypothesis.strategies.integers"), Some("int")) => {
                integers(name, &strategy.arguments, &mut predicates)?
            }
            (Some("hypothesis.strategies.booleans"), Some("bool"))
                if strategy.arguments.is_empty() => {}
            _ => {
                return Err(format!(
                    "unsupported @given strategy or mismatched annotation for {name}"
                ));
            }
        }
    }
    Ok(predicates)
}

#[cfg(test)]
mod tests {
    use super::*;

    const IMPORTS: &str = "from hypothesis import given, strategies as st\n";

    fn parse(source: &str) -> Result<Option<Vec<String>>, String> {
        let module = ruff_python_parser::parse_module(source).unwrap();
        let py::Stmt::FunctionDef(f) = module.syntax().body.last().unwrap() else {
            panic!("expected function")
        };
        domains(source, f)
    }

    #[test]
    fn typed_domains_in_parameter_order() {
        let source = format!(
            "{IMPORTS}
@given(flag=st.booleans(), m=st.integers(max_value=+4), n=st.integers(-2, max_value=3))
def test_example(n: int, flag: bool, m: int): pass"
        );
        assert_eq!(
            parse(&source).unwrap().unwrap(),
            ["n >= -2", "n <= 3", "m <= 4"]
        );
    }

    #[test]
    fn explicit_imports_and_unrestricted_domains() {
        assert_eq!(parse("def test_example(): pass").unwrap(), None);
        for source in [
            "import hypothesis as h\nimport hypothesis.strategies as s\n@h.given(n=s.integers())",
            "from hypothesis import given as g\nfrom hypothesis.strategies import integers as i\n@g(n=i(None, None))",
            "from hypothesis import given, strategies as st\ndef helper(): pass\n@given(n=st.integers())",
            "from hypothesis import given, strategies as st\n@given(x=st.booleans())\ndef test_first(x: bool): pass\n@given(n=st.integers())",
        ] {
            assert_eq!(
                parse(&format!("{source}\ndef test_example(n: int): pass")).unwrap(),
                Some(vec![])
            );
        }
    }

    #[test]
    fn reject_invalid_or_empty_domains() {
        for strategy in [
            "st.integers(3, 2)",
            "st.integers(1, min_value=2)",
            "st.integers(1, 2, 3)",
            "st.integers(min_value=f())",
            "st.integers(min_value=0.5)",
            "st.integers(True)",
            "st.integers(2**16)",
            "st.integers(9999999999999999999999)",
            "st.integers(**opts)",
            "st.integers(low=1)",
            "st.integers().filter(f)",
            "st.booleans()",
            "unknown()",
        ] {
            let source = format!("{IMPORTS}@given(n={strategy})\ndef test_example(n: int): pass");
            assert!(parse(&source).is_err(), "{source}");
        }
    }

    #[test]
    fn reject_unsupported_signatures_and_decorators() {
        for header in [
            "@given(n=st.integers())\ndef f(n)",
            "@given(n=st.integers())\ndef f(n: int, /)",
            "@given(n=st.integers())\ndef f(*, n: int)",
            "@given(n=st.integers())\ndef f(n: int = 0)",
            "@given(n=st.integers())\ndef f(n: int, other: int)",
            "@given(other=st.integers())\ndef f(n: int)",
            "@given(st.integers())\ndef f(n: int)",
            "@given(**x)\ndef f(n: int)",
            "@given(n=st.booleans(False))\ndef f(n: bool)",
            "@given(n=st.integers())\n@custom\ndef f(n: int)",
            "@custom(n=st.integers())\ndef f(n: int)",
            "@given()\ndef f()",
        ] {
            assert!(
                parse(&format!("{IMPORTS}{header}: pass")).is_err(),
                "{header}"
            );
        }
    }

    #[test]
    fn reject_unresolved_and_shadowed_imports() {
        for prefix in [
            "",
            "from .hypothesis import given, strategies as st",
            "from other import given, strategies as st",
            &format!("{IMPORTS}st = fake"),
            &format!("{IMPORTS}from other import given"),
            &format!("{IMPORTS}import other as st"),
            &format!("{IMPORTS}from other import *"),
            &format!("{IMPORTS}def given(): pass"),
            &format!("{IMPORTS}@custom\ndef helper(): pass"),
            &format!("{IMPORTS}def helper(x=setattr(st, 'integers', fake)): pass"),
            &format!("{IMPORTS}def helper(x=(st := fake)): pass"),
            &format!("{IMPORTS}from other import int"),
            &format!("{IMPORTS}st.integers = fake"),
        ] {
            let source =
                format!("{prefix}\n@given(n=st.integers())\ndef test_example(n: int): pass");
            assert!(parse(&source).is_err(), "{source}");
        }
    }
}
