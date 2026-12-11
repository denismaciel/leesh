//! Infer proof domains from a closed subset of Hypothesis, without executing Python.
use super::ir::sanitize_ident;
use ruff_python_ast as py;
use ruff_python_ast::visitor::Visitor;
use std::collections::{HashMap, HashSet};
mod cases;
mod composite;
mod records;
mod sequences;

pub(super) enum Domain {
    Plain,
    Given(Vec<String>),
    Parametrize(Vec<String>),
}

impl Domain {
    pub(super) fn predicates(self) -> Vec<String> {
        match self {
            Self::Plain => vec![],
            Self::Given(exprs) | Self::Parametrize(exprs) => exprs,
        }
    }
}

enum Symbol<'a> {
    Import(String),
    Function,
    Composite(&'a py::StmtFunctionDef),
    Enum(HashSet<&'a str>),
    Record(Vec<(&'a str, &'a py::Expr)>),
}

type Imports<'a> = HashMap<&'a str, Symbol<'a>>;

fn bind<'a>(imports: &mut Imports<'a>, name: &'a str, symbol: Symbol<'a>) -> Result<(), String> {
    if let Some(previous) = imports.get(name) {
        if matches!((previous, &symbol), (Symbol::Import(a), Symbol::Import(b)) if a == b) {
            return Ok(());
        }
        return Err(format!("ambiguous or shadowed binding {name}"));
    }
    imports.insert(name, symbol);
    Ok(())
}

fn resolve(expr: &py::Expr, imports: &Imports<'_>) -> Option<String> {
    match expr {
        py::Expr::Name(n) => match imports.get(n.id.as_str()) {
            Some(Symbol::Import(name)) => Some(name.clone()),
            _ => None,
        },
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
    let mut imports = Imports::new();
    for (i, stmt) in body.iter().enumerate() {
        match stmt {
            py::Stmt::Import(i) => {
                for alias in &i.names {
                    let name = alias.name.as_str();
                    if let Some(local) = &alias.asname {
                        bind(
                            &mut imports,
                            local.as_str(),
                            Symbol::Import(name.to_owned()),
                        )?;
                    } else {
                        let root = name.split('.').next().unwrap();
                        bind(&mut imports, root, Symbol::Import(root.to_owned()))?;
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
                    bind(&mut imports, local.as_str(), Symbol::Import(path))?;
                }
            }
            py::Stmt::FunctionDef(f) if f.range == function.range && f.name == function.name => {
                if ["int", "bool", "str", "list", "tuple"]
                    .iter()
                    .any(|name| imports.contains_key(name))
                {
                    return Err("@given requires unshadowed builtin annotations".into());
                }
                if imports.values().any(|s| matches!(s, Symbol::Composite(_))) {
                    // Composite bodies resolve globals when the test runs.
                    // Refuse subsequent statements that could change those bindings.
                    for later in &body[i..] {
                        let py::Stmt::FunctionDef(other) = later else {
                            return Err("unsupported module binding after composite test".into());
                        };
                        if imports.contains_key(other.name.as_str()) {
                            return Err("shadowed composite binding".into());
                        }
                        if other.range != function.range {
                            check_header(other)?;
                            check_decorators(&imports, other)?;
                        }
                    }
                }
                return Ok(imports);
            }
            py::Stmt::FunctionDef(f) => {
                check_header(f)?;
                let symbol = if let [d] = f.decorator_list.as_slice()
                    && resolve(&d.expression, &imports).as_deref()
                        == Some("hypothesis.strategies.composite")
                {
                    Symbol::Composite(f)
                } else {
                    check_decorators(&imports, f)?;
                    Symbol::Function
                };
                bind(&mut imports, f.name.as_str(), symbol)?;
            }
            py::Stmt::ClassDef(class) => {
                let symbol = records::declaration(&imports, class)?;
                bind(&mut imports, class.name.as_str(), symbol)?;
            }
            py::Stmt::Expr(e) if matches!(e.value.as_ref(), py::Expr::StringLiteral(_)) => {}
            _ => return Err("cannot resolve @given after unsupported module statements".into()),
        }
    }
    Err("@given requires a module-level function".into())
}

fn check_header(f: &py::StmtFunctionDef) -> Result<(), String> {
    let mut check = DynamicHeader(false, None);
    check.visit_parameters(&f.parameters);
    if let Some(ret) = &f.returns {
        check.visit_annotation(ret);
    }
    if check.0 {
        return Err("cannot resolve strategies after a dynamic binding".into());
    }
    Ok(())
}

// Inspect other targets only for dynamic bindings. Their strategy types and
// bounds must not affect a separately selected proof.
fn check_decorators(imports: &Imports<'_>, f: &py::StmtFunctionDef) -> Result<(), String> {
    for decorator in &f.decorator_list {
        let Some(call) = decorator.expression.as_call_expr() else {
            return Err("unsupported decorator in test module".into());
        };
        if !matches!(
            resolve(&call.func, imports).as_deref(),
            Some("hypothesis.given" | "pytest.mark.parametrize")
        ) {
            return Err("unsupported decorator in test module".into());
        }
        let mut check = DynamicHeader(false, Some(imports));
        check.visit_arguments(&call.arguments);
        if check.0 {
            return Err("cannot resolve strategies after a dynamic decorator".into());
        }
    }
    Ok(())
}

struct DynamicHeader<'a>(bool, Option<&'a Imports<'a>>);
impl<'a> Visitor<'a> for DynamicHeader<'_> {
    fn visit_expr(&mut self, expr: &'a py::Expr) {
        self.0 |= match expr {
            py::Expr::Named(_) => true,
            py::Expr::Call(c) => !self.1.is_some_and(|imports| {
                resolve(&c.func, imports)
                    .is_some_and(|name| name.starts_with("hypothesis.strategies."))
                    || matches!(
                        ident(&c.func).and_then(|n| imports.get(n)),
                        Some(Symbol::Composite(_))
                    )
            }),
            _ => false,
        };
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

pub(super) fn domains(source: &str, function: &py::StmtFunctionDef) -> Result<Domain, String> {
    if function.decorator_list.is_empty() {
        return Ok(Domain::Plain);
    }
    let module = ruff_python_parser::parse_module(source).map_err(|e| e.to_string())?;
    let imports = imports_before(&module.syntax().body, function)?;
    infer(&imports, function)
}

fn infer(imports: &Imports<'_>, function: &py::StmtFunctionDef) -> Result<Domain, String> {
    let [decorator] = function.decorator_list.as_slice() else {
        return Err(
            "only a single @given or @pytest.mark.parametrize decorator is supported".into(),
        );
    };
    let Some(given) = decorator.expression.as_call_expr() else {
        return Err("expected @given(...) or @pytest.mark.parametrize(...)".into());
    };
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
            "test requires ordinary positional-or-keyword parameters without defaults".into(),
        );
    }
    let names = params
        .args
        .iter()
        .map(|p| sanitize_ident(p.name().as_str()))
        .collect::<HashSet<_>>();
    if names.len() != params.args.len() {
        return Err("ambiguous test parameter names after Dafny renaming".into());
    }
    match resolve(&given.func, imports).as_deref() {
        Some("pytest.mark.parametrize") => {
            return cases::parametrize(imports, params, &given.arguments).map(Domain::Parametrize);
        }
        Some("hypothesis.given")
            if given.arguments.args.is_empty() || given.arguments.keywords.is_empty() => {}
        _ => {
            return Err(
                "expected @pytest.mark.parametrize or @given with positional or named strategies"
                    .into(),
            );
        }
    }
    let mut strategies = HashMap::new();
    if !given.arguments.args.is_empty() {
        if given.arguments.args.len() != params.args.len() {
            return Err("positional @given must cover exactly the function parameters".into());
        }
        for (p, arg) in params.args.iter().zip(&given.arguments.args) {
            strategies.insert(p.name().as_str(), arg);
        }
    }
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
        let expr = strategies
            .get(name)
            .ok_or_else(|| format!("missing strategy for {name}"))?;
        let annotation = p
            .annotation()
            .ok_or_else(|| format!("missing annotation for {name}"))?;
        let target = super::ir::sanitize_ident(name);
        predicates.extend(strategy(imports, &target, annotation, expr, 0)?);
    }
    Ok(Domain::Given(predicates))
}

fn ident(expr: &py::Expr) -> Option<&str> {
    expr.as_name_expr().map(|n| n.id.as_str())
}

fn strategy(
    imports: &Imports<'_>,
    target: &str,
    annotation: &py::Expr,
    expr: &py::Expr,
    depth: usize,
) -> Result<Vec<String>, String> {
    if depth > 16 {
        return Err("strategy nesting limit exceeded".into());
    }
    let call = expr
        .as_call_expr()
        .ok_or_else(|| format!("expected strategy call for {target}"))?;
    let args = &call.arguments;
    if let Some(Symbol::Composite(f)) = ident(&call.func).and_then(|name| imports.get(name)) {
        if depth != 0 || !args.is_empty() {
            return Err("expected a top-level composite without arguments".into());
        }
        return composite::predicates(imports, target, annotation, f);
    }
    match resolve(&call.func, imports).as_deref() {
        Some("hypothesis.strategies.integers") if ident(annotation) == Some("int") => {
            let mut out = Vec::new();
            integers(target, args, &mut out)?;
            Ok(out)
        }
        Some("hypothesis.strategies.booleans")
            if ident(annotation) == Some("bool") && args.is_empty() =>
        {
            Ok(vec![])
        }
        Some("hypothesis.strategies.text") => {
            sequences::sequence(imports, target, annotation, args, true, depth)
        }
        Some("hypothesis.strategies.lists") => {
            sequences::sequence(imports, target, annotation, args, false, depth)
        }
        Some("hypothesis.strategies.builds") => {
            let [record, positional @ ..] = args.args.as_slice() else {
                return Err("builds() requires a record".into());
            };
            let mut out = vec![];
            for field in records::parts(
                imports,
                target,
                annotation,
                record,
                positional,
                &args.keywords,
            )? {
                out.extend(strategy(
                    imports,
                    &field.target,
                    field.ty,
                    field.value,
                    depth + 1,
                )?);
            }
            Ok(out)
        }
        Some("hypothesis.strategies.one_of")
            if args.keywords.is_empty() && !args.args.is_empty() =>
        {
            let mut alternatives = vec![];
            let choices = match args.args.as_slice() {
                [xs @ (py::Expr::List(_) | py::Expr::Tuple(_))] => cases::values(xs)?,
                xs => xs,
            };
            for arg in choices {
                let terms = strategy(imports, target, annotation, arg, depth + 1)?;
                if terms.is_empty() {
                    alternatives.push("true".to_owned());
                } else {
                    alternatives.push(format!("({})", terms.join(" && ")));
                }
            }
            if alternatives.iter().any(|a| a == "true") {
                return Ok(vec![]);
            }
            Ok(vec![format!("({})", alternatives.join(" || "))])
        }
        Some("hypothesis.strategies.just" | "hypothesis.strategies.sampled_from")
            if args.keywords.is_empty() && args.args.len() == 1 =>
        {
            let expr = &args.args[0];
            let values =
                if resolve(&call.func, imports).as_deref() == Some("hypothesis.strategies.just") {
                    args.args.as_slice()
                } else if let Some(name) = ident(expr)
                    && ident(annotation) == Some(name)
                    && matches!(imports.get(name), Some(Symbol::Enum(_)))
                {
                    return Ok(vec![]);
                } else {
                    cases::values(expr)?
                };
            let alternatives = values
                .iter()
                .map(|value| {
                    cases::literal(imports, annotation, value)
                        .map(|literal| format!("{target} == {literal}"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(vec![format!("({})", alternatives.join(" || "))])
        }
        _ => Err(format!(
            "unsupported @given strategy or mismatched annotation for {target}"
        )),
    }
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
        domains(source, f).map(|d| match d {
            Domain::Plain => None,
            other => Some(other.predicates()),
        })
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
            "@given(st.integers())\ndef f(n: int, m: int)",
            "@given(st.integers(), m=st.integers())\ndef f(n: int, m: int)",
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
