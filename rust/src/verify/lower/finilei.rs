//! Optional Finilei 0.6 adapter. Resolve only literal bindings through a
//! verified import wrapper. Never import or execute the workspace's Python.
use super::super::*;
use super::{ParsedModule, ResolvedSymbol};
use std::process::{Command, Stdio};

fn component(s: &str) -> bool {
    !s.is_empty()
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !s.as_bytes()[0].is_ascii_digit()
}

fn wrapper(pm: &ParsedModule, idx: usize) -> bool {
    let py::Stmt::FunctionDef(f) = &pm.stmts[idx] else {
        return false;
    };
    let p = &f.parameters;
    if f.is_async
        || !f.decorator_list.is_empty()
        || p.args.len() != 2
        || !p.posonlyargs.is_empty()
        || !p.kwonlyargs.is_empty()
        || p.vararg.is_some()
        || p.kwarg.is_some()
        || p.args[0].parameter.name.as_str() != "package"
        || p.args[1].parameter.name.as_str() != "name"
        || pm.module_imports.get("importlib").map(String::as_str) != Some("importlib")
        || pm.require_unique("importlib").is_err()
    {
        return false;
    }
    let mut stmts = f.body.iter();
    let mut stmt = stmts.next();
    if stmt.is_some_and(is_docstring_stmt) {
        stmt = stmts.next();
    }
    let Some(py::Stmt::Return(r)) = stmt else {
        return false;
    };
    let Some(expr) = &r.value else { return false };
    use py::comparable::ComparableExpr;
    let expected =
        ruff_python_parser::parse_expression("importlib.import_module(f'{package}.{name}')")
            .expect("static import expression")
            .into_syntax();
    stmts.next().is_none()
        && ComparableExpr::from(expr.as_ref()) == ComparableExpr::from(expected.body.as_ref())
}

fn translate(binary: &Path, path: &Path) -> Result<(String, HashMap<String, String>), VerifyError> {
    let io = |e| VerifyError::new(format!("Finilei adapter failed: {e}"));
    if !binary.is_absolute() {
        return Err(VerifyError::new(
            "LEESH_FINILEI_ADAPTER requires an absolute path",
        ));
    }

    let out = Command::new(binary)
        .arg(path)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(io)?;
    if !out.status.success() {
        return Err(VerifyError::new(format!(
            "Finilei translation failed: {}",
            String::from_utf8_lossy(&out.stderr)
                .chars()
                .take(400)
                .collect::<String>()
        )));
    }
    let errors = String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter_map(|line| {
            let (name, reason) = line.split_once(": ")?;
            Some((name.to_owned(), reason.to_owned()))
        })
        .collect();
    let source = String::from_utf8(out.stdout)
        .map_err(|_| VerifyError::new("invalid Finilei adapter output"))?;
    Ok((source, errors))
}

impl Lowerer {
    pub(in super::super) fn resolve_finilei(
        &mut self,
        module: &str,
        root: &str,
    ) -> Result<(), VerifyError> {
        let pm = self.loader.get(module);
        if pm.module_imports.contains_key(root) {
            return Ok(());
        }
        let Some(&idx) = pm.constants.get(root) else {
            return Ok(());
        };
        let py::Stmt::Assign(assign) = &pm.stmts[idx] else {
            return Ok(());
        };
        let py::Expr::Call(call) = assign.value.as_ref() else {
            return Ok(());
        };
        let py::Expr::Name(loader) = call.func.as_ref() else {
            return Ok(());
        };
        let [
            py::Expr::StringLiteral(package),
            py::Expr::StringLiteral(name),
        ] = call.arguments.args.as_ref()
        else {
            return Ok(());
        };
        let (package, name) = (package.value.to_str(), name.value.to_str());
        if !call.arguments.keywords.is_empty()
            || !package.split('.').all(component)
            || !component(name)
        {
            return Ok(());
        }
        let Some(binary) = std::env::var_os("LEESH_FINILEI_ADAPTER") else {
            return Ok(());
        };
        let dotted = format!("{package}.{name}");
        let relative = dotted.replace('.', "/");
        let files: Vec<_> = self
            .loader
            .src_roots
            .iter()
            .map(|r| r.join(format!("{relative}.fini")))
            .filter(|p| p.is_file())
            .collect();
        if files.is_empty() {
            return Ok(());
        }
        pm.require_unique(root)?;
        pm.require_unique(loader.id.as_str())?;
        let loader_name = loader.id.to_string();
        let Some(ResolvedSymbol::Function {
            module: source,
            stmt_idx,
        }) = self.loader.resolve_symbol(module, &loader_name)?
        else {
            return Ok(());
        };
        let pm = self.loader.get(&source);
        if !wrapper(pm, stmt_idx) {
            return Ok(());
        }
        let py::Stmt::FunctionDef(f) = &pm.stmts[stmt_idx] else {
            unreachable!()
        };
        pm.require_unique(f.name.as_str())?;
        if files.len() != 1
            || self
                .loader
                .src_roots
                .iter()
                .any(|r| r.join(format!("{relative}.py")).exists() || r.join(&relative).is_dir())
        {
            return Err(VerifyError::new(format!(
                "ambiguous Finilei module `{dotted}`"
            )));
        }
        let alias = format!("fini'{dotted}");
        if !self.loader.modules.contains_key(&alias) {
            let (text, errors) = translate(Path::new(&binary), &files[0])?;
            self.loader.load_source(&alias, &files[0], text)?;
            let translated = self.loader.modules.get_mut(&alias).unwrap();
            translated.display_path.push_str(" (translated model)");
            translated.unsupported_exports = errors;
        }
        self.loader
            .modules
            .get_mut(module)
            .unwrap()
            .module_imports
            .insert(root.into(), alias);
        Ok(())
    }

    pub(in super::super) fn finilei_enum(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let bad = || {
            VerifyError::new(format!(
                "line {line}: expected a Finilei variant and a complete Python enum mapping"
            ))
        };
        let [py::Expr::Name(target), arg] = call.arguments.args.as_ref() else {
            return Err(bad());
        };
        let py::Expr::Name(import) = call.func.as_ref() else {
            return Err(bad());
        };
        let pm = self.loader.get(module);
        pm.require_unique(import.id.as_str())?;
        pm.require_unique(target.id.as_str())?;
        if !call.arguments.keywords.is_empty()
            || env.vars.contains_key(target.id.as_str())
            || env.local_fns.contains_key(target.id.as_str())
        {
            return Err(bad());
        }
        let (value, Type::Enum(src)) = self.lower_expr(module, arg, env, None)? else {
            return Err(bad());
        };
        if !self
            .enum_meta
            .get(&src)
            .is_some_and(|meta| meta.module.starts_with("fini'"))
        {
            return Err(bad());
        }
        let Type::Enum(dest) = self.lower_type(module, &call.arguments.args[0])? else {
            return Err(bad());
        };
        let mut arms = vec![];
        for (member, raw) in &self.enums[self.enum_indices[&src]].members {
            if !raw.is_ascii()
                || !raw.starts_with(|c: char| c.is_ascii_uppercase())
                || !raw.bytes().all(|c| c.is_ascii_alphanumeric())
            {
                return Err(bad());
            }
            let spelling = crate::verify::ir::snake_case(raw);
            let name = sanitize_ident(&spelling);
            let members = &self.enums[self.enum_indices[&dest]].members;
            let info = &self.enum_meta[&dest];
            let py::Stmt::ClassDef(def) = &self.loader.get(&info.module).stmts[info.class_stmt_idx]
            else {
                return Err(bad());
            };
            // Sanitization may have appended an underscore for a Dafny keyword.
            let original = def
                .body
                .iter()
                .filter_map(|s| match s {
                    py::Stmt::Assign(a) if a.targets.len() == 1 => {
                        a.targets[0].as_name_expr().map(|n| n.id.as_str())
                    }
                    _ => None,
                })
                .find(|m| sanitize_ident(m) == name);
            if let Some(original) = original
                && original != spelling
            {
                return Err(bad());
            }
            let convert = |member: String| Expr::EnumLit {
                enum_name: dest.clone(),
                member,
            };
            let arm = if original.is_some() && members.iter().any(|(m, _)| m == &name) {
                convert(name)
            } else {
                // A missing Python member raises. Prove this variant is unreachable.
                Expr::Assert {
                    expr: "false".into(),
                    loc: Some(self.loc_at(module, line)),
                    body: Box::new(convert(members.first().ok_or_else(bad)?.0.clone())),
                }
            };
            arms.push((MatchPattern::Ctor(member.clone()), arm));
        }
        Ok((
            Expr::Match {
                scrutinee: Box::new(value),
                arms,
            },
            Type::Enum(dest),
        ))
    }
}
