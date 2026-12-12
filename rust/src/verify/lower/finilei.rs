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

// A plain exported function can return the very same constructor call.
// Require explicit adapter provenance as well as a direct generated call.
fn public_variant(pm: &ParsedModule, attr: &str) -> Option<usize> {
    pm.require_unique(attr).ok()?;
    let py::Stmt::FunctionDef(f) = &pm.stmts[*pm.functions.get(attr)?] else {
        return None;
    };
    if !pm.source[..f.range.start().to_usize()].ends_with("# Finilei variant\n") {
        return None;
    }
    let [py::Stmt::Return(ret)] = f.body.as_slice() else {
        return None;
    };
    let call = ret.value.as_deref()?.as_call_expr()?;
    let name = call.func.as_name_expr()?.id.as_str();
    pm.require_unique(name).ok()?;
    name.starts_with("FiniVariant")
        .then_some(*pm.classes.get(name)?)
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
        if self.static_only {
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

    pub(in super::super) fn finilei_some_class(&self, path: &str, ty: &Type) -> Option<String> {
        let tag = match ty {
            Type::Str => "str",
            Type::Int => "int",
            Type::Bool => "bool",
            Type::Enum(name) | Type::Dataclass(name) => {
                let (module, idx) = if matches!(ty, Type::Enum(_)) {
                    let m = self.enum_meta.get(name)?;
                    (&m.module, m.class_stmt_idx)
                } else {
                    let m = self.dataclass_meta.get(name)?;
                    (&m.module, m.class_stmt_idx)
                };
                if module != path {
                    return None;
                }
                let py::Stmt::ClassDef(c) = &self.loader.get(path).stmts[idx] else {
                    return None;
                };
                c.name.as_str()
            }
            _ => return None,
        };
        Some(format!("FiniSome{tag}"))
    }

    pub(in super::super) fn paired_finilei_options(
        &mut self,
        left: &Type,
        right: &Type,
    ) -> Result<Option<Type>, VerifyError> {
        let (Type::Dataclass(a), Type::Dataclass(b)) = (left, right) else {
            return Ok(None);
        };
        let (Some(a), Some(b)) = (self.dataclass_meta.get(a), self.dataclass_meta.get(b)) else {
            return Ok(None);
        };
        if a.module != b.module || !a.module.starts_with("fini'") {
            return Ok(None);
        }
        let pm = self.loader.get(&a.module);
        let (py::Stmt::ClassDef(x), py::Stmt::ClassDef(y)) =
            (&pm.stmts[a.class_stmt_idx], &pm.stmts[b.class_stmt_idx])
        else {
            return Ok(None);
        };
        let variants = match (x.name.as_str(), y.name.as_str()) {
            ("FiniNothing", n) if n.starts_with("FiniSome") => vec![right.clone(), left.clone()],
            (n, "FiniNothing") if n.starts_with("FiniSome") => vec![left.clone(), right.clone()],
            _ => return Ok(None),
        };
        self.intern_union(variants, None, false, false).map(Some)
    }

    pub(in super::super) fn finilei_option(
        &mut self,
        module: &str,
        attr: &py::ExprAttribute,
        args: &py::Arguments,
        env: &LocalEnv,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let py::Expr::Name(n) = attr.value.as_ref() else {
            return Ok(None);
        };
        let ctor = attr.attr.as_str();
        if !matches!(ctor, "Some" | "Nothing") {
            return Ok(None);
        }
        let root = n.id.as_str();
        self.resolve_finilei(module, root)?;
        let pm = self.loader.get(module);
        let Some(path) = pm
            .module_imports
            .get(root)
            .filter(|p| p.starts_with("fini'"))
            .cloned()
        else {
            return Ok(None);
        };
        pm.require_unique(root)?;
        if env.vars.contains_key(root)
            || env.local_fns.contains_key(root)
            || !args.keywords.is_empty()
        {
            return Err(self.err_node(
                module,
                attr.range(),
                "shadowed or unsupported Finilei option constructor",
            ));
        }
        let (class, values, types) = match (ctor, args.args.as_ref()) {
            ("Nothing", []) => ("FiniNothing".to_string(), vec![], vec![]),
            ("Some", [arg]) => {
                let (expr, ty) = self.lower_bound_value(module, arg, env, None, None)?;
                let Some(class) = self.finilei_some_class(&path, &ty) else {
                    return Ok(None);
                };
                (class, vec![expr], vec![ty])
            }
            _ => return Ok(None),
        };
        let Some(&idx) = self.loader.get(&path).classes.get(&class) else {
            return Ok(None);
        };
        let Type::Dataclass(name) = self.register_class_type(&path, idx)? else {
            return Ok(None);
        };
        if !self.dataclass_meta[&name]
            .fields
            .iter()
            .map(|f| &f.ty)
            .eq(&types)
        {
            return Ok(None);
        }
        Ok(Some((
            Expr::DataclassCtor {
                type_name: name.clone(),
                qualified: false,
                args: values,
            },
            Type::Dataclass(name),
        )))
    }

    // The runtime has a single class per wrapper. The typed model
    // specializes it for each payload, so recover the matching alternatives
    // from the subject, never from an unrelated module's spelling.
    pub(in super::super) fn finilei_targets(
        &mut self,
        module: &str,
        node: &py::Expr,
        subject: &Type,
        env: &LocalEnv,
    ) -> Result<Option<Vec<Type>>, VerifyError> {
        let py::Expr::Attribute(a) = node else {
            return Ok(None);
        };
        let py::Expr::Name(n) = a.value.as_ref() else {
            return Ok(None);
        };
        let attr = a.attr.as_str();
        let root = n.id.as_str();
        self.resolve_finilei(module, root)?;
        let pm = self.loader.get(module);
        let Some(path) = pm
            .module_imports
            .get(root)
            .filter(|p| p.starts_with("fini'"))
        else {
            return Ok(None);
        };
        pm.require_unique(root)?;
        if env.vars.contains_key(root) || env.local_fns.contains_key(root) {
            return Err(self.err_node(module, node.range(), "shadowed Finilei module"));
        }
        let members = match subject {
            Type::Union(name) => self.unions[self.union_indices[name]]
                .member_types
                .as_slice(),
            ty => std::slice::from_ref(ty),
        };
        let (prefix, opposite) = match attr {
            "Some" => ("FiniSome", "FiniNothing"),
            "Nothing" => ("FiniNothing", "FiniSome"),
            "Ok" => ("FiniOk", "FiniErr"),
            "Err" => ("FiniErr", "FiniOk"),
            _ => {
                let Some(class) = public_variant(self.loader.get(path), attr) else {
                    return Ok(None);
                };
                for ty in members {
                    if let Type::Dataclass(name) = ty
                        && let Some(meta) = self.dataclass_meta.get(name)
                        && &meta.module == path
                        && meta.class_stmt_idx == class
                    {
                        return Ok(Some(vec![ty.clone()]));
                    }
                }
                return Err(self.err_node(
                    module,
                    node.range(),
                    "variant does not belong to this Finilei subject",
                ));
            }
        };
        let mut targets = vec![];
        for ty in members {
            if let Type::Dataclass(name) = ty
                && let Some(meta) = self.dataclass_meta.get(name)
                && &meta.module == path
                && let py::Stmt::ClassDef(class) = &self.loader.get(path).stmts[meta.class_stmt_idx]
            {
                if class.name.as_str().starts_with(prefix) {
                    targets.push(ty.clone());
                } else if members.len() == 1 && class.name.as_str().starts_with(opposite) {
                    // A specialized caller can pass a single known wrapper.
                    // An empty target set means false. Never infer that
                    // from an open object parameter or a different module.
                    return Ok(Some(vec![]));
                }
            }
        }
        if targets.is_empty() {
            return Err(self.err_node(module, node.range(), "unresolved Finilei wrapper type"));
        }
        Ok(Some(targets))
    }

    // Accept only actual public zero-field constructors in the translated
    // module. Every source member must map to the same target enum.
    fn finilei_from_enum(
        &mut self,
        module: &str,
        root: &str,
        src: &str,
        value: Expr,
        line: usize,
    ) -> Result<(Expr, Type), VerifyError> {
        let bad = || {
            VerifyError::new(format!(
                "line {line}: incomplete or ambiguous Finilei constructor mapping"
            ))
        };
        self.resolve_finilei(module, root)?;
        let path = self
            .loader
            .get(module)
            .module_imports
            .get(root)
            .filter(|p| p.starts_with("fini'"))
            .cloned()
            .ok_or_else(bad)?;
        let info = self.enum_meta.get(src).ok_or_else(bad)?;
        let py::Stmt::ClassDef(def) = &self.loader.get(&info.module).stmts[info.class_stmt_idx]
        else {
            return Err(bad());
        };
        let mut seen = HashSet::new();
        let mut pairs = vec![];
        for (member, raw) in &self.enums[self.enum_indices[src]].members {
            if !seen.insert(raw) {
                return Err(bad());
            }
            let mut candidates = def
                .body
                .iter()
                .filter_map(|s| match s {
                    py::Stmt::Assign(a) if a.targets.len() == 1 => {
                        a.targets[0].as_name_expr().map(|n| n.id.as_str())
                    }
                    _ => None,
                })
                .filter(|m| sanitize_ident(m) == *member);
            let name = candidates.next().ok_or_else(bad)?;
            if candidates.next().is_some() || !name.is_ascii() {
                return Err(bad());
            }
            let ctor = name
                .split('_')
                .filter(|s| !s.is_empty())
                .map(|s| s[..1].to_ascii_uppercase() + &s[1..])
                .collect::<String>();
            pairs.push((member.clone(), ctor));
        }
        let mut arms = vec![];
        let mut dest = None;
        for (member, ctor) in pairs {
            let pm = self.loader.get(&path);
            let idx = *pm.functions.get(&ctor).ok_or_else(bad)?;
            let py::Stmt::FunctionDef(f) = &pm.stmts[idx] else {
                return Err(bad());
            };
            let Some(py::Expr::Name(n)) = f.returns.as_deref() else {
                return Err(bad());
            };
            if !f.parameters.is_empty() || !n.id.starts_with("FiniEnum") {
                return Err(bad());
            }
            let idx = *pm.classes.get(n.id.as_str()).ok_or_else(bad)?;
            let Type::Enum(target) = self.register_class_type(&path, idx)? else {
                return Err(bad());
            };
            if dest.as_ref().is_some_and(|d| d != &target) {
                return Err(bad());
            }
            let (variant, _) = self.enums[self.enum_indices[&target]]
                .members
                .iter()
                .find(|(_, raw)| *raw == ctor)
                .ok_or_else(bad)?;
            arms.push((
                MatchPattern::Ctor(member),
                Expr::EnumLit {
                    enum_name: target.clone(),
                    member: variant.clone(),
                },
            ));
            dest = Some(target);
        }
        Ok((
            Expr::Match {
                scrutinee: Box::new(value),
                arms,
            },
            Type::Enum(dest.ok_or_else(bad)?),
        ))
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
        if self
            .loader
            .get(module)
            .imported_call(&call.func, env, "finilei.interop", "from_enum")
        {
            return self.finilei_from_enum(module, target.id.as_str(), &src, value, line);
        }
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
