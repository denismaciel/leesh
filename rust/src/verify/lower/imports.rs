//! Module loading and import/symbol resolution across workspace source roots.

use super::VerifyError;
use crate::verify::spec::{FileSpecs, LineIndex, extract_file_specs};
use ruff_python_ast as py;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub(super) struct ImportTarget {
    pub(super) module: String,
    pub(super) name: String,
}

pub(super) struct ParsedModule {
    #[allow(dead_code)]
    pub(super) module_name: String,
    #[allow(dead_code)]
    pub(super) path: PathBuf,
    pub(super) display_path: String,
    pub(super) source: String,
    pub(super) line_index: LineIndex,
    pub(super) stmts: Vec<py::Stmt>,
    pub(super) specs: FileSpecs,
    pub(super) imports: HashMap<String, ImportTarget>,
    pub(super) module_imports: HashMap<String, String>,
    pub(super) classes: HashMap<String, usize>,
    pub(super) functions: HashMap<String, usize>,
    pub(super) constants: HashMap<String, usize>,
    pub(super) type_aliases: HashMap<String, usize>,
}

pub(super) enum ResolvedSymbol {
    Class { module: String, stmt_idx: usize },
    Function { module: String, stmt_idx: usize },
    Constant { module: String, stmt_idx: usize },
    TypeAlias { module: String, stmt_idx: usize },
    Stdlib(String),
}

pub(super) struct ModuleLoader {
    pub(super) src_roots: Vec<PathBuf>,
    pub(super) workspace_root: Option<PathBuf>,
    pub(super) modules: HashMap<String, ParsedModule>,
}

impl ModuleLoader {
    pub(super) fn new(src_roots: Vec<PathBuf>, workspace_root: Option<PathBuf>) -> Self {
        Self {
            src_roots,
            workspace_root,
            modules: HashMap::new(),
        }
    }

    pub(super) fn compute_display_path(&self, path: &Path) -> String {
        if let Some(ref root) = self.workspace_root {
            if let Ok(rel) = path.strip_prefix(root) {
                return rel
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "/");
            }
            if let Ok(canon) = path.canonicalize()
                && let Ok(rel) = canon.strip_prefix(root)
            {
                return rel
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "/");
            }
        }
        for sr in &self.src_roots {
            if let Ok(rel) = path.strip_prefix(sr) {
                return rel
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "/");
            }
        }
        path.to_string_lossy()
            .replace(std::path::MAIN_SEPARATOR, "/")
    }

    pub(super) fn load_file(&mut self, module_name: &str, path: &Path) -> Result<(), VerifyError> {
        if self.modules.contains_key(module_name) {
            return Ok(());
        }
        let display_path = self.compute_display_path(path);
        let source = std::fs::read_to_string(path)
            .map_err(|e| VerifyError::new(format!("failed to read {display_path}: {e}")))?;
        let parsed = ruff_python_parser::parse_module(&source).map_err(|e| {
            VerifyError::new(format!("syntax error in {display_path}: {}", e.error))
        })?;
        let stmts: Vec<py::Stmt> = parsed.into_syntax().body.into_iter().collect();
        let line_index = LineIndex::new(&source);
        let specs = extract_file_specs(&source, &stmts, &line_index)
            .map_err(|e| VerifyError::new(format!("{display_path}: {e}")))?;

        let is_init = path.file_name().is_some_and(|f| f == "__init__.py");
        let package = if is_init {
            module_name.to_string()
        } else {
            module_name
                .rsplit_once('.')
                .map_or_else(String::new, |(p, _)| p.to_string())
        };

        let mut imports = HashMap::new();
        let mut module_imports = HashMap::new();
        let mut classes = HashMap::new();
        let mut functions = HashMap::new();
        let mut constants = HashMap::new();
        let mut type_aliases = HashMap::new();

        for (idx, stmt) in stmts.iter().enumerate() {
            match stmt {
                py::Stmt::Import(imp) => {
                    for alias in &imp.names {
                        let full = alias.name.as_str().to_string();
                        let local = alias
                            .asname
                            .as_ref()
                            .map(|a| a.as_str().to_string())
                            .unwrap_or_else(|| full.split('.').next().unwrap_or(&full).to_string());
                        module_imports.insert(local, full);
                    }
                }
                py::Stmt::ImportFrom(imp) => {
                    let target_mod =
                        resolve_import_module(&package, imp.module.as_deref(), imp.level);
                    for alias in &imp.names {
                        if alias.name.as_str() == "*" {
                            continue;
                        }
                        let local = alias
                            .asname
                            .as_ref()
                            .unwrap_or(&alias.name)
                            .as_str()
                            .to_string();
                        imports.insert(
                            local,
                            ImportTarget {
                                module: target_mod.clone(),
                                name: alias.name.as_str().to_string(),
                            },
                        );
                    }
                }
                py::Stmt::ClassDef(c) => {
                    classes.insert(c.name.as_str().to_string(), idx);
                }
                py::Stmt::FunctionDef(f) => {
                    functions.insert(f.name.as_str().to_string(), idx);
                }
                py::Stmt::TypeAlias(ta) => {
                    if let py::Expr::Name(n) = ta.name.as_ref() {
                        type_aliases.insert(n.id.as_str().to_string(), idx);
                    }
                }
                py::Stmt::Assign(a) => {
                    if a.targets.len() == 1
                        && let py::Expr::Name(n) = &a.targets[0]
                    {
                        let name = n.id.as_str().to_string();
                        if looks_like_type_alias_rhs(&a.value) {
                            type_aliases.insert(name.clone(), idx);
                        }
                        constants.insert(name, idx);
                    }
                }
                py::Stmt::AnnAssign(a) => {
                    if let py::Expr::Name(n) = a.target.as_ref()
                        && a.value.is_some()
                    {
                        constants.insert(n.id.as_str().to_string(), idx);
                    }
                }
                _ => {}
            }
        }

        self.modules.insert(
            module_name.to_string(),
            ParsedModule {
                module_name: module_name.to_string(),
                path: path.to_path_buf(),
                display_path,
                source,
                line_index,
                stmts,
                specs,
                imports,
                module_imports,
                classes,
                functions,
                constants,
                type_aliases,
            },
        );
        Ok(())
    }

    pub(super) fn load_module(&mut self, module_name: &str) -> Result<bool, VerifyError> {
        if self.modules.contains_key(module_name) {
            return Ok(true);
        }
        let rel = module_name.replace('.', "/");
        for root in &self.src_roots {
            let file_path = root.join(format!("{rel}.py"));
            if file_path.is_file() {
                self.load_file(module_name, &file_path)?;
                return Ok(true);
            }
            let init_path = root.join(&rel).join("__init__.py");
            if init_path.is_file() {
                self.load_file(module_name, &init_path)?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn get(&self, module_name: &str) -> &ParsedModule {
        &self.modules[module_name]
    }

    pub(super) fn resolve_symbol(
        &mut self,
        from_module: &str,
        name: &str,
    ) -> Result<Option<ResolvedSymbol>, VerifyError> {
        let mut cur_mod = from_module.to_string();
        let mut cur_name = name.to_string();
        let mut visited = HashSet::new();

        loop {
            if !visited.insert((cur_mod.clone(), cur_name.clone())) {
                return Err(VerifyError::new(format!(
                    "cyclic import while resolving `{name}` from `{from_module}`"
                )));
            }
            let pm = self
                .modules
                .get(&cur_mod)
                .ok_or_else(|| VerifyError::new(format!("module `{cur_mod}` not loaded")))?;

            if let Some(&idx) = pm.classes.get(&cur_name) {
                return Ok(Some(ResolvedSymbol::Class {
                    module: cur_mod,
                    stmt_idx: idx,
                }));
            }
            if let Some(&idx) = pm.functions.get(&cur_name) {
                return Ok(Some(ResolvedSymbol::Function {
                    module: cur_mod,
                    stmt_idx: idx,
                }));
            }
            if let Some(&idx) = pm.type_aliases.get(&cur_name)
                && !pm.constants.contains_key(&cur_name)
            {
                return Ok(Some(ResolvedSymbol::TypeAlias {
                    module: cur_mod,
                    stmt_idx: idx,
                }));
            }
            if let Some(&idx) = pm.constants.get(&cur_name) {
                if pm.type_aliases.contains_key(&cur_name) {
                    return Ok(Some(ResolvedSymbol::TypeAlias {
                        module: cur_mod,
                        stmt_idx: idx,
                    }));
                }
                return Ok(Some(ResolvedSymbol::Constant {
                    module: cur_mod,
                    stmt_idx: idx,
                }));
            }
            if let Some(imp) = pm.imports.get(&cur_name).cloned() {
                if is_stdlib_module(&imp.module) {
                    return Ok(Some(ResolvedSymbol::Stdlib(format!(
                        "{}.{}",
                        imp.module, imp.name
                    ))));
                }
                if self.load_module(&imp.module)? {
                    cur_mod = imp.module;
                    cur_name = imp.name;
                    continue;
                }
                return Ok(Some(ResolvedSymbol::Stdlib(format!(
                    "{}.{}",
                    imp.module, imp.name
                ))));
            }
            return Ok(None);
        }
    }
}

pub(super) fn resolve_import_module(package: &str, module: Option<&str>, level: u32) -> String {
    if level == 0 {
        return module.unwrap_or("").to_string();
    }
    let mut parts: Vec<&str> = if package.is_empty() {
        Vec::new()
    } else {
        package.split('.').collect()
    };
    let ascend = (level as usize).saturating_sub(1);
    for _ in 0..ascend {
        parts.pop();
    }
    if let Some(m) = module
        && !m.is_empty()
    {
        parts.extend(m.split('.'));
    }
    parts.join(".")
}

pub(super) fn is_stdlib_module(m: &str) -> bool {
    matches!(
        m.split('.').next().unwrap_or(""),
        "typing"
            | "collections"
            | "dataclasses"
            | "datetime"
            | "enum"
            | "uuid"
            | "types"
            | "abc"
            | "functools"
            | "itertools"
            | "re"
            | "math"
            | "json"
            | "hashlib"
            | "base64"
            | "decimal"
            | "email"
            | "copy"
            | "html"
            | "__future__"
    )
}

pub(super) fn looks_like_type_alias_rhs(expr: &py::Expr) -> bool {
    match expr {
        py::Expr::Name(n) => {
            let s = n.id.as_str();
            matches!(s, "int" | "float" | "str" | "bool" | "bytes" | "None")
                || (s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    && !s
                        .chars()
                        .all(|c| c.is_ascii_uppercase() || c == '_' || c.is_ascii_digit()))
        }
        py::Expr::Subscript(s) => {
            matches!(s.value.as_ref(), py::Expr::Name(n) if matches!(n.id.as_str(), "Literal" | "Union" | "Optional" | "Annotated" | "tuple" | "list" | "set" | "frozenset" | "dict" | "Mapping"))
        }
        py::Expr::BinOp(b) if b.op == py::Operator::BitOr => {
            matches!(b.left.as_ref(), py::Expr::Name(n) if n.id.as_str().chars().next().is_some_and(|c| c.is_ascii_uppercase()) && !n.id.as_str().chars().all(|c| c.is_ascii_uppercase() || c == '_' || c.is_ascii_digit()))
        }
        _ => false,
    }
}
