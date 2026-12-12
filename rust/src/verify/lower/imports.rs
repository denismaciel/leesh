//! Module loading and import/symbol resolution across workspace source roots.

use super::VerifyError;

#[path = "finilei.rs"]
mod finilei;
use crate::verify::spec::{FileSpecs, LineIndex, extract_file_specs};
use ruff_python_ast as py;
use ruff_python_ast::visitor::{self, Visitor};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub(super) struct ImportTarget {
    pub(super) module: String,
    pub(super) name: String,
}

pub(super) struct ParsedModule {
    pub(super) runtime: super::runtime::Contracts,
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
    ambiguous: HashSet<String>,
    unsupported_exports: HashMap<String, String>,
}

pub(super) enum ResolvedSymbol {
    Class { module: String, stmt_idx: usize },
    Function { module: String, stmt_idx: usize },
    Constant { module: String, stmt_idx: usize },
    TypeAlias { module: String, stmt_idx: usize },
    Stdlib(String),
}

pub(super) struct ModuleLoader {
    pub(super) python_mode: bool,
    pub(super) src_roots: Vec<PathBuf>,
    pub(super) workspace_root: Option<PathBuf>,
    pub(super) modules: HashMap<String, ParsedModule>,
    active_constants: HashSet<(String, usize)>,
}

impl ModuleLoader {
    pub(super) fn new(src_roots: Vec<PathBuf>, workspace_root: Option<PathBuf>) -> Self {
        Self {
            python_mode: false,
            src_roots,
            workspace_root,
            modules: HashMap::new(),
            active_constants: HashSet::new(),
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
        self.load_source(module_name, path, source)
    }

    fn load_source(
        &mut self,
        module_name: &str,
        path: &Path,
        source: String,
    ) -> Result<(), VerifyError> {
        let display_path = self.compute_display_path(path);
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
        let mut bindings = HashSet::new();
        let mut indirect = IndirectBindings::default();
        let mut ambiguous = HashSet::new();
        let mut bind = |name: &str| {
            if name == "*" || !bindings.insert(name.to_string()) {
                ambiguous.insert(name.to_string());
            }
        };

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
                        bind(local.as_str());
                        module_imports.insert(local, full);
                    }
                }
                py::Stmt::ImportFrom(imp) => {
                    let target_mod =
                        resolve_import_module(&package, imp.module.as_deref(), imp.level);
                    for alias in &imp.names {
                        if alias.name.as_str() == "*" {
                            bind("*");
                            continue;
                        }
                        let local = alias
                            .asname
                            .as_ref()
                            .unwrap_or(&alias.name)
                            .as_str()
                            .to_string();
                        bind(local.as_str());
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
                    bind(c.name.as_str());
                    classes.insert(c.name.as_str().to_string(), idx);
                }
                py::Stmt::FunctionDef(f) => {
                    bind(f.name.as_str());
                    functions.insert(f.name.as_str().to_string(), idx);
                }
                py::Stmt::TypeAlias(ta) => {
                    if let py::Expr::Name(n) = ta.name.as_ref() {
                        bind(n.id.as_str());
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
                        bind(name.as_str());
                        constants.insert(name, idx);
                    } else {
                        indirect.visit_stmt(stmt);
                    }
                }
                py::Stmt::AnnAssign(a) => {
                    if let py::Expr::Name(n) = a.target.as_ref()
                        && a.value.is_some()
                    {
                        bind(n.id.as_str());
                        constants.insert(n.id.as_str().to_string(), idx);
                    }
                }
                _ => indirect.visit_stmt(stmt),
            }
        }
        ambiguous.extend(indirect.0);

        self.modules.insert(
            module_name.to_string(),
            ParsedModule {
                runtime: Default::default(),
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
                ambiguous,
                unsupported_exports: HashMap::new(),
            },
        );
        if self.python_mode {
            if self.modules[module_name]
                .imports
                .values()
                .any(|i| i.module == "leesh_core")
                && self.src_roots.iter().any(|r| {
                    r.join("leesh_core.py").exists() || r.join("leesh_core/__init__.py").exists()
                })
            {
                return Err(VerifyError::new("workspace shadows the leesh_core runtime"));
            }
            super::runtime::prepare(self.modules.get_mut(module_name).unwrap())?;
        }
        Ok(())
    }

    pub(super) fn load_module(&mut self, module_name: &str) -> Result<bool, VerifyError> {
        if self.modules.contains_key(module_name) {
            return Ok(true);
        }
        if self.python_mode && module_name == "leesh_core" {
            if self.src_roots.iter().any(|r| {
                r.join("leesh_core.py").exists() || r.join("leesh_core/__init__.py").exists()
            }) {
                return Err(VerifyError::new("workspace shadows the leesh_core runtime"));
            }
            self.load_source(
                module_name,
                Path::new("leesh_core/__init__.py"),
                super::runtime::SOURCE.to_owned(),
            )?;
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
        self.resolve_symbol_inner(from_module, name, false)
    }

    fn resolve_symbol_inner(
        &mut self,
        from_module: &str,
        name: &str,
        qualified: bool,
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

            if qualified {
                pm.require_unique(&cur_name)?;
            }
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

impl ParsedModule {
    pub(super) fn imported_call(
        &self,
        func: &py::Expr,
        env: &super::LocalEnv,
        module: &str,
        symbol: &str,
    ) -> bool {
        let global = |name: &str| {
            !env.vars.contains_key(name)
                && !env.local_fns.contains_key(name)
                && !self.constants.contains_key(name)
                && !self.classes.contains_key(name)
                && !self.functions.contains_key(name)
        };
        match func {
            py::Expr::Name(n) if global(n.id.as_str()) => self
                .imports
                .get(n.id.as_str())
                .is_some_and(|t| t.module == module && t.name == symbol),
            py::Expr::Attribute(a) if a.attr.as_str() == symbol => {
                matches!(a.value.as_ref(),py::Expr::Name(n) if global(n.id.as_str()) && self.module_imports.get(n.id.as_str()).is_some_and(|m|m==module))
            }
            _ => false,
        }
    }

    // Only diagnose a dynamic import when the resolver reaches this function.
    // Unused module-level loaders must not block unrelated static proofs.
    pub(super) fn dynamic_import(
        &self,
        func: &py::StmtFunctionDef,
    ) -> Option<ruff_text_size::TextRange> {
        use ruff_text_size::Ranged;
        struct Search<'a>(&'a ParsedModule, Option<ruff_text_size::TextRange>);
        impl<'a> Visitor<'a> for Search<'_> {
            fn visit_expr(&mut self, expr: &'a py::Expr) {
                if let py::Expr::Call(call) = expr
                    && (self.0.imported_call(
                        &call.func,
                        &super::LocalEnv::default(),
                        "importlib",
                        "import_module",
                    ) || matches!(call.func.as_ref(),py::Expr::Name(n) if n.id.as_str()=="__import__"))
                {
                    self.1.get_or_insert(call.range());
                }
                visitor::walk_expr(self, expr);
            }
        }
        let mut search = Search(self, None);
        for stmt in &func.body {
            search.visit_stmt(stmt);
        }
        search.1
    }
}

/// A conditional import, unpacking or rebinding can replace an otherwise
/// unambiguous module export. Do not descend into function or class scopes.
#[derive(Default)]
struct IndirectBindings(HashSet<String>);

impl<'a> Visitor<'a> for IndirectBindings {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        match stmt {
            py::Stmt::ClassDef(c) => {
                self.0.insert(c.name.to_string());
            }
            py::Stmt::FunctionDef(f) => {
                self.0.insert(f.name.to_string());
            }
            _ => visitor::walk_stmt(self, stmt),
        }
    }

    fn visit_alias(&mut self, alias: &'a py::Alias) {
        let name = alias.asname.as_ref().unwrap_or(&alias.name).as_str();
        self.0.insert(name.split('.').next().unwrap_or(name).into());
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        if let py::Expr::Name(n) = expr
            && n.ctx != py::ExprContext::Load
        {
            self.0.insert(n.id.to_string());
        }
        visitor::walk_expr(self, expr);
    }
}

impl ParsedModule {
    pub(super) fn require_unique(&self, name: &str) -> Result<(), VerifyError> {
        if self.ambiguous.contains(name) || self.ambiguous.contains("*") {
            return Err(VerifyError::new(format!(
                "ambiguous module binding `{}.{name}`",
                self.module_name
            )));
        }
        Ok(())
    }
}

impl super::Lowerer {
    /// Resolve only explicitly imported workspace modules. Local receivers and
    /// class members continue through the ordinary expression/call lowerers.
    pub(super) fn workspace_member(
        &mut self,
        module: &str,
        attr: &py::ExprAttribute,
        env: &super::LocalEnv,
    ) -> Result<Option<ResolvedSymbol>, VerifyError> {
        let Some(receiver) = super::expr_path(&attr.value) else {
            return Ok(None);
        };
        let root = receiver.split('.').next().unwrap();
        if env.vars.contains_key(root)
            || env.local_fns.contains_key(root)
            || (root == "self" && env.current_self.is_some())
            || (root == "cls" && env.current_cls.is_some())
        {
            return Ok(None);
        }
        if self.python_mode && receiver == root {
            self.resolve_finilei(module, root)?;
        }
        let pm = self.loader.get(module);
        let path = if let Some(path) = pm.module_imports.get(root) {
            // import pkg.constants binds pkg, not the submodule itself.
            if path.starts_with(&format!("{root}.")) && receiver != *path
                || !path.starts_with(&format!("{root}.")) && receiver != root
            {
                return Ok(None);
            }
            pm.require_unique(root)?;
            path.clone()
        } else if let Some(import) = pm.imports.get(root).cloned() {
            if receiver != root || is_stdlib_module(&import.module) {
                return Ok(None);
            }
            pm.require_unique(root)?;
            let path = format!("{}.{}", import.module, import.name);
            if !self.loader.load_module(&path)? {
                return Ok(None);
            }
            // 'from pkg import child' prefers an existing attribute of pkg.
            // Never guess that it means the file when both bindings exist.
            if self.loader.load_module(&import.module)? {
                let package = self.loader.get(&import.module);
                let name = &import.name;
                package.require_unique(name)?;
                if package.classes.contains_key(name)
                    || package.constants.contains_key(name)
                    || package.type_aliases.contains_key(name)
                    || package.functions.contains_key(name)
                    || package.functions.contains_key("__getattr__")
                    || package.module_imports.get(name).is_some_and(|p| p != &path)
                    || package
                        .imports
                        .get(name)
                        .is_some_and(|t| t.module != import.module || t.name != *name)
                {
                    return Err(VerifyError::new(format!(
                        "ambiguous submodule import `{path}`"
                    )));
                }
            }
            path
        } else {
            return Ok(None);
        };
        if is_stdlib_module(&path) || !self.loader.load_module(&path)? {
            return Ok(None);
        }
        let symbol = self
            .loader
            .resolve_symbol_inner(&path, attr.attr.as_str(), true)?;
        if path.starts_with("fini'")
            && (attr.attr.as_str().starts_with("FiniFold")
                || !matches!(symbol, Some(ResolvedSymbol::Function { .. })))
        {
            let reason = self
                .loader
                .get(&path)
                .unsupported_exports
                .get(attr.attr.as_str())
                .map(String::as_str)
                .unwrap_or("not an exported function");
            return Err(VerifyError::new(format!(
                "unsupported Finilei export `{}`: {reason}",
                attr.attr
            )));
        }
        Ok(symbol)
    }

    pub(super) fn qualified_constant(
        &mut self,
        module: &str,
        idx: usize,
    ) -> Result<(super::Expr, super::Type), VerifyError> {
        let key = (module.to_owned(), idx);
        if !self.loader.active_constants.insert(key.clone()) {
            return Err(VerifyError::new(format!(
                "cyclic qualified constant in `{module}`"
            )));
        }
        // A Dafny prime cannot occur in a Python identifier. Keep imported
        // values distinct from both caller locals and other module globals.
        let name = format!("module'{}'{idx}", module.replace('.', "'"));
        let result = self.register_constant(module, &name, idx);
        self.loader.active_constants.remove(&key);
        let (var, ty) = result?;
        Ok((super::Expr::Var(var), ty))
    }

    pub(super) fn qualified_call(
        &mut self,
        caller: &str,
        module: &str,
        idx: usize,
        call: &py::ExprCall,
        env: &super::LocalEnv,
        line: usize,
    ) -> Result<(super::Expr, super::Type), VerifyError> {
        let py::Stmt::FunctionDef(func) = &self.loader.get(module).stmts[idx] else {
            unreachable!()
        };
        let name = func.name.as_str().to_owned();
        let params = &func.parameters;
        let positional = call.arguments.args.len();
        if positional > params.posonlyargs.len() + params.args.len()
            || call.arguments.keywords.iter().any(|kw| {
                kw.arg.as_ref().is_some_and(|n| {
                    params
                        .posonlyargs
                        .iter()
                        .chain(&params.args)
                        .take(positional.max(params.posonlyargs.len()))
                        .any(|p| p.parameter.name.as_str() == n.as_str())
                })
            })
        {
            return Err(self.err_at(
                caller,
                line,
                format!("invalid argument binding for `{module}.{name}`"),
            ));
        }
        let dafny_name = format!("module'{}'{name}", module.replace('.', "'"));
        let meta = self.register_fn_sig_inner(module, &name, dafny_name, idx, None)?;
        if meta.is_method {
            return Err(self.err_at(
                caller,
                line,
                format!("qualified call `{module}.{name}` requires a pure function"),
            ));
        }
        let (meta, args) = self.bind_helper(caller, &name, meta, call, env, line)?;
        Ok((
            super::Expr::Call {
                callee: meta.name,
                args,
            },
            meta.ret_ty,
        ))
    }
}
