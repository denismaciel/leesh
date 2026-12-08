//! Python AST -> typed `ModuleIr` lowering with lazy transitive workspace resolution.

use crate::verify::emit_dafny::format_expr_for_spec;
use crate::verify::ir::{
    BinOp, ConstDecl, DataclassDecl, DataclassField, EnumDecl, Expr, FnBody, FunctionDecl,
    MatchPattern, ModuleIr, Param, PreludeNeeds, SourceLoc, Stmt, TimeDeltaArg, Type, UnaryOp,
    UnionDecl, UnionVariant, dafny_module_name, sanitize_ident, to_snake_case_ident,
};
use crate::verify::ir_ops::{
    collect_binder_names, collect_enum_value_uses_expr, collect_enum_value_uses_fn,
    collect_free_vars, collect_standalone_dataclasses, collect_standalone_dataclasses_in_stmts,
    rewrite_captures, rewrite_union_expr, rewrite_union_fn, scan_expr_prelude, scan_fn_prelude,
    scan_spec_text_prelude, subst_expr,
};
use crate::verify::spec::{
    FnSpec, InlineSpec, InlineSpecKind, LineIndex, brace_delta, extract_file_specs,
    is_docstring_stmt, rewrite_self_to_this,
};
use crate::verify::spec_dsl::{SpecTypeContext, desugar_contract};
use ruff_python_ast as py;
use ruff_text_size::Ranged;
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct VerifyError {
    pub message: String,
}

impl VerifyError {
    pub fn new(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
        }
    }
}

impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for VerifyError {}

mod calls;
mod class;
mod comprehensions;
mod expr;
mod helpers;
mod imports;
mod inspect;
mod method_stmt;
mod stmt;
mod types;

pub use inspect::{
    CallableInspect, FileInspectReport, InspectOutcome, UnionCtorInfo, inspect_file,
};

use helpers::*;
use imports::*;

#[derive(Debug, Clone)]
struct DataclassMethodMeta {
    body_idx: usize,
    is_property: bool,
    is_classmethod: bool,
}

#[derive(Debug, Clone)]
struct DataclassMeta {
    module: String,
    class_stmt_idx: usize,
    fields: Vec<DataclassFieldMeta>,
    methods: HashMap<String, DataclassMethodMeta>,
    class_vars: HashMap<String, (Expr, Type)>,
}

#[derive(Debug, Clone)]
struct EnumMeta {
    module: String,
    class_stmt_idx: usize,
    methods: HashMap<String, DataclassMethodMeta>,
}

#[derive(Debug, Clone)]
struct DataclassFieldMeta {
    name: String,
    py_name: String,
    ty: Type,
    default_expr: Option<py::Expr>,
    init: bool,
}

#[derive(Debug, Clone)]
struct FnMeta {
    name: String,
    module: String,
    stmt_idx: usize,
    params: Vec<FnParamMeta>,
    ret_ty: Type,
    is_method: bool,
}

#[derive(Debug, Clone)]
struct FnParamMeta {
    name: String,
    py_name: String,
    ty: Type,
    default_expr: Option<py::Expr>,
}

#[derive(Debug, Clone)]
struct UnionSpec {
    name: String,
    member_types: Vec<Type>,
}

#[derive(Debug, Clone)]
struct VariantNarrowing {
    target_expr: Expr,
    union_name: String,
    ctor_name: String,
    variant_ty: Type,
}

#[derive(Clone, Default)]
struct LocalEnv {
    vars: HashMap<String, (String, Type)>, // py_name -> (dafny_name, type)
    narrowed_some: HashSet<String>,        // dotted py paths proven `is not None` / truthy
    narrowed_variant: HashMap<String, VariantNarrowing>, // dotted py paths narrowed to union variant
    excluded_variants: HashMap<String, HashSet<Type>>, // dotted py paths proven NOT these union variants
    declared_in_method: HashSet<String>, // py_names already declared with `var` in method scope
    current_self: Option<Type>,          // Dataclass or Enum type when lowering a member function
    current_cls: Option<String>,         // dataclass name when lowering a @classmethod
    local_fns: HashMap<String, (String, Vec<FnParamMeta>, Type)>, // lifted nested defs
}

impl LocalEnv {
    fn insert(&mut self, py_name: String, dafny_name: String, ty: Type) {
        self.clear_narrowing_for(&py_name);
        self.vars.insert(py_name, (dafny_name, ty));
    }

    fn insert_method_var(&mut self, py_name: String, dafny_name: String, ty: Type) {
        self.clear_narrowing_for(&py_name);
        self.declared_in_method.insert(py_name.clone());
        self.vars.insert(py_name, (dafny_name, ty));
    }

    fn clear_narrowing_for(&mut self, py_name: &str) {
        let prefix = format!("{py_name}.");
        self.narrowed_some
            .retain(|p| p != py_name && !p.starts_with(&prefix));
        self.narrowed_variant
            .retain(|p, _| p != py_name && !p.starts_with(&prefix));
        self.excluded_variants
            .retain(|p, _| p != py_name && !p.starts_with(&prefix));
    }

    fn with_narrowed(&self, extra_some: &HashSet<String>) -> Self {
        let mut next = self.clone();
        for path in extra_some {
            // For bare variable names, only add if the var actually has Option type.
            if !path.contains('.') {
                if let Some((_, Type::Option(_))) = next.vars.get(path) {
                    next.narrowed_some.insert(path.clone());
                }
            } else {
                // For attribute paths (e.g. `contact.email`), check root var exists;
                // actual Option check happens when lowering the attribute.
                let root = path.split('.').next().unwrap_or("");
                if next.vars.contains_key(root) || (root == "self" && next.current_self.is_some()) {
                    next.narrowed_some.insert(path.clone());
                }
            }
        }
        next
    }

    fn with_narrowed_variant(&self, path: String, narrowing: VariantNarrowing) -> Self {
        let mut next = self.clone();
        next.narrowed_variant.insert(path, narrowing);
        next
    }

    fn has_dafny_name(&self, name: &str) -> bool {
        self.vars.values().any(|(d, _)| d == name) || self.declared_in_method.contains(name)
    }
}

#[derive(Debug, Clone)]
pub struct LowerReport {
    pub ir: ModuleIr,
    pub has_verify_markers: bool,
    pub skipped_unmarked_callables: Vec<String>,
    pub skipped_class_methods: Vec<String>,
    pub auto_axioms: Vec<String>,
    pub verified_callables: Vec<String>,
    pub sidecar_path: Option<PathBuf>,
}

struct Lowerer {
    loader: ModuleLoader,
    target_module: String,
    enums: Vec<EnumDecl>,
    enum_indices: HashMap<String, usize>,
    enum_meta: HashMap<String, EnumMeta>,
    enum_method_registered: HashMap<(String, String), (String, Vec<FnParamMeta>, Type)>,
    enum_method_is_method: HashMap<(String, String), bool>,
    dataclasses: Vec<DataclassDecl>,
    dataclass_indices: HashMap<String, usize>,
    dataclass_meta: HashMap<String, DataclassMeta>,
    dataclass_method_registered: HashMap<(String, String), (String, Vec<FnParamMeta>, Type)>,
    dataclass_method_is_method: HashMap<(String, String), bool>,
    unions: Vec<UnionSpec>,
    union_indices: HashMap<String, usize>,
    union_by_members: HashMap<Vec<Type>, usize>,
    union_methods: HashMap<String, Vec<FunctionDecl>>,
    union_method_registered: HashMap<(String, String), (String, Type)>,
    constants: Vec<ConstDecl>,
    const_types: HashMap<String, Type>,
    const_registered: HashSet<(String, String)>,
    total_enum_maps: HashMap<String, (String, Type)>,
    fn_meta: HashMap<(String, String), FnMeta>,
    fn_is_method_cache: HashMap<(String, String), bool>,
    class_method_is_method_cache: HashMap<(String, usize, String), bool>,
    fn_order: Vec<(String, String)>,
    fn_enqueued: HashSet<(String, String)>,
    fn_worklist: VecDeque<(String, String)>,
    seeded_verify_fns: HashSet<(String, String)>,
    seeded_verify_methods: HashSet<(String, String)>,
    resolving_type_aliases: HashSet<(String, String)>,
    type_param_bounds: HashMap<String, Type>,
    current_class_name: Option<String>,
    error_types: HashSet<String>,
    helper_functions: Vec<FunctionDecl>,
    sum_field_helpers: HashMap<(Type, String), String>,
    max_by_helpers: HashMap<(Type, String, bool), String>,
    used_helper_names: HashSet<String>,
    current_fn_name: String,
    helper_counter: usize,
    functions: Vec<FunctionDecl>,
    auto_axioms: Vec<String>,
    prelude: PreludeNeeds,
}

impl Lowerer {
    fn new(loader: ModuleLoader, target_module: String) -> Self {
        Self {
            loader,
            target_module,
            enums: Vec::new(),
            enum_indices: HashMap::new(),
            enum_meta: HashMap::new(),
            enum_method_registered: HashMap::new(),
            enum_method_is_method: HashMap::new(),
            dataclasses: Vec::new(),
            dataclass_indices: HashMap::new(),
            dataclass_meta: HashMap::new(),
            dataclass_method_registered: HashMap::new(),
            dataclass_method_is_method: HashMap::new(),
            unions: Vec::new(),
            union_indices: HashMap::new(),
            union_by_members: HashMap::new(),
            union_methods: HashMap::new(),
            union_method_registered: HashMap::new(),
            constants: Vec::new(),
            const_types: HashMap::new(),
            const_registered: HashSet::new(),
            total_enum_maps: HashMap::new(),
            fn_meta: HashMap::new(),
            fn_is_method_cache: HashMap::new(),
            class_method_is_method_cache: HashMap::new(),
            fn_order: Vec::new(),
            fn_enqueued: HashSet::new(),
            fn_worklist: VecDeque::new(),
            seeded_verify_fns: HashSet::new(),
            seeded_verify_methods: HashSet::new(),
            resolving_type_aliases: HashSet::new(),
            type_param_bounds: HashMap::new(),
            current_class_name: None,
            error_types: HashSet::new(),
            helper_functions: Vec::new(),
            sum_field_helpers: HashMap::new(),
            max_by_helpers: HashMap::new(),
            used_helper_names: HashSet::new(),
            current_fn_name: String::new(),
            helper_counter: 0,
            functions: Vec::new(),
            auto_axioms: Vec::new(),
            prelude: PreludeNeeds::default(),
        }
    }

    fn loc_at(&self, module: &str, line: usize) -> SourceLoc {
        let path = self
            .loader
            .modules
            .get(module)
            .map(|pm| pm.display_path.clone())
            .unwrap_or_else(|| module.to_string());
        SourceLoc { path, line }
    }

    fn source_snippet(&self, module: &str, range: ruff_text_size::TextRange) -> Option<String> {
        let pm = self.loader.modules.get(module)?;
        let start = range.start().to_usize();
        let end = range.end().to_usize().min(pm.source.len());
        if start >= end || !pm.source.is_char_boundary(start) || !pm.source.is_char_boundary(end) {
            return None;
        }
        let raw = pm.source[start..end].trim();
        if raw.is_empty() {
            return None;
        }
        let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
        if collapsed.len() > 72 {
            let mut cut = 69;
            while cut > 0 && !collapsed.is_char_boundary(cut) {
                cut -= 1;
            }
            Some(format!("{}...", &collapsed[..cut]))
        } else {
            Some(collapsed)
        }
    }

    fn enclosing_context(&self) -> Option<String> {
        match (&self.current_class_name, self.current_fn_name.is_empty()) {
            (Some(cls), false) => {
                if self.current_fn_name.starts_with(&format!("{cls}_")) {
                    Some(format!("{cls}.{}", &self.current_fn_name[cls.len() + 1..]))
                } else {
                    Some(format!("{cls}.{}", self.current_fn_name))
                }
            }
            (Some(cls), true) => Some(cls.clone()),
            (None, false) => Some(self.current_fn_name.clone()),
            (None, true) => None,
        }
    }

    fn err_at(&self, module: &str, line: usize, msg: impl std::fmt::Display) -> VerifyError {
        let path = self
            .loader
            .modules
            .get(module)
            .map(|pm| pm.display_path.as_str())
            .unwrap_or(module);
        let text = msg.to_string();
        let ctx = self
            .enclosing_context()
            .filter(|c| !text.contains(c.as_str()))
            .map(|c| format!("(in `{c}`) "))
            .unwrap_or_default();
        if line > 0 {
            VerifyError::new(format!("{path}:{line}: {ctx}{text}"))
        } else {
            VerifyError::new(format!("{path}: {ctx}{text}"))
        }
    }

    fn err_node(
        &self,
        module: &str,
        range: ruff_text_size::TextRange,
        msg: impl std::fmt::Display,
    ) -> VerifyError {
        let line = self
            .loader
            .modules
            .get(module)
            .map(|pm| pm.line_index.line_of(range.start().to_usize()))
            .unwrap_or(0);
        let text = msg.to_string();
        if let Some(snippet) = self.source_snippet(module, range)
            && !text.contains(&snippet)
        {
            self.err_at(module, line, format!("{text}: `{snippet}`"))
        } else {
            self.err_at(module, line, text)
        }
    }

    /// Ensure an error raised while lowering `module` ALWAYS carries `<actual_file>:<line>`
    /// and enclosing function/class context rather than bare `line N:`.
    fn enrich_err(&self, module: &str, err: VerifyError) -> VerifyError {
        let msg = &err.message;
        if let Some(rest) = msg.strip_prefix("line ")
            && let Some((num_str, tail)) = rest.split_once(": ")
            && let Ok(line) = num_str.trim().parse::<usize>()
        {
            return self.err_at(module, line, tail);
        }
        // If already starts with `<path>:<line>:` (or `<path>:`), keep as-is.
        if msg.contains(".py:") {
            return err;
        }
        self.err_at(module, 0, msg)
    }

    fn record_auto_axiom(&mut self, name: String) {
        if !self.auto_axioms.contains(&name) {
            self.auto_axioms.push(name);
        }
    }
}

fn line_has_verify_marker(line: &str) -> bool {
    let trimmed = line.trim();
    let Some(after_at) = trimmed
        .strip_prefix("#@")
        .or_else(|| trimmed.strip_prefix("# @"))
    else {
        return false;
    };
    after_at.trim() == "verify"
}

/// Check whether a target Python file contains any `#@ verify` or `# @ verify` marker.
pub fn file_has_verify_markers(target_path: &Path) -> bool {
    let Ok(source) = std::fs::read_to_string(target_path) else {
        return false;
    };
    if !source.lines().any(line_has_verify_marker) {
        return false;
    }
    let Ok(parsed) = ruff_python_parser::parse_module(&source) else {
        return true;
    };
    let stmts: Vec<py::Stmt> = parsed.into_syntax().body.into_iter().collect();
    let line_index = LineIndex::new(&source);
    extract_file_specs(&source, &stmts, &line_index)
        .map(|s| s.has_any_verify_marker())
        .unwrap_or_else(|e| !e.contains("not attached to any `def`"))
}

fn is_top_level_dafny_decl_start(trimmed: &str) -> bool {
    const PREFIXES: &[&str] = &[
        "lemma ",
        "function ",
        "predicate ",
        "ghost ",
        "twostate ",
        "least ",
        "greatest ",
        "const ",
        "datatype ",
        "codatatype ",
        "type ",
        "newtype ",
        "method ",
        "opaque ",
    ];
    PREFIXES.iter().any(|p| trimmed.starts_with(p))
}

/// Split a sibling `<stem>.verify.dfy` file into top-level declaration chunks with exact
/// 1-based start line numbers so `normalize_spec_decl_ghost` runs on every predicate/function
/// and Dafny diagnostics map accurately back to `<sidecar>:<line>`.
fn split_sidecar_decls(source: &str) -> Vec<(usize, String)> {
    let mut chunks: Vec<(usize, String)> = Vec::new();
    let mut current_start: Option<usize> = None;
    let mut current_lines: Vec<&str> = Vec::new();
    let mut current_has_decl = false;
    let mut brace_depth = 0i32;

    let flush = |chunks: &mut Vec<(usize, String)>,
                 current_start: &mut Option<usize>,
                 current_lines: &mut Vec<&str>,
                 current_has_decl: &mut bool| {
        while current_lines.last().is_some_and(|l| l.trim().is_empty()) {
            current_lines.pop();
        }
        if let Some(start) = current_start.take()
            && !current_lines.is_empty()
        {
            chunks.push((start, current_lines.join("\n")));
        }
        current_lines.clear();
        *current_has_decl = false;
    };

    for (idx, line) in source.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = line.trim();

        if current_start.is_none() {
            if trimmed.is_empty() {
                continue;
            }
            current_start = Some(line_no);
            current_lines.push(line);
            if is_top_level_dafny_decl_start(trimmed) {
                current_has_decl = true;
            }
            brace_depth = (brace_depth + brace_delta(line)).max(0);
            continue;
        }

        if brace_depth == 0 && trimmed.is_empty() {
            flush(
                &mut chunks,
                &mut current_start,
                &mut current_lines,
                &mut current_has_decl,
            );
            continue;
        }

        if brace_depth == 0
            && current_has_decl
            && !line.starts_with(' ')
            && !line.starts_with('\t')
            && is_top_level_dafny_decl_start(trimmed)
        {
            flush(
                &mut chunks,
                &mut current_start,
                &mut current_lines,
                &mut current_has_decl,
            );
            current_start = Some(line_no);
            current_lines.push(line);
            current_has_decl = true;
            brace_depth = brace_delta(line).max(0);
            continue;
        }

        current_lines.push(line);
        if is_top_level_dafny_decl_start(trimmed) && brace_depth == 0 {
            current_has_decl = true;
        }
        brace_depth = (brace_depth + brace_delta(line)).max(0);
    }

    flush(
        &mut chunks,
        &mut current_start,
        &mut current_lines,
        &mut current_has_decl,
    );
    chunks
}

/// Lower a target Python file into a self-contained `ModuleIr`.
pub fn lower_file(
    target_path: &Path,
    rel_module_no_ext: &str,
    source_rel_path: &str,
    src_roots: Vec<PathBuf>,
) -> Result<ModuleIr, VerifyError> {
    lower_file_with_report(
        target_path,
        rel_module_no_ext,
        source_rel_path,
        src_roots,
        None,
    )
    .map(|r| r.ir)
}

/// Lower a target Python file into `ModuleIr` along with transparency metadata
/// (skipped callables, auto-generated `{:axiom}` stubs, selective mode flag).
pub fn lower_file_with_report(
    target_path: &Path,
    rel_module_no_ext: &str,
    source_rel_path: &str,
    src_roots: Vec<PathBuf>,
    workspace_root: Option<&Path>,
) -> Result<LowerReport, VerifyError> {
    let target_module = rel_module_no_ext.replace(['/', '\\'], ".");
    let mut loader = ModuleLoader::new(src_roots, workspace_root.map(Path::to_path_buf));
    loader.load_file(&target_module, target_path)?;
    let lowerer = Lowerer::new(loader, target_module);
    lowerer.run(rel_module_no_ext, source_rel_path)
}

impl Lowerer {
    fn run(
        mut self,
        rel_module_no_ext: &str,
        source_rel_path: &str,
    ) -> Result<LowerReport, VerifyError> {
        // 1. Seed target functions & class methods: if any `#@ verify` exists in the target file,
        //    verify those (plus their callees); otherwise verify all top-level functions in the file.
        let (
            has_verify,
            seed_fns,
            seed_methods,
            skipped_unmarked_callables,
            skipped_class_methods,
            mut spec_decls,
            mut spec_locs,
            all_inline_specs,
            target_file_path,
        ) = {
            let pm = self.loader.get(&self.target_module);
            let has_verify = pm.specs.has_any_verify_marker();
            let mut seeds = Vec::new();
            let mut method_seeds: Vec<(usize, String)> = Vec::new();
            let mut skipped_unmarked = Vec::new();
            let mut skipped_methods = Vec::new();
            for (idx, stmt) in pm.stmts.iter().enumerate() {
                match stmt {
                    py::Stmt::FunctionDef(f) => {
                        let def_line = pm.line_index.line_of(f.name.range().start().to_usize());
                        let marked = pm.specs.fn_specs.get(&def_line).is_some_and(|s| s.verify);
                        if !has_verify || marked {
                            seeds.push((f.name.as_str().to_string(), idx));
                        } else {
                            skipped_unmarked.push(f.name.as_str().to_string());
                        }
                    }
                    py::Stmt::ClassDef(c) => {
                        for member in &c.body {
                            if let py::Stmt::FunctionDef(m) = member {
                                let mname = m.name.as_str();
                                if mname.starts_with("__") {
                                    continue;
                                }
                                let def_line =
                                    pm.line_index.line_of(m.name.range().start().to_usize());
                                let marked =
                                    pm.specs.fn_specs.get(&def_line).is_some_and(|s| s.verify);
                                if has_verify && marked {
                                    method_seeds.push((idx, mname.to_string()));
                                } else if has_verify {
                                    skipped_unmarked.push(format!("{}.{mname}", c.name.as_str()));
                                } else {
                                    skipped_methods.push(format!("{}.{mname}", c.name.as_str()));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let inline_texts: Vec<String> = pm
                .specs
                .inline_specs
                .iter()
                .map(|s| s.text.clone())
                .collect();
            let spec_locs: Vec<Option<SourceLoc>> = pm
                .specs
                .module_spec_lines
                .iter()
                .map(|&line| {
                    Some(SourceLoc {
                        path: pm.display_path.clone(),
                        line,
                    })
                })
                .collect();
            (
                has_verify,
                seeds,
                method_seeds,
                skipped_unmarked,
                skipped_methods,
                pm.specs.module_specs.clone(),
                spec_locs,
                inline_texts,
                pm.path.clone(),
            )
        };

        // Auto-discover optional sibling `<stem>.verify.dfy` sidecar next to `<stem>.py`.
        let mut sidecar_path: Option<PathBuf> = None;
        if let Some(stem) = target_file_path.file_stem() {
            let candidate =
                target_file_path.with_file_name(format!("{}.verify.dfy", stem.to_string_lossy()));
            if candidate.is_file() {
                let sidecar_src = std::fs::read_to_string(&candidate).map_err(|e| {
                    VerifyError::new(format!(
                        "failed to read sidecar {}: {e}",
                        candidate.display()
                    ))
                })?;
                let sidecar_rel = source_rel_path
                    .strip_suffix(".py")
                    .map(|prefix| format!("{prefix}.verify.dfy"))
                    .unwrap_or_else(|| self.loader.compute_display_path(&candidate));
                for (start_line, chunk) in split_sidecar_decls(&sidecar_src) {
                    spec_decls.push(chunk);
                    spec_locs.push(Some(SourceLoc {
                        path: sidecar_rel.clone(),
                        line: start_line,
                    }));
                }
                let abs = candidate
                    .canonicalize()
                    .or_else(|_| std::path::absolute(&candidate))
                    .unwrap_or(candidate);
                sidecar_path = Some(abs);
            }
        }

        if seed_fns.is_empty() && seed_methods.is_empty() {
            return Err(VerifyError::new(format!(
                "no verifiable functions or methods found in `{source_rel_path}`"
            )));
        }

        // Register all seeded functions' signatures first so mutual / forward calls resolve.
        for (name, idx) in &seed_fns {
            let key = (self.target_module.clone(), name.clone());
            self.seeded_verify_fns.insert(key.clone());
            self.register_fn_sig(&self.target_module.clone(), name, *idx)?;
            self.enqueue_fn(key);
        }

        // Lower seeded class methods (dataclasses and StrEnums).
        for (class_idx, method_name) in &seed_methods {
            let target_mod = self.target_module.clone();
            let ty = self.register_class_type(&target_mod, *class_idx)?;
            match ty {
                Type::Dataclass(dc_name) => {
                    self.seeded_verify_methods
                        .insert((dc_name.clone(), method_name.clone()));
                    let _ = self.ensure_dataclass_method(&dc_name, method_name)?;
                }
                Type::Enum(enum_name) => {
                    self.seeded_verify_methods
                        .insert((enum_name.clone(), method_name.clone()));
                    let _ = self.ensure_enum_method(&enum_name, method_name)?;
                }
                _ => {}
            }
        }

        // Process worklist (lowering bodies, which may discover callees & constants & types).
        self.drain_fn_worklist()?;

        // Soundness pass: scan all `#@` spec texts (requires/ensures/decreases/spec/invariant/assert)
        // for identifiers matching local or imported workspace constants, enums, dataclasses, properties,
        // or functions so that a mutation removing a body reference never causes an unresolved spec symbol.
        self.register_spec_referenced_symbols(&spec_decls, &all_inline_specs)?;
        self.drain_fn_worklist()?;

        // Collect all lowered non-axiom functions and dataclass/enum methods in this unit.
        let mut verified_callables: Vec<String> = Vec::new();
        for f in &self.functions {
            if !f.assume_pure {
                verified_callables.push(f.name.clone());
            }
        }
        for dc in &self.dataclasses {
            for m in &dc.methods {
                if !m.assume_pure {
                    verified_callables.push(format!("{}.{}", dc.name, m.name));
                }
            }
        }
        for e in &self.enums {
            for m in &e.methods {
                if !m.assume_pure {
                    verified_callables.push(format!("{}.{}", e.name, m.name));
                }
            }
        }

        // Prepend generated helper functions (sum/filter/find_first/max_by/sort/nested) before user functions.
        let mut all_functions = std::mem::take(&mut self.helper_functions);
        all_functions.extend(self.functions);
        self.functions = all_functions;

        let _ = &self.fn_order;

        // 2. Finalize unions (merge pure all-dataclass unions; wrap mixed unions; resolve ctor ambiguity).
        let unions = self.finalize_unions();

        // 3. Recompute exact prelude needs across finalized IR.
        self.recompute_prelude(&unions, &spec_decls);

        let auto_axioms = self.auto_axioms;
        Ok(LowerReport {
            ir: ModuleIr {
                module_name: dafny_module_name(rel_module_no_ext),
                source_rel_path: source_rel_path.to_string(),
                prelude: self.prelude,
                enums: self.enums,
                dataclasses: self.dataclasses,
                unions,
                constants: self.constants,
                functions: self.functions,
                spec_decls,
                spec_locs,
            },
            has_verify_markers: has_verify,
            skipped_unmarked_callables,
            skipped_class_methods,
            auto_axioms,
            verified_callables,
            sidecar_path,
        })
    }

    fn drain_fn_worklist(&mut self) -> Result<(), VerifyError> {
        while let Some((mod_name, fn_name)) = self.fn_worklist.pop_front() {
            let meta = self.fn_meta[&(mod_name.clone(), fn_name.clone())].clone();
            let decl = self.lower_fn_body(&meta)?;
            self.functions.push(decl);
        }
        Ok(())
    }

    fn register_spec_referenced_symbols(
        &mut self,
        spec_decls: &[String],
        inline_specs: &[String],
    ) -> Result<(), VerifyError> {
        // Collect identifiers declared by `#@ spec` themselves so we don't confuse them with Python defs.
        let mut spec_defined: HashSet<String> = HashSet::new();
        for sd in spec_decls {
            for line in sd.lines() {
                let trimmed = line.trim();
                for kw in [
                    "function ",
                    "predicate ",
                    "lemma ",
                    "method ",
                    "ghost function ",
                    "ghost predicate ",
                    "const ",
                    "datatype ",
                    "type ",
                ] {
                    if let Some(rest) = trimmed.strip_prefix(kw) {
                        let ident: String = rest
                            .trim_start()
                            .chars()
                            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                            .collect();
                        if !ident.is_empty() {
                            spec_defined.insert(ident);
                        }
                    }
                }
            }
        }

        let mut all_texts: Vec<String> = Vec::new();
        all_texts.extend(spec_decls.iter().cloned());
        all_texts.extend(inline_specs.iter().cloned());
        for f in &self.functions {
            all_texts.extend(f.requires.iter().cloned());
            all_texts.extend(f.ensures.iter().cloned());
            all_texts.extend(f.decreases.iter().cloned());
        }
        for dc in &self.dataclasses {
            for m in &dc.methods {
                all_texts.extend(m.requires.iter().cloned());
                all_texts.extend(m.ensures.iter().cloned());
                all_texts.extend(m.decreases.iter().cloned());
            }
        }
        for e in &self.enums {
            for m in &e.methods {
                all_texts.extend(m.requires.iter().cloned());
                all_texts.extend(m.ensures.iter().cloned());
                all_texts.extend(m.decreases.iter().cloned());
            }
        }

        let mut tokens: Vec<String> = Vec::new();
        let mut seen_toks: HashSet<String> = HashSet::new();
        let mut dot_methods: HashSet<String> = HashSet::new();
        for text in &all_texts {
            for tok in extract_spec_identifiers(text) {
                if seen_toks.insert(tok.clone()) {
                    tokens.push(tok);
                }
            }
            for m in extract_spec_dot_calls(text) {
                dot_methods.insert(m);
            }
        }

        let target_mod = self.target_module.clone();
        for tok in tokens {
            if spec_defined.contains(&tok) {
                continue;
            }
            // Try exact token, then unsanitized leading-underscore (`py_FOO` -> `_FOO`),
            // then trailing-underscore reserved escape (`match_` -> `match`).
            let mut candidates = vec![tok.clone()];
            if let Some(rest) = tok.strip_prefix("py_") {
                candidates.push(format!("_{rest}"));
            }
            if let Some(stripped) = tok.strip_suffix('_') {
                candidates.push(stripped.to_string());
            }
            for cand in candidates {
                if let Ok(Some(sym)) = self.loader.resolve_symbol(&target_mod, &cand) {
                    match sym {
                        ResolvedSymbol::Constant {
                            module: def_mod,
                            stmt_idx,
                        } => {
                            let _ = self.register_constant(&def_mod, &cand, stmt_idx);
                        }
                        ResolvedSymbol::Class {
                            module: def_mod,
                            stmt_idx,
                        } => {
                            let _ = self.register_class_type(&def_mod, stmt_idx);
                        }
                        ResolvedSymbol::Function {
                            module: def_mod,
                            stmt_idx,
                        } => {
                            let key = (def_mod.clone(), cand.clone());
                            if !self.fn_meta.contains_key(&key)
                                && self.register_fn_sig(&def_mod, &cand, stmt_idx).is_ok()
                            {
                                self.enqueue_fn(key);
                            }
                        }
                        _ => {}
                    }
                    break;
                }
            }
        }

        // Also ensure any `@property` or method referenced as `.name()` in `#@` specs
        // stays present on its registered dataclass/enum/union even if deleted from Python bodies.
        if !dot_methods.is_empty() {
            let dc_names: Vec<String> = self.dataclass_meta.keys().cloned().collect();
            for dc_name in dc_names {
                let methods_to_ensure: Vec<String> = self.dataclass_meta[&dc_name]
                    .methods
                    .keys()
                    .filter(|m_py| {
                        let dafny_m = sanitize_ident(m_py);
                        dot_methods.contains(&dafny_m) || dot_methods.contains(m_py.as_str())
                    })
                    .cloned()
                    .collect();
                for m_py in methods_to_ensure {
                    let _ = self.ensure_dataclass_method(&dc_name, &m_py);
                }
            }
            let enum_names: Vec<String> = self.enum_meta.keys().cloned().collect();
            for enum_name in enum_names {
                let methods_to_ensure: Vec<String> = self.enum_meta[&enum_name]
                    .methods
                    .keys()
                    .filter(|m_py| {
                        let dafny_m = sanitize_ident(m_py);
                        dot_methods.contains(&dafny_m) || dot_methods.contains(m_py.as_str())
                    })
                    .cloned()
                    .collect();
                for m_py in methods_to_ensure {
                    let _ = self.ensure_enum_method(&enum_name, &m_py);
                }
            }
            let union_names: Vec<String> = self.unions.iter().map(|u| u.name.clone()).collect();
            for u_name in union_names {
                let cands: Vec<String> = dot_methods.iter().cloned().collect();
                for m_tok in cands {
                    let _ = self.try_ensure_union_property(&u_name, &m_tok);
                }
            }
        }
        Ok(())
    }

    fn enqueue_fn(&mut self, key: (String, String)) {
        if self.fn_enqueued.insert(key.clone()) {
            self.fn_order.push(key.clone());
            self.fn_worklist.push_back(key);
        }
    }

    fn push_type_params(
        &mut self,
        module: &str,
        type_params: Option<&py::TypeParams>,
    ) -> Result<HashMap<String, Type>, VerifyError> {
        let saved = self.type_param_bounds.clone();
        if let Some(tps) = type_params {
            for tp in &tps.type_params {
                if let py::TypeParam::TypeVar(tv) = tp {
                    let tp_name = tv.name.as_str().to_string();
                    let bound_ty = if let Some(bound) = tv.bound.as_deref() {
                        self.lower_type(module, bound)?
                    } else {
                        Type::Opaque(sanitize_ident(&tp_name))
                    };
                    self.type_param_bounds.insert(tp_name, bound_ty);
                }
            }
        }
        Ok(saved)
    }

    fn fn_is_uninterpreted_leaf(
        &mut self,
        module: &str,
        py_name: &str,
        func: &py::StmtFunctionDef,
        fn_spec: &FnSpec,
    ) -> Result<bool, VerifyError> {
        if fn_spec.assume_pure {
            return Ok(true);
        }
        let key = (module.to_string(), py_name.to_string());
        if self.seeded_verify_fns.contains(&key)
            || fn_spec.verify
            || !fn_spec.ensures.is_empty()
            || !fn_spec.requires.is_empty()
        {
            return Ok(false);
        }
        let (mod_imports, from_imports) = {
            let pm = self.loader.get(module);
            (pm.module_imports.clone(), pm.imports.clone())
        };
        Ok(stmts_use_unsupported_stdlib(
            &func.body,
            &mod_imports,
            &from_imports,
        ))
    }

    fn register_error_type(&mut self, name: &str) -> Type {
        let dafny_name = sanitize_ident(name);
        if self.error_types.insert(dafny_name.clone())
            && !self.dataclass_indices.contains_key(&dafny_name)
        {
            let idx = self.dataclasses.len();
            self.dataclasses.push(DataclassDecl {
                name: dafny_name.clone(),
                fields: vec![DataclassField {
                    name: "message".into(),
                    py_name: "message".into(),
                    ty: Type::Str,
                    default: None,
                }],
                methods: Vec::new(),
                loc: None,
            });
            self.dataclass_indices.insert(dafny_name.clone(), idx);
        }
        Type::Dataclass(dafny_name)
    }

    fn detect_fn_error_type(
        &mut self,
        module: &str,
        stmts: &[py::Stmt],
        param_types: &HashMap<String, Type>,
    ) -> Result<Option<Type>, VerifyError> {
        let mut raised_names: Vec<String> = Vec::new();
        let mut visited_fns: HashSet<(String, String)> = HashSet::new();
        self.collect_uncaught_errors_in_stmts(
            module,
            stmts,
            param_types,
            &mut raised_names,
            &mut visited_fns,
        )?;
        if let Some(first) = raised_names.into_iter().next() {
            Ok(Some(self.register_error_type(&first)))
        } else {
            Ok(None)
        }
    }

    fn resolve_simple_expr_type(
        &self,
        expr: &py::Expr,
        local_types: &HashMap<String, Type>,
    ) -> Option<Type> {
        match expr {
            py::Expr::Name(n) => local_types.get(n.id.as_str()).cloned(),
            py::Expr::Attribute(a) => {
                let base_ty = self.resolve_simple_expr_type(&a.value, local_types)?;
                match base_ty {
                    Type::Dataclass(dc_name) => {
                        let meta = self.dataclass_meta.get(&dc_name)?;
                        if let Some(f) = meta.fields.iter().find(|f| f.py_name == a.attr.as_str()) {
                            return Some(f.ty.clone());
                        }
                        if let Some((_, cv_ty)) = meta.class_vars.get(a.attr.as_str()) {
                            return Some(cv_ty.clone());
                        }
                        None
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn collect_uncaught_errors_in_stmts(
        &mut self,
        module: &str,
        stmts: &[py::Stmt],
        param_types: &HashMap<String, Type>,
        out: &mut Vec<String>,
        visited_fns: &mut HashSet<(String, String)>,
    ) -> Result<(), VerifyError> {
        let mut local_types = param_types.clone();
        for stmt in stmts {
            match stmt {
                py::Stmt::Raise(r) => {
                    if let Some(exc) = r.exc.as_deref() {
                        let name = match exc {
                            py::Expr::Call(c) => match c.func.as_ref() {
                                py::Expr::Name(n) => n.id.as_str().to_string(),
                                py::Expr::Attribute(a) => a.attr.as_str().to_string(),
                                _ => "Exception".to_string(),
                            },
                            py::Expr::Name(n) => n.id.as_str().to_string(),
                            _ => "Exception".to_string(),
                        };
                        if !out.contains(&name) {
                            out.push(name);
                        }
                    }
                }
                py::Stmt::Expr(e) => {
                    // Propagate uncaught exceptions from bare validator/guard calls `foo(...)`.
                    if let py::Expr::Call(c) = e.value.as_ref()
                        && let py::Expr::Name(n) = c.func.as_ref()
                        && let Some(ResolvedSymbol::Function {
                            module: def_mod,
                            stmt_idx,
                        }) = self.loader.resolve_symbol(module, n.id.as_str())?
                    {
                        let key = (def_mod.clone(), n.id.as_str().to_string());
                        if visited_fns.insert(key) {
                            let (callee_body, assume_pure) = {
                                let pm = self.loader.get(&def_mod);
                                if let py::Stmt::FunctionDef(f) = &pm.stmts[stmt_idx] {
                                    let def_line =
                                        pm.line_index.line_of(f.name.range().start().to_usize());
                                    let ap = pm
                                        .specs
                                        .fn_specs
                                        .get(&def_line)
                                        .is_some_and(|s| s.assume_pure);
                                    (f.body.to_vec(), ap)
                                } else {
                                    (Vec::new(), true)
                                }
                            };
                            if !assume_pure {
                                let empty_params = HashMap::new();
                                self.collect_uncaught_errors_in_stmts(
                                    &def_mod,
                                    &callee_body,
                                    &empty_params,
                                    out,
                                    visited_fns,
                                )?;
                            }
                        }
                    }
                    self.collect_uncaught_errors_in_expr(module, &e.value, &local_types, out)?;
                }
                py::Stmt::Return(r) => {
                    if let Some(v) = r.value.as_deref() {
                        self.collect_uncaught_errors_in_expr(module, v, &local_types, out)?;
                    }
                }
                py::Stmt::Assign(a) => {
                    self.collect_uncaught_errors_in_expr(module, &a.value, &local_types, out)?;
                    if a.targets.len() == 1
                        && let py::Expr::Name(tn) = &a.targets[0]
                        && let Some(ty) = self.resolve_simple_expr_type(&a.value, &local_types)
                    {
                        local_types.insert(tn.id.as_str().to_string(), ty);
                    }
                }
                py::Stmt::AnnAssign(a) => {
                    if let Some(v) = a.value.as_deref() {
                        self.collect_uncaught_errors_in_expr(module, v, &local_types, out)?;
                    }
                    if let py::Expr::Name(tn) = a.target.as_ref()
                        && let Ok(ty) = self.lower_type(module, &a.annotation)
                    {
                        local_types.insert(tn.id.as_str().to_string(), ty);
                    }
                }
                py::Stmt::If(i) => {
                    self.collect_uncaught_errors_in_expr(module, &i.test, &local_types, out)?;
                    self.collect_uncaught_errors_in_stmts(
                        module,
                        &i.body,
                        &local_types,
                        out,
                        visited_fns,
                    )?;
                    for c in &i.elif_else_clauses {
                        if let Some(t) = c.test.as_ref() {
                            self.collect_uncaught_errors_in_expr(module, t, &local_types, out)?;
                        }
                        self.collect_uncaught_errors_in_stmts(
                            module,
                            &c.body,
                            &local_types,
                            out,
                            visited_fns,
                        )?;
                    }
                }
                py::Stmt::Match(m) => {
                    self.collect_uncaught_errors_in_expr(module, &m.subject, &local_types, out)?;
                    for c in &m.cases {
                        self.collect_uncaught_errors_in_stmts(
                            module,
                            &c.body,
                            &local_types,
                            out,
                            visited_fns,
                        )?;
                    }
                }
                py::Stmt::For(f) => {
                    self.collect_uncaught_errors_in_stmts(
                        module,
                        &f.body,
                        &local_types,
                        out,
                        visited_fns,
                    )?;
                }
                py::Stmt::While(w) => {
                    self.collect_uncaught_errors_in_stmts(
                        module,
                        &w.body,
                        &local_types,
                        out,
                        visited_fns,
                    )?;
                }
                // `try ... except ValueError:` catches ValueError, so do not mark its body as uncaught.
                py::Stmt::Try(t) => {
                    for h in &t.handlers {
                        let py::ExceptHandler::ExceptHandler(eh) = h;
                        self.collect_uncaught_errors_in_stmts(
                            module,
                            &eh.body,
                            &local_types,
                            out,
                            visited_fns,
                        )?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn collect_uncaught_errors_in_expr(
        &mut self,
        module: &str,
        expr: &py::Expr,
        param_types: &HashMap<String, Type>,
        out: &mut Vec<String>,
    ) -> Result<(), VerifyError> {
        match expr {
            py::Expr::Call(c) => {
                if let py::Expr::Name(n) = c.func.as_ref()
                    && c.arguments.args.len() == 1
                    && c.arguments.keywords.is_empty()
                    && let Some(ResolvedSymbol::Class {
                        module: def_mod,
                        stmt_idx,
                    }) = self.loader.resolve_symbol(module, n.id.as_str())?
                {
                    let enum_name_opt = match &self.loader.get(&def_mod).stmts[stmt_idx] {
                        py::Stmt::ClassDef(cd) if is_enum_class(cd) => {
                            Some(sanitize_ident(cd.name.as_str()))
                        }
                        _ => None,
                    };
                    if let Some(enum_name) = enum_name_opt {
                        // Idempotent cast `Enum(enum_val)` where `enum_val` already has type `Enum`
                        // (including dataclass fields like `carrier_request.status`) never raises `ValueError`.
                        let is_idempotent = self
                            .resolve_simple_expr_type(&c.arguments.args[0], param_types)
                            == Some(Type::Enum(enum_name.clone()))
                            || matches!(
                                &c.arguments.args[0],
                                py::Expr::Attribute(a)
                                    if matches!(a.value.as_ref(), py::Expr::Name(en) if sanitize_ident(en.id.as_str()) == enum_name)
                            );
                        if !is_idempotent && !out.contains(&"ValueError".to_string()) {
                            out.push("ValueError".to_string());
                        }
                    }
                }
                for a in &c.arguments.args {
                    self.collect_uncaught_errors_in_expr(module, a, param_types, out)?;
                }
                for kw in &c.arguments.keywords {
                    self.collect_uncaught_errors_in_expr(module, &kw.value, param_types, out)?;
                }
            }
            py::Expr::If(i) => {
                self.collect_uncaught_errors_in_expr(module, &i.test, param_types, out)?;
                self.collect_uncaught_errors_in_expr(module, &i.body, param_types, out)?;
                self.collect_uncaught_errors_in_expr(module, &i.orelse, param_types, out)?;
            }
            py::Expr::BoolOp(b) => {
                for v in &b.values {
                    self.collect_uncaught_errors_in_expr(module, v, param_types, out)?;
                }
            }
            py::Expr::BinOp(b) => {
                self.collect_uncaught_errors_in_expr(module, &b.left, param_types, out)?;
                self.collect_uncaught_errors_in_expr(module, &b.right, param_types, out)?;
            }
            py::Expr::Compare(c) => {
                for op in &c.operands {
                    self.collect_uncaught_errors_in_expr(module, op, param_types, out)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn resolve_ann_to_class(
        &mut self,
        module: &str,
        ann: &py::Expr,
        self_class: Option<(&str, usize)>,
    ) -> Result<Option<(String, usize)>, VerifyError> {
        match ann {
            py::Expr::Name(n) => {
                let s = n.id.as_str();
                if s == "Self" {
                    return Ok(self_class.map(|(m, i)| (m.to_string(), i)));
                }
                if let Some(ResolvedSymbol::Class {
                    module: m,
                    stmt_idx,
                }) = self.loader.resolve_symbol(module, s)?
                {
                    return Ok(Some((m, stmt_idx)));
                }
                Ok(None)
            }
            py::Expr::BinOp(b) if b.op == py::Operator::BitOr => {
                if matches!(b.right.as_ref(), py::Expr::NoneLiteral(_)) {
                    return self.resolve_ann_to_class(module, &b.left, self_class);
                }
                if matches!(b.left.as_ref(), py::Expr::NoneLiteral(_)) {
                    return self.resolve_ann_to_class(module, &b.right, self_class);
                }
                Ok(None)
            }
            py::Expr::Subscript(s) => {
                if let py::Expr::Name(base) = s.value.as_ref()
                    && base.id.as_str() == "Optional"
                {
                    return self.resolve_ann_to_class(module, &s.slice, self_class);
                }
                Ok(None)
            }
            py::Expr::StringLiteral(sl) => {
                let inner = sl.value.to_str().trim();
                if let Ok(parsed) = ruff_python_parser::parse_expression(inner) {
                    return self.resolve_ann_to_class(module, parsed.expr(), self_class);
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn compute_class_method_is_method(
        &mut self,
        class_mod: &str,
        class_stmt_idx: usize,
        method_py: &str,
        visiting: &mut HashSet<(String, String)>,
    ) -> Result<bool, VerifyError> {
        let cache_key = (class_mod.to_string(), class_stmt_idx, method_py.to_string());
        if let Some(&cached) = self.class_method_is_method_cache.get(&cache_key) {
            return Ok(cached);
        }
        let visit_key = (
            class_mod.to_string(),
            format!("{class_stmt_idx}::{method_py}"),
        );
        if !visiting.insert(visit_key) {
            return Ok(false);
        }

        let found = {
            let pm = self.loader.get(class_mod);
            if let py::Stmt::ClassDef(cd) = &pm.stmts[class_stmt_idx] {
                cd.body.iter().find_map(|member| {
                    if let py::Stmt::FunctionDef(f) = member
                        && f.name.as_str() == method_py
                    {
                        let def_line = pm.line_index.line_of(f.name.range().start().to_usize());
                        let fn_spec = pm
                            .specs
                            .fn_specs
                            .get(&def_line)
                            .cloned()
                            .unwrap_or_default();
                        Some((f.clone(), fn_spec))
                    } else {
                        None
                    }
                })
            } else {
                None
            }
        };

        let Some((mfunc, fn_spec)) = found else {
            self.class_method_is_method_cache.insert(cache_key, false);
            return Ok(false);
        };
        if fn_spec.assume_pure {
            self.class_method_is_method_cache.insert(cache_key, false);
            return Ok(false);
        }

        let mut is_method = stmts_have_imperative_construct(&mfunc.body);
        if !is_method {
            is_method = self.compute_body_calls_method(
                class_mod,
                &mfunc,
                Some((class_mod, class_stmt_idx)),
                visiting,
            )?;
        }

        self.class_method_is_method_cache
            .insert(cache_key, is_method);
        Ok(is_method)
    }

    fn compute_body_calls_method(
        &mut self,
        module: &str,
        func: &py::StmtFunctionDef,
        self_class: Option<(&str, usize)>,
        visiting: &mut HashSet<(String, String)>,
    ) -> Result<bool, VerifyError> {
        let mut callees = Vec::new();
        collect_direct_callees_in_stmts(&func.body, &mut callees);
        for callee in callees {
            if let Some(ResolvedSymbol::Function {
                module: def_mod,
                stmt_idx: def_idx,
            }) = self.loader.resolve_symbol(module, &callee)?
                && self.compute_is_method(&def_mod, &callee, def_idx, visiting)?
            {
                return Ok(true);
            }
        }

        // Propagate `is_method` transitively through dataclass/enum instance methods and classmethods.
        let mut var_class: HashMap<String, (String, usize)> = HashMap::new();
        if let Some((cm, ci)) = self_class {
            var_class.insert("self".into(), (cm.to_string(), ci));
            var_class.insert("cls".into(), (cm.to_string(), ci));
        }
        let all_params = func
            .parameters
            .posonlyargs
            .iter()
            .chain(func.parameters.args.iter())
            .chain(func.parameters.kwonlyargs.iter());
        for p in all_params {
            if let Some(ann) = p.parameter.annotation.as_deref()
                && let Some(cls_loc) = self.resolve_ann_to_class(module, ann, self_class)?
            {
                var_class.insert(p.parameter.name.as_str().to_string(), cls_loc);
            }
        }
        // Lightweight pass over local bindings (`x: Cls = ...`, `x = Cls(...)`, `x = Cls.parse(...)`, `x = fn(...)`).
        for stmt in &func.body {
            match stmt {
                py::Stmt::AnnAssign(a) => {
                    if let py::Expr::Name(tn) = a.target.as_ref()
                        && let Some(cls_loc) =
                            self.resolve_ann_to_class(module, &a.annotation, self_class)?
                    {
                        var_class.insert(tn.id.as_str().to_string(), cls_loc);
                    }
                }
                py::Stmt::Assign(a) if a.targets.len() == 1 => {
                    if let py::Expr::Name(tn) = &a.targets[0]
                        && let py::Expr::Call(c) = a.value.as_ref()
                    {
                        match c.func.as_ref() {
                            py::Expr::Name(cn) => {
                                if cn.id.as_str() == "cls" {
                                    if let Some((cm, ci)) = self_class {
                                        var_class.insert(
                                            tn.id.as_str().to_string(),
                                            (cm.to_string(), ci),
                                        );
                                    }
                                } else if let Some(ResolvedSymbol::Class {
                                    module: m,
                                    stmt_idx,
                                }) = self.loader.resolve_symbol(module, cn.id.as_str())?
                                {
                                    var_class.insert(tn.id.as_str().to_string(), (m, stmt_idx));
                                } else if let Some(ResolvedSymbol::Function {
                                    module: m,
                                    stmt_idx,
                                }) = self.loader.resolve_symbol(module, cn.id.as_str())?
                                {
                                    let ret_ann = match &self.loader.get(&m).stmts[stmt_idx] {
                                        py::Stmt::FunctionDef(cf) => cf.returns.clone(),
                                        _ => None,
                                    };
                                    if let Some(ra) = ret_ann.as_deref()
                                        && let Some(cls_loc) =
                                            self.resolve_ann_to_class(&m, ra, None)?
                                    {
                                        var_class.insert(tn.id.as_str().to_string(), cls_loc);
                                    }
                                }
                            }
                            py::Expr::Attribute(attr) => {
                                if let py::Expr::Name(cn) = attr.value.as_ref()
                                    && let Some(ResolvedSymbol::Class {
                                        module: m,
                                        stmt_idx,
                                    }) = self.loader.resolve_symbol(module, cn.id.as_str())?
                                {
                                    // e.g. `inv = PoolFacilityInventory.parse(x)`
                                    let ret_ann = {
                                        let pm = self.loader.get(&m);
                                        if let py::Stmt::ClassDef(cd) = &pm.stmts[stmt_idx] {
                                            cd.body.iter().find_map(|mem| {
                                                if let py::Stmt::FunctionDef(mf) = mem
                                                    && mf.name.as_str() == attr.attr.as_str()
                                                {
                                                    mf.returns.clone()
                                                } else {
                                                    None
                                                }
                                            })
                                        } else {
                                            None
                                        }
                                    };
                                    if let Some(ra) = ret_ann.as_deref()
                                        && let Some(cls_loc) =
                                            self.resolve_ann_to_class(&m, ra, Some((&m, stmt_idx)))?
                                    {
                                        var_class.insert(tn.id.as_str().to_string(), cls_loc);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }

        let mut attr_calls: Vec<(Vec<String>, String)> = Vec::new();
        collect_attr_calls_in_stmts(&func.body, &mut attr_calls);
        for (recv_path, method_name) in attr_calls {
            if matches!(
                method_name.as_str(),
                "strip"
                    | "rstrip"
                    | "lstrip"
                    | "lower"
                    | "upper"
                    | "casefold"
                    | "split"
                    | "join"
                    | "startswith"
                    | "endswith"
                    | "replace"
                    | "get"
                    | "items"
                    | "keys"
                    | "values"
                    | "setdefault"
                    | "fromkeys"
                    | "append"
                    | "add"
                    | "issubset"
                    | "issuperset"
                    | "isdisjoint"
                    | "astimezone"
                    | "date"
                    | "weekday"
                    | "isoformat"
                    | "total_seconds"
                    | "timestamp"
                    | "combine"
                    | "copy"
            ) {
                continue;
            }
            let Some(root) = recv_path.first() else {
                continue;
            };
            let mut cur_class = if let Some(cls_loc) = var_class.get(root) {
                Some(cls_loc.clone())
            } else if let Some(ResolvedSymbol::Class {
                module: m,
                stmt_idx,
            }) = self.loader.resolve_symbol(module, root)?
            {
                Some((m, stmt_idx))
            } else {
                None
            };
            for field_name in recv_path.iter().skip(1) {
                let Some((c_mod, c_idx)) = cur_class else {
                    break;
                };
                let field_ann = {
                    let pm = self.loader.get(&c_mod);
                    if let py::Stmt::ClassDef(cd) = &pm.stmts[c_idx] {
                        cd.body.iter().find_map(|mem| {
                            if let py::Stmt::AnnAssign(aa) = mem
                                && let py::Expr::Name(fn_id) = aa.target.as_ref()
                                && fn_id.id.as_str() == field_name.as_str()
                            {
                                Some(aa.annotation.clone())
                            } else {
                                None
                            }
                        })
                    } else {
                        None
                    }
                };
                cur_class = if let Some(fa) = field_ann.as_deref() {
                    self.resolve_ann_to_class(&c_mod, fa, Some((&c_mod, c_idx)))?
                } else {
                    None
                };
            }
            if let Some((c_mod, c_idx)) = cur_class
                && self.compute_class_method_is_method(&c_mod, c_idx, &method_name, visiting)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn compute_is_method(
        &mut self,
        module: &str,
        py_name: &str,
        stmt_idx: usize,
        visiting: &mut HashSet<(String, String)>,
    ) -> Result<bool, VerifyError> {
        let key = (module.to_string(), py_name.to_string());
        if let Some(&cached) = self.fn_is_method_cache.get(&key) {
            return Ok(cached);
        }
        if !visiting.insert(key.clone()) {
            return Ok(false);
        }

        let (func, fn_spec) = {
            let pm = self.loader.get(module);
            let func = match &pm.stmts[stmt_idx] {
                py::Stmt::FunctionDef(f) => f.clone(),
                _ => unreachable!(),
            };
            let def_line = pm.line_index.line_of(func.name.range().start().to_usize());
            let fn_spec = pm
                .specs
                .fn_specs
                .get(&def_line)
                .cloned()
                .unwrap_or_default();
            (func, fn_spec)
        };

        if self.fn_is_uninterpreted_leaf(module, py_name, &func, &fn_spec)? {
            self.fn_is_method_cache.insert(key, false);
            return Ok(false);
        }

        let exec_stmts: Vec<&py::Stmt> = func
            .body
            .iter()
            .enumerate()
            .filter(|(i, s)| !(*i == 0 && is_docstring_stmt(s)))
            .map(|(_, s)| s)
            .collect();
        if is_pure_map_diff_body(&exec_stmts) {
            self.fn_is_method_cache.insert(key, false);
            return Ok(false);
        }

        let mut is_method = stmts_have_imperative_construct(&func.body);
        if !is_method {
            is_method = self.compute_body_calls_method(module, &func, None, visiting)?;
        }

        self.fn_is_method_cache.insert(key, is_method);
        Ok(is_method)
    }

    fn register_fn_sig(
        &mut self,
        module: &str,
        py_name: &str,
        stmt_idx: usize,
    ) -> Result<FnMeta, VerifyError> {
        let key = (module.to_string(), py_name.to_string());
        if let Some(existing) = self.fn_meta.get(&key) {
            return Ok(existing.clone());
        }

        let (func, def_line, fn_spec) = {
            let pm = self.loader.get(module);
            let func = match &pm.stmts[stmt_idx] {
                py::Stmt::FunctionDef(f) => f.clone(),
                _ => unreachable!(),
            };
            let def_line = pm.line_index.line_of(func.name.range().start().to_usize());
            let fn_spec = pm
                .specs
                .fn_specs
                .get(&def_line)
                .cloned()
                .unwrap_or_default();
            (func, def_line, fn_spec)
        };

        if func.is_async {
            return Err(self.err_at(
                module,
                def_line,
                format!("async function `{py_name}` is not supported in pure verification subset"),
            ));
        }
        if func.parameters.vararg.is_some() || func.parameters.kwarg.is_some() {
            return Err(self.err_at(
                module,
                def_line,
                format!("variadic parameters (*args/**kwargs) on `{py_name}` are not supported"),
            ));
        }

        let saved_tps = self.push_type_params(module, func.type_params.as_deref())?;

        let mut params = Vec::new();
        let all_params = func
            .parameters
            .posonlyargs
            .iter()
            .chain(func.parameters.args.iter())
            .chain(func.parameters.kwonlyargs.iter());
        for p in all_params {
            let p_py_name = p.parameter.name.as_str().to_string();
            let ann = p.parameter.annotation.as_deref().ok_or_else(|| {
                self.err_at(
                    module,
                    def_line,
                    format!("parameter `{p_py_name}` of `{py_name}` is missing a type annotation"),
                )
            })?;
            let ty = self.lower_type(module, ann)?;
            params.push(FnParamMeta {
                name: sanitize_ident(&p_py_name),
                py_name: p_py_name,
                ty,
                default_expr: p.default.as_deref().cloned(),
            });
        }

        let ret_ann = func.returns.as_deref().ok_or_else(|| {
            self.err_at(
                module,
                def_line,
                format!("function `{py_name}` is missing a return type annotation"),
            )
        })?;
        let raw_ret_ty = self.lower_type(module, ret_ann)?;
        self.type_param_bounds = saved_tps;

        let is_leaf = self.fn_is_uninterpreted_leaf(module, py_name, &func, &fn_spec)?;
        let param_types: HashMap<String, Type> = params
            .iter()
            .map(|p| (p.py_name.clone(), p.ty.clone()))
            .collect();
        let raises_err = if is_leaf {
            None
        } else {
            self.detect_fn_error_type(module, &func.body, &param_types)?
        };
        let ret_ty = if let Some(ref err_ty) = raises_err {
            let ok_ty = if raw_ret_ty == Type::NoneOnly {
                Type::Unit
            } else {
                raw_ret_ty
            };
            Type::Result(Box::new(ok_ty), Box::new(err_ty.clone()))
        } else if raw_ret_ty == Type::NoneOnly {
            Type::Unit
        } else {
            raw_ret_ty
        };

        let mut visiting = HashSet::new();
        let is_method = self.compute_is_method(module, py_name, stmt_idx, &mut visiting)?;

        let meta = FnMeta {
            name: sanitize_ident(py_name),
            module: module.to_string(),
            stmt_idx,
            params,
            ret_ty,
            is_method,
        };
        self.fn_meta.insert(key, meta.clone());
        Ok(meta)
    }

    fn lower_params(
        &mut self,
        module: &str,
        param_metas: &[FnParamMeta],
    ) -> Result<Vec<Param>, VerifyError> {
        let empty_env = LocalEnv::default();
        let mut params = Vec::with_capacity(param_metas.len());
        for p in param_metas {
            let default = if let Some(def_ast) = &p.default_expr {
                let (e, ety) = self.lower_expr(module, def_ast, &empty_env, Some(&p.ty))?;
                Some(self.coerce_expr(e, &ety, &p.ty, 0)?)
            } else {
                None
            };
            params.push(Param {
                name: p.name.clone(),
                py_name: p.py_name.clone(),
                ty: p.ty.clone(),
                default,
            });
        }
        // Dafny 4 requires default parameter values to form a trailing suffix.
        let mut allow_default = true;
        for p in params.iter_mut().rev() {
            if p.default.is_none() {
                allow_default = false;
            } else if !allow_default {
                p.default = None;
            }
        }
        Ok(params)
    }

    pub(super) fn record_spec_var_type(
        &self,
        ctx: &mut SpecTypeContext,
        var_name: &str,
        ty: &Type,
    ) {
        match ty {
            Type::Option(inner) => {
                ctx.option_paths.insert(var_name.to_string());
                if let Type::Dataclass(dc_name) = inner.as_ref()
                    && let Some(meta) = self.dataclass_meta.get(dc_name)
                {
                    for f in &meta.fields {
                        if matches!(f.ty, Type::Option(_)) {
                            ctx.option_paths
                                .insert(format!("{var_name}.value.{}", f.name));
                            if f.py_name != f.name {
                                ctx.option_paths
                                    .insert(format!("{var_name}.value.{}", f.py_name));
                            }
                        }
                    }
                }
            }
            Type::Tuple(_) => {
                ctx.tuple_vars.insert(var_name.to_string());
            }
            Type::Dataclass(dc_name) => {
                if let Some(meta) = self.dataclass_meta.get(dc_name) {
                    for f in &meta.fields {
                        if matches!(f.ty, Type::Option(_)) {
                            ctx.option_paths.insert(format!("{var_name}.{}", f.name));
                            if f.py_name != f.name {
                                ctx.option_paths.insert(format!("{var_name}.{}", f.py_name));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn build_spec_ctx(
        &self,
        params: &[FnParamMeta],
        ret_ty: &Type,
        self_ty: Option<&Type>,
    ) -> SpecTypeContext {
        let mut ctx = SpecTypeContext::default();
        for p in params {
            self.record_spec_var_type(&mut ctx, &p.name, &p.ty);
            if p.py_name != p.name {
                self.record_spec_var_type(&mut ctx, &p.py_name, &p.ty);
            }
        }
        self.record_spec_var_type(&mut ctx, "result", ret_ty);
        if let Some(ty) = self_ty {
            self.record_spec_var_type(&mut ctx, "self", ty);
            self.record_spec_var_type(&mut ctx, "this", ty);
        }
        ctx
    }

    pub(super) fn build_spec_ctx_from_env(&self, env: &LocalEnv, ret_ty: &Type) -> SpecTypeContext {
        let mut ctx = SpecTypeContext::default();
        for (py_name, (dafny_name, ty)) in &env.vars {
            self.record_spec_var_type(&mut ctx, dafny_name, ty);
            if py_name != dafny_name {
                self.record_spec_var_type(&mut ctx, py_name, ty);
            }
        }
        self.record_spec_var_type(&mut ctx, "result", ret_ty);
        if let Some(ref ty) = env.current_self {
            self.record_spec_var_type(&mut ctx, "self", ty);
            self.record_spec_var_type(&mut ctx, "this", ty);
        }
        ctx
    }

    pub(super) fn desugar_fn_spec(&self, fn_spec: &mut FnSpec, ctx: &SpecTypeContext) {
        for r in &mut fn_spec.requires {
            *r = desugar_contract(r, ctx);
        }
        for e in &mut fn_spec.ensures {
            *e = desugar_contract(e, ctx);
        }
        for d in &mut fn_spec.decreases {
            *d = desugar_contract(d, ctx);
        }
    }

    fn lower_fn_body(&mut self, meta: &FnMeta) -> Result<FunctionDecl, VerifyError> {
        self.current_fn_name = meta.name.clone();
        self.helper_counter = 0;

        let (func, mut fn_spec, inline_specs, def_line, fn_end_line) = {
            let pm = self.loader.get(&meta.module);
            let func = match &pm.stmts[meta.stmt_idx] {
                py::Stmt::FunctionDef(f) => f.clone(),
                _ => unreachable!(),
            };
            let def_line = pm.line_index.line_of(func.name.range().start().to_usize());
            let fn_spec = pm
                .specs
                .fn_specs
                .get(&def_line)
                .cloned()
                .unwrap_or_default();
            let fn_start = pm.line_index.line_of(func.range().start().to_usize());
            let fn_end = pm.line_index.line_of(func.range().end().to_usize());
            let specs: Vec<InlineSpec> = pm
                .specs
                .inline_specs
                .iter()
                .filter(|s| s.line >= fn_start && s.line <= fn_end)
                .cloned()
                .collect();
            (func, fn_spec, specs, def_line, fn_end)
        };

        let spec_ctx = self.build_spec_ctx(&meta.params, &meta.ret_ty, None);
        self.desugar_fn_spec(&mut fn_spec, &spec_ctx);

        let fn_loc = Some(self.loc_at(&meta.module, def_line));
        let requires_locs: Vec<Option<SourceLoc>> = fn_spec
            .requires_lines
            .iter()
            .map(|&l| Some(self.loc_at(&meta.module, l)))
            .collect();
        let ensures_locs: Vec<Option<SourceLoc>> = fn_spec
            .ensures_lines
            .iter()
            .map(|&l| Some(self.loc_at(&meta.module, l)))
            .collect();
        let decreases_locs: Vec<Option<SourceLoc>> = fn_spec
            .decreases_lines
            .iter()
            .map(|&l| Some(self.loc_at(&meta.module, l)))
            .collect();

        let saved_tps = self.push_type_params(&meta.module, func.type_params.as_deref())?;
        let params = self.lower_params(&meta.module, &meta.params)?;

        if self.fn_is_uninterpreted_leaf(&meta.module, func.name.as_str(), &func, &fn_spec)? {
            let (requires, requires_locs, ensures, ensures_locs, decreases, decreases_locs) =
                if fn_spec.assume_pure {
                    (
                        fn_spec.requires,
                        requires_locs,
                        fn_spec.ensures,
                        ensures_locs,
                        fn_spec.decreases,
                        decreases_locs,
                    )
                } else {
                    self.record_auto_axiom(meta.name.clone());
                    (
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                    )
                };
            self.type_param_bounds = saved_tps;
            return Ok(FunctionDecl {
                name: meta.name.clone(),
                params,
                ret_ty: meta.ret_ty.clone(),
                requires,
                requires_locs,
                ensures,
                ensures_locs,
                decreases,
                decreases_locs,
                assume_pure: true,
                is_method: false,
                is_static: false,
                body: None,
                loc: fn_loc,
            });
        }

        let exec_stmts: Vec<&py::Stmt> = func
            .body
            .iter()
            .enumerate()
            .filter(|(i, s)| !(*i == 0 && is_docstring_stmt(s)))
            .map(|(_, s)| s)
            .collect();

        if !meta.is_method && is_pure_map_diff_body(&exec_stmts) {
            let mut env = LocalEnv::default();
            for p in &meta.params {
                env.insert(p.py_name.clone(), p.name.clone(), p.ty.clone());
            }
            let body_expr =
                self.lower_pure_map_diff(&meta.module, &exec_stmts, &env, &meta.ret_ty)?;
            self.type_param_bounds = saved_tps;
            return Ok(FunctionDecl {
                name: meta.name.clone(),
                params,
                ret_ty: meta.ret_ty.clone(),
                requires: fn_spec.requires,
                requires_locs,
                ensures: fn_spec.ensures,
                ensures_locs,
                decreases: fn_spec.decreases,
                decreases_locs,
                assume_pure: false,
                is_method: false,
                is_static: false,
                body: Some(FnBody::Expr(body_expr)),
                loc: fn_loc,
            });
        }

        let result = if meta.is_method {
            let mut env = LocalEnv::default();
            for p in &meta.params {
                env.insert_method_var(p.py_name.clone(), p.name.clone(), p.ty.clone());
            }
            let mut stmts = self.lower_method_stmts(
                &meta.module,
                &exec_stmts,
                &mut env,
                &meta.ret_ty,
                &inline_specs,
                0,
                fn_end_line,
                false,
            )?;
            if matches!(&meta.ret_ty, Type::Result(ok, _) if **ok == Type::Unit)
                && !matches!(
                    stmts.last(),
                    Some(Stmt::Return(_) | Stmt::ReturnMethodCall { .. })
                )
            {
                stmts.push(Stmt::Return(Expr::Ok(Box::new(Expr::UnitLit))));
            }
            Ok(FunctionDecl {
                name: meta.name.clone(),
                params,
                ret_ty: meta.ret_ty.clone(),
                requires: fn_spec.requires,
                requires_locs,
                ensures: fn_spec.ensures,
                ensures_locs,
                decreases: fn_spec.decreases,
                decreases_locs,
                assume_pure: false,
                is_method: true,
                is_static: false,
                body: Some(FnBody::Stmts(stmts)),
                loc: fn_loc,
            })
        } else {
            let mut env = LocalEnv::default();
            for p in &meta.params {
                env.insert(p.py_name.clone(), p.name.clone(), p.ty.clone());
            }
            let inline_asserts: Vec<(usize, String)> = inline_specs
                .iter()
                .filter(|s| s.kind == InlineSpecKind::Assert)
                .map(|s| (s.line, s.text.clone()))
                .collect();
            let body_expr = self.lower_stmts(
                &meta.module,
                &exec_stmts,
                &env,
                &meta.ret_ty,
                &inline_asserts,
                0,
            )?;
            Ok(FunctionDecl {
                name: meta.name.clone(),
                params,
                ret_ty: meta.ret_ty.clone(),
                requires: fn_spec.requires,
                requires_locs,
                ensures: fn_spec.ensures,
                ensures_locs,
                decreases: fn_spec.decreases,
                decreases_locs,
                assume_pure: false,
                is_method: false,
                is_static: false,
                body: Some(FnBody::Expr(body_expr)),
                loc: fn_loc,
            })
        };
        let result = result.map_err(|e| self.enrich_err(&meta.module, e));
        self.type_param_bounds = saved_tps;
        result
    }

    // -------------------------------------------------------------------------
    // Union finalization & prelude computation
    // -------------------------------------------------------------------------

    fn finalize_unions(&mut self) -> Vec<UnionDecl> {
        // 1. Find all dataclass names used standalone outside union member slots.
        let mut standalone_dcs: HashSet<String> = HashSet::new();
        for f in &self.functions {
            for p in &f.params {
                collect_standalone_dataclasses(&p.ty, &mut standalone_dcs);
            }
            collect_standalone_dataclasses(&f.ret_ty, &mut standalone_dcs);
            if let Some(FnBody::Stmts(stmts)) = &f.body {
                collect_standalone_dataclasses_in_stmts(stmts, &mut standalone_dcs);
            }
        }
        for dc in &self.dataclasses {
            if !dc.methods.is_empty() {
                standalone_dcs.insert(dc.name.clone());
            }
            for field in &dc.fields {
                collect_standalone_dataclasses(&field.ty, &mut standalone_dcs);
            }
            for m in &dc.methods {
                for p in &m.params {
                    collect_standalone_dataclasses(&p.ty, &mut standalone_dcs);
                }
                collect_standalone_dataclasses(&m.ret_ty, &mut standalone_dcs);
            }
        }
        for c in &self.constants {
            collect_standalone_dataclasses(&c.ty, &mut standalone_dcs);
        }
        // Any dataclass that appears as a member in more than one union must stay standalone
        // so every union can wrap it cleanly without one union deleting the datatype needed by another.
        let mut union_member_counts: HashMap<String, usize> = HashMap::new();
        for spec in &self.unions {
            for t in &spec.member_types {
                if let Type::Dataclass(name) = t {
                    *union_member_counts.entry(name.clone()).or_insert(0) += 1;
                }
            }
        }
        for (name, count) in union_member_counts {
            if count > 1 {
                standalone_dcs.insert(name);
            }
        }

        // 2. Decide for each union whether all members are mergeable dataclasses.
        let mut union_decls = Vec::with_capacity(self.unions.len());
        let mut merged_dc_names: HashSet<String> = HashSet::new();
        let mut merged_variants: HashSet<(String, String)> = HashSet::new();

        for spec in &self.unions {
            let can_merge = spec.member_types.iter().all(|t| {
                matches!(t, Type::Dataclass(name) if !standalone_dcs.contains(name) && !merged_dc_names.contains(name))
            }) && !has_conflicting_dataclass_fields(&spec.member_types, &self.dataclass_meta);

            let methods = self.union_methods.remove(&spec.name).unwrap_or_default();

            if can_merge {
                let mut variants = Vec::new();
                for t in &spec.member_types {
                    let Type::Dataclass(dc_name) = t else {
                        unreachable!()
                    };
                    let fields = if let Some(&dc_idx) = self.dataclass_indices.get(dc_name) {
                        self.dataclasses[dc_idx].fields.clone()
                    } else {
                        let meta = &self.dataclass_meta[dc_name];
                        meta.fields
                            .iter()
                            .map(|f| DataclassField {
                                name: f.name.clone(),
                                py_name: f.py_name.clone(),
                                ty: f.ty.clone(),
                                default: None,
                            })
                            .collect()
                    };
                    variants.push(UnionVariant {
                        ctor_name: dc_name.clone(),
                        fields,
                    });
                    merged_dc_names.insert(dc_name.clone());
                    merged_variants.insert((spec.name.clone(), dc_name.clone()));
                }
                union_decls.push(UnionDecl {
                    name: spec.name.clone(),
                    merged_dataclasses: true,
                    variants,
                    methods,
                    loc: None,
                });
            } else {
                let mut variants = Vec::new();
                for t in &spec.member_types {
                    let ctor_name = t.union_member_name();
                    let field_name = to_snake_case_ident(&ctor_name);
                    variants.push(UnionVariant {
                        ctor_name,
                        fields: vec![DataclassField {
                            name: field_name.clone(),
                            py_name: field_name,
                            ty: t.clone(),
                            default: None,
                        }],
                    });
                }
                union_decls.push(UnionDecl {
                    name: spec.name.clone(),
                    merged_dataclasses: false,
                    variants,
                    methods,
                    loc: None,
                });
            }
        }

        // Remove merged dataclasses from standalone datatype list.
        self.dataclasses
            .retain(|dc| !merged_dc_names.contains(&dc.name));

        // 3. Detect constructor names that collide across datatypes or with datatype names.
        let mut ctor_counts: HashMap<String, usize> = HashMap::new();
        let mut type_names: HashSet<String> = HashSet::new();
        for e in &self.enums {
            type_names.insert(e.name.clone());
            for (m, _) in &e.members {
                *ctor_counts.entry(m.clone()).or_insert(0) += 1;
            }
        }
        for dc in &self.dataclasses {
            type_names.insert(dc.name.clone());
            *ctor_counts.entry(dc.name.clone()).or_insert(0) += 1;
        }
        for u in &union_decls {
            type_names.insert(u.name.clone());
            for v in &u.variants {
                *ctor_counts.entry(v.ctor_name.clone()).or_insert(0) += 1;
            }
        }
        let ambiguous: HashSet<String> = ctor_counts
            .into_iter()
            .filter_map(|(k, c)| (c > 1).then_some(k))
            .collect();

        // 4. Rewrite expressions/statements for merged unions, UnionUnwraps & constructor qualification.
        for f in &mut self.functions {
            rewrite_union_fn(f, &merged_variants, &ambiguous, &type_names);
        }
        for e in &mut self.enums {
            for m in &mut e.methods {
                rewrite_union_fn(m, &merged_variants, &ambiguous, &type_names);
            }
        }
        for dc in &mut self.dataclasses {
            for f in &mut dc.fields {
                if let Some(def) = &mut f.default {
                    rewrite_union_expr(def, &merged_variants, &ambiguous, &type_names);
                }
            }
            for m in &mut dc.methods {
                rewrite_union_fn(m, &merged_variants, &ambiguous, &type_names);
            }
        }
        for u in &mut union_decls {
            for v in &mut u.variants {
                for f in &mut v.fields {
                    if let Some(def) = &mut f.default {
                        rewrite_union_expr(def, &merged_variants, &ambiguous, &type_names);
                    }
                }
            }
            for m in &mut u.methods {
                rewrite_union_fn(m, &merged_variants, &ambiguous, &type_names);
            }
        }
        for c in &mut self.constants {
            rewrite_union_expr(&mut c.value, &merged_variants, &ambiguous, &type_names);
        }

        union_decls
    }

    fn recompute_prelude(&mut self, unions: &[UnionDecl], spec_decls: &[String]) {
        let mut p = PreludeNeeds::default();
        for e in &self.enums {
            for m in &e.methods {
                scan_fn_prelude(m, &mut p);
            }
        }
        for dc in &self.dataclasses {
            for f in &dc.fields {
                p.record_type(&f.ty);
                if let Some(def) = &f.default {
                    scan_expr_prelude(def, &mut p);
                }
            }
            for m in &dc.methods {
                scan_fn_prelude(m, &mut p);
            }
        }
        for u in unions {
            for v in &u.variants {
                for f in &v.fields {
                    p.record_type(&f.ty);
                    if let Some(def) = &f.default {
                        scan_expr_prelude(def, &mut p);
                    }
                }
            }
            for m in &u.methods {
                scan_fn_prelude(m, &mut p);
            }
        }
        for c in &self.constants {
            p.record_type(&c.ty);
            scan_expr_prelude(&c.value, &mut p);
        }
        for f in &self.functions {
            scan_fn_prelude(f, &mut p);
        }
        for spec in spec_decls {
            scan_spec_text_prelude(spec, &mut p);
            if spec.contains("PyIntFromRealOfInt(") || spec.contains("PyIntFromRealLeInt(") {
                p.py_int_from_real = true;
            }
        }
        if self.enums.iter().any(|e| e.emit_parse_fn) {
            p.option = true;
        }
        // Ensure `EnumName_value` is emitted for any enum referenced by `Expr::EnumValue`
        // (including coercions inserted by `coerce_expr`).
        let mut needed_enum_values: HashSet<String> = HashSet::new();
        for f in &self.functions {
            collect_enum_value_uses_fn(f, &mut needed_enum_values);
        }
        for e in &self.enums {
            for m in &e.methods {
                collect_enum_value_uses_fn(m, &mut needed_enum_values);
            }
        }
        for dc in &self.dataclasses {
            for fld in &dc.fields {
                if let Some(def) = &fld.default {
                    collect_enum_value_uses_expr(def, &mut needed_enum_values);
                }
            }
            for m in &dc.methods {
                collect_enum_value_uses_fn(m, &mut needed_enum_values);
            }
        }
        for u in unions {
            for m in &u.methods {
                collect_enum_value_uses_fn(m, &mut needed_enum_values);
            }
        }
        for c in &self.constants {
            collect_enum_value_uses_expr(&c.value, &mut needed_enum_values);
        }
        for e in &mut self.enums {
            if needed_enum_values.contains(&e.name) {
                e.emit_value_fn = true;
            }
        }
        // Filter out opaque type placeholders whose names were resolved to a declared
        // Enum, Dataclass, or Union (e.g., recursive type aliases like `ChannelJsonValue`).
        let mut declared: HashSet<&str> = HashSet::new();
        for e in &self.enums {
            declared.insert(e.name.as_str());
        }
        for dc in &self.dataclasses {
            declared.insert(dc.name.as_str());
        }
        for u in unions {
            declared.insert(u.name.as_str());
        }
        p.opaque_types.retain(|t| !declared.contains(t.as_str()));
        p.opaque_types.sort();
        p.opaque_types.dedup();
        self.prelude = p;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::{emit_dafny, runner};

    fn write_test_dir(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "leesh_verify_lower_test_{name}_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        for (rel, content) in files {
            let p = dir.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, content).unwrap();
        }
        dir
    }

    fn try_find_dafny() -> Option<PathBuf> {
        let bin = runner::resolve_dafny_bin(None, None).ok()?;
        let ok = std::process::Command::new(&bin)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success());
        ok.then_some(bin)
    }

    fn run_dafny_verify(dafny_bin: &Path, dir: &Path, name: &str, code: &str) {
        let dfy = dir.join(format!("{name}.dfy"));
        std::fs::write(&dfy, code).unwrap();
        let output = std::process::Command::new(dafny_bin)
            .args(["verify", "--verification-time-limit", "30"])
            .arg(&dfy)
            .output()
            .expect("failed to execute dafny");
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            output.status.success(),
            "Dafny verification failed for {name}:\n{combined}\n--- Generated Dafny ---\n{code}"
        );
    }

    #[test]
    fn detects_ruff_spaced_and_unspaced_verify_markers() {
        let dir = write_test_dir(
            "markers",
            &[
                (
                    "spaced.py",
                    "# @ verify\ndef f(x: int) -> int:\n    return x\n",
                ),
                (
                    "unspaced.py",
                    "#@ verify\ndef f(x: int) -> int:\n    return x\n",
                ),
                (
                    "extra_space.py",
                    "#@  verify\ndef f(x: int) -> int:\n    return x\n",
                ),
                (
                    "ruff_extra.py",
                    "# @  verify\ndef f(x: int) -> int:\n    return x\n",
                ),
                (
                    "no_space.py",
                    "# @verify\ndef f(x: int) -> int:\n    return x\n",
                ),
                (
                    "commented_dec.py",
                    "# @dataclass\ndef f(x: int) -> int:\n    return x\n",
                ),
                (
                    "in_string.py",
                    "S = '''\n# @ verify\n'''\ndef f(x: int) -> int:\n    return x\n",
                ),
            ],
        );

        assert!(file_has_verify_markers(&dir.join("spaced.py")));
        assert!(file_has_verify_markers(&dir.join("unspaced.py")));
        assert!(file_has_verify_markers(&dir.join("extra_space.py")));
        assert!(file_has_verify_markers(&dir.join("ruff_extra.py")));
        assert!(file_has_verify_markers(&dir.join("no_space.py")));
        assert!(!file_has_verify_markers(&dir.join("commented_dec.py")));
        assert!(!file_has_verify_markers(&dir.join("in_string.py")));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn function_if_branch_assert_does_not_duplicate_into_else() {
        let dir = write_test_dir(
            "if_assert_scope",
            &[(
                "src/branch_asserts.py",
                r#"
# @ verify
# @ ensures result >= 0
def abs_val(x: int) -> int:
    if x > 0:
        # @ assert x > 0
        return x
    return -x

# @ verify
# @ ensures result >= 0
def non_returning_if_else(x: int) -> int:
    if x > 0:
        y = x + 1
    else:
        # @ assert x <= 0
        return 0
    return y

# @ verify
# @ ensures result in [-1, 0, 1]
def sign(x: int) -> int:
    if x > 0:
        # @ assert x > 0
        return 1
    elif x < 0:
        # @ assert x < 0
        return -1
    else:
        # @ assert x == 0
        return 0
"#,
            )],
        );

        let py_path = dir.join("src/branch_asserts.py");
        let report = lower_file_with_report(
            &py_path,
            "branch_asserts",
            "src/branch_asserts.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();
        let emitted = emit_dafny::emit_module_with_map(&report.ir);

        // Each branch-scoped assert must appear ONCE in the emitted Dafny, never leaked to sibling branches.
        assert_eq!(
            emitted.code.matches("assert x > 0;").count(),
            2, // once in abs_val, once in sign
            "unexpected assert x > 0 count:\n{}",
            emitted.code
        );
        assert_eq!(
            emitted.code.matches("assert x <= 0;").count(),
            1,
            "unexpected assert x <= 0 count:\n{}",
            emitted.code
        );
        assert_eq!(
            emitted.code.matches("assert x < 0;").count(),
            1,
            "unexpected assert x < 0 count:\n{}",
            emitted.code
        );
        assert_eq!(
            emitted.code.matches("assert x == 0;").count(),
            1,
            "unexpected assert x == 0 count:\n{}",
            emitted.code
        );

        if let Some(dafny_bin) = try_find_dafny() {
            run_dafny_verify(&dafny_bin, &dir, "branch_asserts", &emitted.code);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn sidecar_dsl_ruff_comments_and_builtin_arith_prelude_verify_end_to_end() {
        let dir = write_test_dir(
            "ergonomics_e2e",
            &[
                (
                    "src/billing.py",
                    r#"
from dataclasses import dataclass

MAX_RATE = 100

@dataclass(frozen=True)
class Window:
    deadline: int | None
    limit: int

    # @ verify
    # @ ensures self.deadline is not None and self.deadline < now => result == True
    # @ ensures self.deadline is None => not result
    def is_expired(self, now: int) -> bool:
        if self.deadline is not None:
            return self.deadline < now
        return False

# @ assume_pure
def external_audit(x: int) -> int:
    return x

# @ verify
# @ requires max_conn > 0 and active_conn >= 0
# @ ensures 0 <= result[0] <= max_conn
# @ ensures result[1] == True <=> result[0] > 0
# @ ensures BudgetValid(result[0], max_conn)
def compute_quota(max_conn: int, active_conn: int) -> tuple[int, bool]:
    cap = int(float(max_conn) * 0.8)
    # @ assert 0 <= cap <= max_conn by {
    # @   RealMulBounds(max_conn as real, 0.8);
    # @   PyIntFromRealLeInt((max_conn as real) * 0.8, max_conn);
    # @ }
    if active_conn >= cap:
        return (0, False)
    avail = cap - active_conn
    return (avail, avail > 0)

# @ verify
# @ requires x is not None => x >= 0
# @ ensures implies(x is not None, result >= x)
# @ ensures x is None => result == 0
def bump_optional(x: int | None) -> int:
    if x is None:
        return 0
    return x + 1

# @ verify
# @ requires all(xs[i] >= 0 for i in range(len(xs)))
# @ ensures result >= 0
# @ ensures any(v > 0 for v in xs) => result > 0
def sum_nonneg(xs: list[int]) -> int:
    total = 0
    # @ invariant 0 <= i <= len(xs)
    # @ invariant total >= 0
    # @ invariant any(xs[k] > 0 for k in range(i)) => total > 0
    for i in range(len(xs)):
        total = total + xs[i]
    return total

# @ verify
# @ requires a <= b and k > 0 and p > 0.0
# @ ensures result == True
def check_prelude_lemmas(a: int, b: int, k: int, p: float) -> bool:
    # @ assert a * k <= b * k by {
    # @   IntMulMono(a, b, k);
    # @ }
    # @ assert float(a) / p <= float(b) / p by {
    # @   RealDivMono(a as real, b as real, p);
    # @ }
    # @ assert PyIntFromReal(a as real) == a by {
    # @   PyIntFromRealOfInt(a);
    # @ }
    _ = int(p)
    return True
"#,
                ),
                (
                    "src/billing.verify.dfy",
                    r#"// Sidecar helper specs for billing.py
predicate BudgetValid(q: int, limit: int) {
  0 <= q <= limit && MAX_RATE == 100
}

function BonusCap(n: int): int {
  n + 1
}

lemma BudgetMonotone(a: int, b: int, limit: int)
  requires 0 <= a <= b <= limit
  ensures BudgetValid(b, limit) ==> BudgetValid(a, limit)
{}
"#,
                ),
            ],
        );

        let py_path = dir.join("src/billing.py");
        let report = lower_file_with_report(
            &py_path,
            "billing",
            "src/billing.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();

        // Check LowerReport fields
        assert!(report.has_verify_markers);
        let expected_sidecar = dir.join("src/billing.verify.dfy").canonicalize().unwrap();
        assert_eq!(report.sidecar_path.as_ref(), Some(&expected_sidecar));
        assert!(
            report
                .verified_callables
                .contains(&"compute_quota".to_string())
        );
        assert!(
            report
                .verified_callables
                .contains(&"bump_optional".to_string())
        );
        assert!(
            report
                .verified_callables
                .contains(&"sum_nonneg".to_string())
        );
        assert!(
            report
                .verified_callables
                .contains(&"check_prelude_lemmas".to_string())
        );
        assert!(
            report
                .verified_callables
                .contains(&"Window.is_expired".to_string())
        );
        assert!(
            !report
                .verified_callables
                .contains(&"external_audit".to_string())
        );

        let emitted = emit_dafny::emit_module_with_map(&report.ir);

        // Header comment mentions sibling `.verify.dfy`
        assert!(emitted.code.contains("src/billing.verify.dfy"));
        // Both sidecar predicate & function got normalized to `ghost`
        assert!(emitted.code.contains("ghost predicate BudgetValid("));
        assert!(emitted.code.contains("ghost function BonusCap("));
        // Constant MAX_RATE referenced ONLY in sidecar was still emitted!
        assert!(emitted.code.contains("const MAX_RATE: int := 100"));
        // Built-in prelude lemmas emitted automatically
        assert!(emitted.code.contains("lemma PyIntFromRealOfInt("));
        assert!(emitted.code.contains("lemma PyIntFromRealLeInt("));
        assert!(emitted.code.contains("lemma RealMulBounds("));
        assert!(emitted.code.contains("lemma IntMulMono("));
        assert!(emitted.code.contains("lemma RealDivMono("));

        // Exact source map pointing to sidecar line 10 for `lemma BudgetMonotone`
        let lemma_line_idx = emitted
            .code
            .lines()
            .position(|l| l.contains("lemma BudgetMonotone("))
            .expect("lemma BudgetMonotone emitted");
        assert_eq!(
            emitted.source_map[lemma_line_idx],
            Some(SourceLoc {
                path: "src/billing.verify.dfy".to_string(),
                line: 10,
            })
        );

        if let Some(dafny_bin) = try_find_dafny() {
            run_dafny_verify(&dafny_bin, &dir, "billing", &emitted.code);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn prelude_does_not_duplicate_user_defined_arithmetic_lemmas() {
        let dir = write_test_dir(
            "custom_lemma_compat",
            &[(
                "src/custom.py",
                r#"
#@ spec lemma RealMulBounds(d: real, f: real)
#@   requires d >= 0.0 && 0.0 <= f <= 1.0
#@   ensures 0.0 <= d * f <= d
#@ {
#@   if d == 0.0 || f == 0.0 || f == 1.0 {}
#@   else {
#@     assert d * f > 0.0;
#@     assert d * (1.0 - f) > 0.0;
#@   }
#@ }

#@ verify
#@ requires n >= 0
#@ ensures 0 <= result <= n
def scale(n: int) -> int:
    x = int(float(n) * 0.5)
    #@ assert 0 <= x <= n by {
    #@   RealMulBounds(n as real, 0.5);
    #@   PyIntFromRealLeInt((n as real) * 0.5, n);
    #@ }
    return x
"#,
            )],
        );

        let py_path = dir.join("src/custom.py");
        let report = lower_file_with_report(
            &py_path,
            "custom",
            "src/custom.py",
            vec![dir.join("src")],
            Some(&dir),
        )
        .unwrap();
        let emitted = emit_dafny::emit_module_with_map(&report.ir);

        assert_eq!(
            emitted.code.matches("lemma RealMulBounds(").count(),
            1,
            "RealMulBounds should not be duplicated when user defines it:\n{}",
            emitted.code
        );

        if let Some(dafny_bin) = try_find_dafny() {
            run_dafny_verify(&dafny_bin, &dir, "custom", &emitted.code);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }
}
