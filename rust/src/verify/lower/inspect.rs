//! Per-callable readiness inspection (`leesh verify inspect`).

use super::*;

#[derive(Debug, Clone)]
pub struct UnionCtorInfo {
    pub union_name: String,
    pub constructors: Vec<String>,
}

#[derive(Debug, Clone)]
pub enum InspectOutcome {
    Ready {
        dafny_name: String,
        is_method: bool,
        is_static: bool,
        params: Vec<(String, String)>,
        ret_ty: String,
        unions: Vec<UnionCtorInfo>,
        auto_axioms: Vec<String>,
        renamed: Vec<String>,
    },
    AssumePure {
        dafny_name: String,
        is_static: bool,
        params: Vec<(String, String)>,
        ret_ty: String,
    },
    Blocked {
        reason: String,
    },
}

#[derive(Debug, Clone)]
pub struct CallableInspect {
    pub py_name: String,
    pub line: usize,
    pub marked_verify: bool,
    pub is_property: bool,
    pub outcome: InspectOutcome,
}

#[derive(Debug, Clone)]
pub struct FileInspectReport {
    pub source_rel_path: String,
    pub callables: Vec<CallableInspect>,
    pub constants: Vec<(String, String)>,
    pub properties: Vec<String>,
    pub time_unit: Option<&'static str>,
}

pub fn inspect_file(
    target_path: &Path,
    rel_module_no_ext: &str,
    source_rel_path: &str,
    src_roots: Vec<PathBuf>,
    workspace_root: Option<&Path>,
) -> Result<FileInspectReport, VerifyError> {
    let target_module = rel_module_no_ext.replace(['/', '\\'], ".");
    let mut loader = ModuleLoader::new(src_roots, workspace_root.map(Path::to_path_buf));
    loader.load_file(&target_module, target_path)?;

    enum InspectTarget {
        TopLevelFn {
            py_name: String,
            stmt_idx: usize,
            line: usize,
            marked: bool,
        },
        ClassMethod {
            class_name: String,
            class_idx: usize,
            method_name: String,
            line: usize,
            marked: bool,
            is_property: bool,
        },
    }

    let (targets, mod_const_items): (Vec<InspectTarget>, Vec<(String, usize)>) = {
        let pm = loader.get(&target_module);
        let mut out = Vec::new();
        let mut const_items = Vec::new();
        for (idx, stmt) in pm.stmts.iter().enumerate() {
            match stmt {
                py::Stmt::FunctionDef(f) => {
                    let def_line = pm.line_index.line_of(f.name.range().start().to_usize());
                    let marked = pm.specs.fn_specs.get(&def_line).is_some_and(|s| s.verify);
                    out.push(InspectTarget::TopLevelFn {
                        py_name: f.name.as_str().to_string(),
                        stmt_idx: idx,
                        line: def_line,
                        marked,
                    });
                }
                py::Stmt::ClassDef(c) => {
                    let cls_name = c.name.as_str().to_string();
                    for member in &c.body {
                        if let py::Stmt::FunctionDef(m) = member {
                            let mname = m.name.as_str();
                            if mname.starts_with("__") {
                                continue;
                            }
                            let def_line = pm.line_index.line_of(m.name.range().start().to_usize());
                            let marked = pm.specs.fn_specs.get(&def_line).is_some_and(|s| s.verify);
                            out.push(InspectTarget::ClassMethod {
                                class_name: cls_name.clone(),
                                class_idx: idx,
                                method_name: mname.to_string(),
                                line: def_line,
                                marked,
                                is_property: has_decorator(m, "property"),
                            });
                        }
                    }
                }
                _ => {
                    for (cname, &cidx) in &pm.constants {
                        if cidx == idx {
                            const_items.push((cname.clone(), idx));
                        }
                    }
                }
            }
        }
        (out, const_items)
    };

    struct RawInspectReady {
        owner: Option<String>,
        decl: FunctionDecl,
        unions: Vec<UnionSpec>,
        standalone_dcs: HashSet<String>,
        dc_fields: HashMap<String, Vec<DataclassField>>,
        auto_axioms: Vec<String>,
    }

    enum RawInspectOutcome {
        Ready(Box<RawInspectReady>),
        Blocked(String),
    }

    let mut raw_callables: Vec<(String, usize, bool, bool, RawInspectOutcome)> =
        Vec::with_capacity(targets.len());
    let mut seen_constants: Vec<(String, String)> = Vec::new();
    let mut seen_properties: Vec<String> = Vec::new();
    let mut uses_time_types = false;
    let mut uses_us_unit = false;

    let mut merge_inspect_meta = |lowerer: &Lowerer| {
        for c in &lowerer.constants {
            let entry = (c.name.clone(), c.ty.dafny_name());
            if !seen_constants.contains(&entry) {
                seen_constants.push(entry);
            }
        }
        for dc in &lowerer.dataclasses {
            if let Some(meta) = lowerer.dataclass_meta.get(&dc.name) {
                for m in &dc.methods {
                    let is_prop = meta
                        .methods
                        .iter()
                        .any(|(py_n, mm)| mm.is_property && sanitize_ident(py_n) == m.name);
                    if is_prop {
                        let sig = format!("{}.{}(): {}", dc.name, m.name, m.ret_ty.dafny_name());
                        if !seen_properties.contains(&sig) {
                            seen_properties.push(sig);
                        }
                    }
                }
            }
        }
        if lowerer.prelude.datetime || lowerer.prelude.timedelta || lowerer.prelude.time {
            uses_time_types = true;
            if lowerer.prelude.time_unit_us {
                uses_us_unit = true;
            }
        }
    };

    let collect_raw = |lowerer: &Lowerer, owner: Option<String>, decl: FunctionDecl| {
        let standalone_dcs = lowerer.collect_standalone_dc_set();
        let mut dc_fields: HashMap<String, Vec<DataclassField>> = HashMap::new();
        for dc in &lowerer.dataclasses {
            dc_fields.insert(dc.name.clone(), dc.fields.clone());
        }
        for (name, meta) in &lowerer.dataclass_meta {
            dc_fields.entry(name.clone()).or_insert_with(|| {
                meta.fields
                    .iter()
                    .map(|f| DataclassField {
                        name: f.name.clone(),
                        py_name: f.py_name.clone(),
                        ty: f.ty.clone(),
                        default: None,
                    })
                    .collect()
            });
        }
        RawInspectReady {
            owner,
            decl,
            unions: lowerer.unions.clone(),
            standalone_dcs,
            dc_fields,
            auto_axioms: lowerer.auto_axioms.clone(),
        }
    };

    for target in targets {
        let (py_name, line, marked_verify, is_property, outcome) = match target {
            InspectTarget::TopLevelFn {
                py_name,
                stmt_idx,
                line,
                marked,
            } => {
                let mut lowerer = Lowerer::new(loader, target_module.clone());
                let r = lowerer.inspect_single_fn(&py_name, stmt_idx);
                let out = match r {
                    Ok(decl) => {
                        merge_inspect_meta(&lowerer);
                        RawInspectOutcome::Ready(Box::new(collect_raw(&lowerer, None, decl)))
                    }
                    Err(err) => RawInspectOutcome::Blocked(err.message),
                };
                loader = lowerer.loader;
                (py_name, line, marked, false, out)
            }
            InspectTarget::ClassMethod {
                class_name,
                class_idx,
                method_name,
                line,
                marked,
                is_property,
            } => {
                let mut lowerer = Lowerer::new(loader, target_module.clone());
                let r = lowerer.inspect_single_method(class_idx, &method_name);
                let out = match r {
                    Ok((owner_name, decl)) => {
                        merge_inspect_meta(&lowerer);
                        RawInspectOutcome::Ready(Box::new(collect_raw(
                            &lowerer,
                            Some(owner_name),
                            decl,
                        )))
                    }
                    Err(err) => RawInspectOutcome::Blocked(err.message),
                };
                loader = lowerer.loader;
                (
                    format!("{class_name}.{method_name}"),
                    line,
                    marked,
                    is_property,
                    out,
                )
            }
        };
        raw_callables.push((py_name, line, marked_verify, is_property, outcome));
    }

    // Compute file-wide shared-variant union wrapping BEFORE formatting union declarations,
    // matching `finalize_unions` when `verify gen` lowers the file's callables together.
    let mut file_unions: HashMap<String, Vec<Type>> = HashMap::new();
    let mut file_standalone_dcs: HashSet<String> = HashSet::new();
    let mut file_dc_fields: HashMap<String, Vec<DataclassField>> = HashMap::new();
    for (_, _, _, _, outcome) in &raw_callables {
        if let RawInspectOutcome::Ready(raw) = outcome {
            file_standalone_dcs.extend(raw.standalone_dcs.iter().cloned());
            for u in &raw.unions {
                file_unions
                    .entry(u.name.clone())
                    .or_insert_with(|| u.member_types.clone());
            }
            for (k, v) in &raw.dc_fields {
                file_dc_fields.entry(k.clone()).or_insert_with(|| v.clone());
            }
        }
    }
    let mut union_member_counts: HashMap<String, usize> = HashMap::new();
    for members in file_unions.values() {
        for t in members {
            if let Type::Dataclass(name) = t {
                *union_member_counts.entry(name.clone()).or_insert(0) += 1;
            }
        }
    }
    for (name, count) in union_member_counts {
        if count > 1 {
            file_standalone_dcs.insert(name);
        }
    }

    let mut callables = Vec::with_capacity(raw_callables.len());
    for (py_name, line, marked_verify, is_property, raw_outcome) in raw_callables {
        let outcome = match raw_outcome {
            RawInspectOutcome::Blocked(reason) => InspectOutcome::Blocked { reason },
            RawInspectOutcome::Ready(raw) => build_inspect_ready_from_raw(
                raw.owner.as_deref(),
                &raw.decl,
                &raw.unions,
                &file_standalone_dcs,
                &file_dc_fields,
                raw.auto_axioms,
            ),
        };
        callables.push(CallableInspect {
            py_name,
            line,
            marked_verify,
            is_property,
            outcome,
        });
    }

    // Also try lowering top-level module constants not already referenced by a READY callable.
    for (cname, cidx) in mod_const_items {
        let dafny_c = sanitize_ident(&cname);
        if seen_constants.iter().any(|(n, _)| n == &dafny_c) {
            continue;
        }
        let mut lowerer = Lowerer::new(loader, target_module.clone());
        if let Ok((name, ty)) = lowerer.register_constant(&target_module, &cname, cidx) {
            let entry = (name, ty.dafny_name());
            if !seen_constants.contains(&entry) {
                seen_constants.push(entry);
            }
        }
        loader = lowerer.loader;
    }

    let time_unit = if uses_time_types {
        Some(if uses_us_unit {
            "microseconds"
        } else {
            "seconds"
        })
    } else {
        None
    };

    Ok(FileInspectReport {
        source_rel_path: source_rel_path.to_string(),
        callables,
        constants: seen_constants,
        properties: seen_properties,
        time_unit,
    })
}

fn has_conflicting_fields_in_map(
    members: &[Type],
    dc_fields: &HashMap<String, Vec<DataclassField>>,
) -> bool {
    let mut seen: HashMap<String, Type> = HashMap::new();
    for m in members {
        if let Type::Dataclass(name) = m
            && let Some(fields) = dc_fields.get(name)
        {
            for f in fields {
                if let Some(prev) = seen.get(&f.name) {
                    if prev != &f.ty {
                        return true;
                    }
                } else {
                    seen.insert(f.name.clone(), f.ty.clone());
                }
            }
        }
    }
    false
}

fn build_inspect_ready_from_raw(
    owner: Option<&str>,
    decl: &FunctionDecl,
    unions: &[UnionSpec],
    file_standalone_dcs: &HashSet<String>,
    file_dc_fields: &HashMap<String, Vec<DataclassField>>,
    auto_axioms: Vec<String>,
) -> InspectOutcome {
    let mut referenced_unions: HashSet<String> = HashSet::new();
    let mut referenced_dcs: HashSet<String> = HashSet::new();
    fn collect_type_names(
        ty: &Type,
        out_unions: &mut HashSet<String>,
        out_dcs: &mut HashSet<String>,
    ) {
        match ty {
            Type::Union(name) => {
                out_unions.insert(name.clone());
            }
            Type::Dataclass(name) => {
                out_dcs.insert(name.clone());
            }
            Type::Option(i) | Type::Seq(i) | Type::Set(i) => {
                collect_type_names(i, out_unions, out_dcs);
            }
            Type::Result(a, b) | Type::Map(a, b) => {
                collect_type_names(a, out_unions, out_dcs);
                collect_type_names(b, out_unions, out_dcs);
            }
            Type::Tuple(es) => {
                for e in es {
                    collect_type_names(e, out_unions, out_dcs);
                }
            }
            _ => {}
        }
    }
    for p in &decl.params {
        collect_type_names(&p.ty, &mut referenced_unions, &mut referenced_dcs);
    }
    collect_type_names(&decl.ret_ty, &mut referenced_unions, &mut referenced_dcs);

    let mut renamed: Vec<String> = Vec::new();
    let mut record_rename = |py_name: &str, dafny_name: &str| {
        if py_name != dafny_name && crate::verify::ir::is_dafny_reserved(py_name) {
            let entry = format!("{py_name} -> {dafny_name}");
            if !renamed.contains(&entry) {
                renamed.push(entry);
            }
        }
    };
    for p in &decl.params {
        record_rename(&p.py_name, &p.name);
    }

    let union_infos: Vec<UnionCtorInfo> = unions
        .iter()
        .filter(|u| referenced_unions.contains(&u.name))
        .map(|u| {
            let can_merge =
                u.member_types.iter().all(
                    |t| matches!(t, Type::Dataclass(name) if !file_standalone_dcs.contains(name)),
                ) && !has_conflicting_fields_in_map(&u.member_types, file_dc_fields);
            let constructors = if can_merge {
                u.member_types
                    .iter()
                    .map(|t| {
                        let Type::Dataclass(dc_name) = t else {
                            unreachable!()
                        };
                        let fields = file_dc_fields
                            .get(dc_name)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        for f in fields {
                            record_rename(&f.py_name, &f.name);
                        }
                        if fields.is_empty() {
                            dc_name.clone()
                        } else {
                            let fs: Vec<String> = fields
                                .iter()
                                .map(|f| format!("{}: {}", f.name, f.ty.dafny_name()))
                                .collect();
                            format!("{dc_name}({})", fs.join(", "))
                        }
                    })
                    .collect()
            } else {
                u.member_types
                    .iter()
                    .map(|t| {
                        if let Type::Dataclass(dc_name) = t
                            && let Some(fields) = file_dc_fields.get(dc_name)
                        {
                            for f in fields {
                                record_rename(&f.py_name, &f.name);
                            }
                        }
                        let ctor_name = t.union_member_name();
                        let field_name = to_snake_case_ident(&ctor_name);
                        format!("{ctor_name}({field_name}: {})", t.dafny_name())
                    })
                    .collect()
            };
            UnionCtorInfo {
                union_name: u.name.clone(),
                constructors,
            }
        })
        .collect();

    for dc_name in &referenced_dcs {
        if let Some(fields) = file_dc_fields.get(dc_name) {
            for f in fields {
                record_rename(&f.py_name, &f.name);
            }
        }
    }

    let dafny_name = match owner {
        Some(cls) if !cls.is_empty() => format!("{cls}.{}", decl.name),
        _ => decl.name.clone(),
    };
    let params = decl
        .params
        .iter()
        .map(|p| (p.name.clone(), p.ty.dafny_name()))
        .collect();

    if decl.assume_pure {
        return InspectOutcome::AssumePure {
            dafny_name,
            is_static: decl.is_static,
            params,
            ret_ty: decl.ret_ty.dafny_name(),
        };
    }

    InspectOutcome::Ready {
        dafny_name,
        is_method: decl.is_method,
        is_static: decl.is_static,
        params,
        ret_ty: decl.ret_ty.dafny_name(),
        unions: union_infos,
        auto_axioms,
        renamed,
    }
}

impl Lowerer {
    pub(super) fn collect_standalone_dc_set(&self) -> HashSet<String> {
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
        standalone_dcs
    }

    pub(super) fn inspect_single_fn(
        &mut self,
        py_name: &str,
        stmt_idx: usize,
    ) -> Result<FunctionDecl, VerifyError> {
        let target_mod = self.target_module.clone();
        let key = (target_mod.clone(), py_name.to_string());
        self.seeded_verify_fns.insert(key.clone());
        let meta = self.register_fn_sig(&target_mod, py_name, stmt_idx)?;
        self.enqueue_fn(key);
        self.drain_fn_worklist()?;
        let unions = self.finalize_unions();
        self.recompute_prelude(&unions, &[]);
        self.functions
            .iter()
            .find(|f| f.name == meta.name)
            .cloned()
            .ok_or_else(|| VerifyError::new(format!("internal: `{}` not lowered", meta.name)))
    }

    pub(super) fn inspect_single_method(
        &mut self,
        class_idx: usize,
        method_name: &str,
    ) -> Result<(String, FunctionDecl), VerifyError> {
        let target_mod = self.target_module.clone();
        if let Some((class_py_name, body_idx)) =
            self.find_standalone_staticmethod(&target_mod, class_idx, method_name)
        {
            let key_name = format!("{class_py_name}.{method_name}");
            let key = (target_mod.clone(), key_name.clone());
            self.seeded_verify_fns.insert(key.clone());
            let meta = self.register_static_class_method(
                &target_mod,
                class_idx,
                body_idx,
                &class_py_name,
                method_name,
            )?;
            self.enqueue_fn(key);
            self.drain_fn_worklist()?;
            let unions = self.finalize_unions();
            self.recompute_prelude(&unions, &[]);
            let decl = self
                .functions
                .iter()
                .find(|f| f.name == meta.name)
                .cloned()
                .ok_or_else(|| {
                    VerifyError::new(format!("internal: `{}` not lowered", meta.name))
                })?;
            return Ok((String::new(), decl));
        }
        let ty = self.register_class_type(&target_mod, class_idx)?;
        let (owner_name, dafny_method) = match ty {
            Type::Dataclass(dc_name) => {
                self.seeded_verify_methods
                    .insert((dc_name.clone(), method_name.to_string()));
                let (dm, _, _) = self.ensure_dataclass_method(&dc_name, method_name)?;
                (dc_name, dm)
            }
            Type::Enum(enum_name) => {
                self.seeded_verify_methods
                    .insert((enum_name.clone(), method_name.to_string()));
                let (dm, _, _) = self.ensure_enum_method(&enum_name, method_name)?;
                (enum_name, dm)
            }
            other => {
                return Err(VerifyError::new(format!(
                    "cannot inspect method `{method_name}` on `{}`",
                    other.dafny_name()
                )));
            }
        };
        self.drain_fn_worklist()?;
        let unions = self.finalize_unions();
        self.recompute_prelude(&unions, &[]);
        let decl = self
            .dataclasses
            .iter()
            .find(|d| d.name == owner_name)
            .and_then(|d| d.methods.iter().find(|m| m.name == dafny_method))
            .or_else(|| {
                self.enums
                    .iter()
                    .find(|e| e.name == owner_name)
                    .and_then(|e| e.methods.iter().find(|m| m.name == dafny_method))
            })
            .cloned()
            .ok_or_else(|| {
                VerifyError::new(format!(
                    "internal: `{owner_name}.{dafny_method}` not lowered"
                ))
            })?;
        Ok((owner_name, decl))
    }
}
