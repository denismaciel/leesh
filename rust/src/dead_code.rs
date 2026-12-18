//! Deterministic, layer-aware cross-file dead-code analysis (`LIT510`, `LIT511`, `LIT512`, `LIT514`).
use crate::{
    model::{
        DeadCodeSummary, DeadDef, DeadDefKind, Finding, Source, def_flags, finding_at,
        relative_name,
    },
    workspace::Workspace,
};
use std::collections::{HashMap, HashSet, VecDeque};

const SERVER_ENTRY_BASENAMES: &[&str] = &[
    "__main__.py",
    "app.py",
    "asgi.py",
    "cli.py",
    "main.py",
    "scheduler.py",
    "server.py",
    "worker.py",
    "wsgi.py",
];

const PYTEST_HOOK_PREFIX: &str = "pytest_";
const PYTEST_MAGIC_GLOBALS: &[&str] = &[
    "pytestmark",
    "pytest_plugins",
    "collect_ignore",
    "collect_ignore_glob",
];
const PYTEST_LIFECYCLE_METHODS: &[&str] = &[
    "setup_class",
    "teardown_class",
    "setup_method",
    "teardown_method",
    "setUp",
    "tearDown",
    "setUpClass",
    "tearDownClass",
    "asyncSetUp",
    "asyncTearDown",
];
const PYTEST_LIFECYCLE_FUNCS: &[&str] = &[
    "setup_module",
    "teardown_module",
    "setup_function",
    "teardown_function",
];

const NON_THIRD_PARTY_HOOK_BASES: &[&str] = &[
    "builtins.object",
    "builtins.dict",
    "builtins.list",
    "builtins.set",
    "builtins.tuple",
    "builtins.str",
    "builtins.int",
    "builtins.float",
    "builtins.bytes",
    "builtins.Exception",
    "builtins.BaseException",
    "typing.Generic",
    "typing.Protocol",
    "typing.NamedTuple",
    "typing.TypedDict",
    "typing_extensions.Generic",
    "typing_extensions.Protocol",
    "typing_extensions.NamedTuple",
    "typing_extensions.TypedDict",
    "enum.Enum",
    "enum.Flag",
    "enum.IntEnum",
    "enum.IntFlag",
    "enum.StrEnum",
    "pydantic.BaseModel",
    "pydantic.RootModel",
    "pydantic.main.BaseModel",
    "pydantic.root_model.RootModel",
    "pydantic_settings.BaseSettings",
    "pydantic_settings.main.BaseSettings",
    "sqlalchemy.ext.declarative.declarative_base",
    "sqlalchemy.orm.DeclarativeBase",
    "sqlalchemy.orm.DeclarativeBaseNoMeta",
    "sqlalchemy.orm.MappedAsDataclass",
    "sqlalchemy.orm.declarative_base",
];

#[derive(Clone, Copy, Debug)]
struct NodeMeta {
    source_idx: usize,
    /// `None` for the synthetic `MODULE_INIT` node, `Some(idx)` into `summary.defs`.
    def_idx: Option<usize>,
}

type FieldCache = HashMap<usize, std::rc::Rc<Vec<(String, Vec<usize>)>>>;
type InitFieldMap = HashMap<String, (Vec<Box<str>>, Vec<Box<str>>)>;

#[derive(Default)]
struct ClassInfo {
    source_idx: usize,
    workspace_bases: Vec<usize>,
    is_protocol: bool,
    is_pydantic: bool,
    is_orm: bool,
    is_dataclass: bool,
    is_named_tuple: bool,
    is_enum: bool,
    is_typed_dict: bool,
    is_exception: bool,
    has_third_party_base: bool,
    /// Direct member name -> member `NodeId`s (Method, Property, Field).
    members: HashMap<String, Vec<usize>>,
    /// Instance attributes initialized in `__init__`: attr -> `(direct_types, elem_types)`.
    init_fields: InitFieldMap,
    /// Direct non-dunder method & property names (used for Protocol structural conformance).
    method_names: HashSet<String>,
    /// All non-dunder method & property names including workspace bases.
    all_method_names: HashSet<String>,
    /// Required members if this class is a Protocol (transitively including base Protocols).
    protocol_members: HashSet<String>,
    /// All member names (methods + properties + fields) including workspace bases.
    all_member_names: HashSet<String>,
}

fn is_dunder(name: &str) -> bool {
    name.len() >= 4 && name.starts_with("__") && name.ends_with("__")
}

fn is_test_source(s: &Source) -> bool {
    s.layer() == "test"
}

fn is_pytest_test_file(s: &Source) -> bool {
    if !is_test_source(s) {
        return false;
    }
    let Some(name) = s.path.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    name == "conftest.py"
        || name == "__main__.py"
        || name.starts_with("test_")
        || name.ends_with("_test.py")
}

fn is_migration_file(s: &Source) -> bool {
    let p = s.filename.as_str();
    p.starts_with("migrations/") || p.contains("/migrations/")
}

fn is_script_or_example(s: &Source) -> bool {
    let p = s.filename.as_str();
    p.starts_with("scripts/")
        || p.contains("/scripts/")
        || p.starts_with("examples/")
        || p.contains("/examples/")
}

fn is_executable_boundary(s: &Source, summary: &DeadCodeSummary) -> bool {
    if s.layer() != "boundary" {
        return false;
    }
    if summary.has_main_guard || is_script_or_example(s) {
        return true;
    }
    s.path
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| SERVER_ENTRY_BASENAMES.contains(&n))
}

fn is_library_root_init(s: &Source, w: &Workspace) -> bool {
    if !s.is_marker_file {
        return false;
    }
    let kind = w.packages[s.owner].kind.as_str();
    if !matches!(kind, "library" | "client") {
        return false;
    }
    s.module
        .as_deref()
        .is_some_and(|m| !m.is_empty() && !m.contains('.'))
}

fn is_library_boundary_module(s: &Source, w: &Workspace) -> bool {
    let pkg = &w.packages[s.owner];
    matches!(pkg.kind.as_str(), "library" | "client")
        && pkg.layout == "boundary"
        && !is_test_source(s)
}

fn summary_of(s: &Source) -> Option<&DeadCodeSummary> {
    s.dead_code.as_deref()
}

/// Build unified module lookup covering both `src/` modules and package-root-relative
/// modules (`tests.helpers.spend`, `scripts.ability_evals.fixtures`, etc.).
fn build_module_lookup(w: &Workspace) -> (HashMap<String, usize>, Vec<Option<String>>) {
    let mut map: HashMap<String, usize> = HashMap::with_capacity(w.sources.len());
    let mut names: Vec<Option<String>> = Vec::with_capacity(w.sources.len());
    for (idx, src) in w.sources.iter().enumerate() {
        if let Some(m) = &src.module {
            map.insert(m.clone(), idx);
            names.push(Some(m.clone()));
            continue;
        }
        let pkg_root = &w.packages[src.owner].root;
        let derived = src.path.strip_prefix(pkg_root).ok().map(|p| {
            let mut s = p
                .with_extension("")
                .to_string_lossy()
                .replace(std::path::MAIN_SEPARATOR, ".");
            if s == "__init__" {
                s.clear();
            } else if s.ends_with(".__init__") {
                s.truncate(s.len() - 9);
            }
            s
        });
        if let Some(m) = derived.filter(|m| !m.is_empty()) {
            map.entry(m.clone()).or_insert(idx);
            // Also index without leading `scripts.` or `tests.` if tests add `tests/` to sys.path.
            if let Some(rest) = m.strip_prefix("tests.") {
                map.entry(rest.to_owned()).or_insert(idx);
            }
            if let Some(rest) = m.strip_prefix("scripts.") {
                map.entry(rest.to_owned()).or_insert(idx);
            }
            names.push(Some(m));
        } else {
            names.push(None);
        }
    }
    (map, names)
}

pub fn check(w: &Workspace) -> (Vec<Finding>, Vec<Finding>) {
    let _span = crate::profile::span("dead_code_cross_file");
    if !w.dead_code {
        return (Vec::new(), Vec::new());
    }

    let manifest_name = w
        .manifest
        .as_ref()
        .map_or("leesh.toml".to_owned(), |p| relative_name(p, &w.root));
    let mut manifest_problems: Vec<Finding> = Vec::new();
    let (mod_lookup, source_mod_names) = build_module_lookup(w);

    // 1. Allocate NodeIds for every MODULE_INIT and every DeadDef across all sources.
    let mut nodes: Vec<NodeMeta> = Vec::new();
    let mut mod_init_node: Vec<usize> = vec![usize::MAX; w.sources.len()];
    let mut local_to_node: Vec<HashMap<u32, usize>> = Vec::with_capacity(w.sources.len());
    let mut top_defs: HashMap<(usize, String), Vec<usize>> = HashMap::new();
    let mut class_nodes: Vec<usize> = Vec::new();

    for (src_idx, src) in w.sources.iter().enumerate() {
        let mut lmap = HashMap::new();
        let init_id = nodes.len();
        nodes.push(NodeMeta {
            source_idx: src_idx,
            def_idx: None,
        });
        mod_init_node[src_idx] = init_id;
        lmap.insert(0, init_id);

        if let Some(sum) = summary_of(src) {
            for (d_idx, def) in sum.defs.iter().enumerate() {
                let nid = nodes.len();
                nodes.push(NodeMeta {
                    source_idx: src_idx,
                    def_idx: Some(d_idx),
                });
                lmap.insert(def.local_id, nid);
                if def.parent_id == 0 {
                    top_defs
                        .entry((src_idx, def.name.to_string()))
                        .or_default()
                        .push(nid);
                }
                if def.kind == DeadDefKind::Class {
                    class_nodes.push(nid);
                }
            }
        }
        local_to_node.push(lmap);
    }

    let get_def = |nid: usize| -> Option<&DeadDef> {
        let meta = nodes[nid];
        let d_idx = meta.def_idx?;
        summary_of(&w.sources[meta.source_idx]).map(|s| &s.defs[d_idx])
    };

    let resolve_symbol = |from_src: usize, target: &str| -> Vec<usize> {
        let mut out = Vec::new();
        let mut seen: HashSet<(usize, String)> = HashSet::new();
        resolve_symbol_rec(
            w,
            &mod_lookup,
            &mod_init_node,
            &top_defs,
            from_src,
            target,
            &mut seen,
            &mut out,
        );
        out
    };

    // 2. Build ClassInfo table, members, init_fields, workspace inheritance, and transitive class roles.
    let mut classes: HashMap<usize, ClassInfo> = HashMap::with_capacity(class_nodes.len());
    for &cid in &class_nodes {
        let meta = nodes[cid];
        let def = get_def(cid).unwrap();
        let mut info = ClassInfo {
            source_idx: meta.source_idx,
            is_protocol: (def.flags & def_flags::IS_PROTOCOL) != 0,
            is_pydantic: (def.flags & def_flags::IS_PYDANTIC) != 0,
            is_orm: (def.flags & def_flags::IS_ORM) != 0,
            is_dataclass: (def.flags & def_flags::IS_DATACLASS) != 0,
            is_named_tuple: (def.flags & def_flags::IS_NAMED_TUPLE) != 0,
            is_enum: (def.flags & def_flags::IS_ENUM) != 0,
            is_typed_dict: (def.flags & def_flags::IS_TYPED_DICT) != 0,
            is_exception: (def.flags & def_flags::IS_EXCEPTION) != 0,
            ..Default::default()
        };
        for base in &def.bases {
            let resolved = resolve_symbol(meta.source_idx, base);
            let mut matched_ws_class = false;
            for tid in resolved {
                if get_def(tid).is_some_and(|d| d.kind == DeadDefKind::Class) && tid != cid {
                    info.workspace_bases.push(tid);
                    matched_ws_class = true;
                }
            }
            if !matched_ws_class
                && !base.starts_with('@')
                && !NON_THIRD_PARTY_HOOK_BASES.contains(&&**base)
                && !base.starts_with("builtins.")
                && !base.ends_with("Error")
                && !base.ends_with("Exception")
            {
                info.has_third_party_base = true;
            }
        }
        classes.insert(cid, info);
    }

    // Populate direct class members and `__init__` instance attribute types.
    for (src_idx, src) in w.sources.iter().enumerate() {
        let Some(sum) = summary_of(src) else {
            continue;
        };
        for ifield in &sum.init_fields {
            if let Some(&cls_nid) = local_to_node[src_idx].get(&ifield.class_local_id)
                && let Some(cinfo) = classes.get_mut(&cls_nid)
            {
                let entry = cinfo
                    .init_fields
                    .entry(ifield.attr.to_string())
                    .or_default();
                entry.0.extend(ifield.direct_types.iter().cloned());
                entry.1.extend(ifield.elem_types.iter().cloned());
                cinfo.all_member_names.insert(ifield.attr.to_string());
            }
        }
    }
    for (nid, meta) in nodes.iter().enumerate() {
        let Some(d_idx) = meta.def_idx else {
            continue;
        };
        let def = &summary_of(&w.sources[meta.source_idx]).unwrap().defs[d_idx];
        if matches!(
            def.kind,
            DeadDefKind::Method | DeadDefKind::Property | DeadDefKind::Field
        ) && let Some(&parent_nid) = local_to_node[meta.source_idx].get(&def.parent_id)
            && let Some(cinfo) = classes.get_mut(&parent_nid)
        {
            cinfo
                .members
                .entry(def.name.to_string())
                .or_default()
                .push(nid);
            cinfo.all_member_names.insert(def.name.to_string());
            if matches!(def.kind, DeadDefKind::Method | DeadDefKind::Property)
                && !is_dunder(&def.name)
            {
                cinfo.method_names.insert(def.name.to_string());
                cinfo.all_method_names.insert(def.name.to_string());
                if cinfo.is_protocol {
                    cinfo.protocol_members.insert(def.name.to_string());
                }
            }
        }
    }

    // Transitive propagation of class roles, member sets, and Protocol members.
    let mut changed = true;
    while changed {
        changed = false;
        for &cid in &class_nodes {
            let bases = classes[&cid].workspace_bases.clone();
            for bid in bases {
                let Some(base_info) = classes.get(&bid) else {
                    continue;
                };
                let b_pyd = base_info.is_pydantic;
                let b_orm = base_info.is_orm;
                let b_enum = base_info.is_enum;
                let b_exc = base_info.is_exception;
                let b_td = base_info.is_typed_dict;
                let b_3p = base_info.has_third_party_base;
                let b_methods: Vec<String> = base_info.all_method_names.iter().cloned().collect();
                let b_members: Vec<String> = base_info.all_member_names.iter().cloned().collect();
                let b_pmems: Vec<String> = base_info.protocol_members.iter().cloned().collect();

                let cinfo = classes.get_mut(&cid).unwrap();
                if b_pyd && !cinfo.is_pydantic {
                    cinfo.is_pydantic = true;
                    changed = true;
                }
                if b_orm && !cinfo.is_orm {
                    cinfo.is_orm = true;
                    changed = true;
                }
                if b_enum && !cinfo.is_enum {
                    cinfo.is_enum = true;
                    changed = true;
                }
                if b_exc && !cinfo.is_exception {
                    cinfo.is_exception = true;
                    changed = true;
                }
                if b_td && !cinfo.is_typed_dict {
                    cinfo.is_typed_dict = true;
                    changed = true;
                }
                if b_3p && !cinfo.has_third_party_base {
                    cinfo.has_third_party_base = true;
                    changed = true;
                }
                for m in b_methods {
                    if cinfo.all_method_names.insert(m) {
                        changed = true;
                    }
                }
                for m in b_members {
                    if cinfo.all_member_names.insert(m) {
                        changed = true;
                    }
                }
                if cinfo.is_protocol {
                    for m in b_pmems {
                        if cinfo.protocol_members.insert(m) {
                            changed = true;
                        }
                    }
                    let own: Vec<String> = cinfo.method_names.iter().cloned().collect();
                    for m in own {
                        if cinfo.protocol_members.insert(m) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    let mut subclasses_of: HashMap<usize, Vec<usize>> = HashMap::new();
    for (&cid, info) in &classes {
        for &bid in &info.workspace_bases {
            subclasses_of.entry(bid).or_default().push(cid);
        }
    }

    let resolve_type_to_classes = |from_src: usize, raw: &str| -> Vec<usize> {
        let mut out = Vec::new();
        let mut visited: HashSet<(usize, String)> = HashSet::new();
        resolve_type_rec(
            w,
            &mod_lookup,
            &nodes,
            &mod_init_node,
            &top_defs,
            &classes,
            from_src,
            raw,
            0,
            &mut visited,
            &mut out,
        );
        out
    };

    // 3. Build directed edges & collect callback escapes, serialization escapes, and Protocol wiring.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    let mut value_escaped_defs: HashSet<usize> = HashSet::new();
    let mut escaped_classes: HashSet<usize> = HashSet::new();
    let mut casts = Vec::new();
    let mut calls: HashMap<usize, Vec<Option<&crate::model::CallShape>>> = HashMap::new();
    let mut wired_protocols: HashMap<usize, HashSet<usize>> = HashMap::new();
    let mut owner_unknown_attrs: HashMap<usize, Vec<String>> = HashMap::new();
    // Workspace classes each source refers to by name (imports, annotations, calls).
    let mut src_class_refs: Vec<HashSet<usize>> = vec![HashSet::new(); w.sources.len()];

    for (&cid, cinfo) in &classes {
        for &bid in &cinfo.workspace_bases {
            adj[cid].push(bid);
            link_target_module(
                w,
                &mod_lookup,
                &source_mod_names,
                &nodes,
                &mod_init_node,
                cid,
                bid,
                &mut adj,
            );
        }
    }

    for (src_idx, src) in w.sources.iter().enumerate() {
        let Some(sum) = summary_of(src) else {
            continue;
        };
        let init_nid = mod_init_node[src_idx];

        // Module imports execute imported modules (and ancestor __init__.py markers).
        for stmt in &src.all_imports {
            if !stmt.is_from {
                for name in &stmt.names {
                    link_module_and_ancestors(
                        w,
                        &mod_lookup,
                        &mod_init_node,
                        init_nid,
                        name,
                        &mut adj,
                    );
                }
            } else if let Some(base) = stmt.resolved_module.as_deref() {
                link_module_and_ancestors(w, &mod_lookup, &mod_init_node, init_nid, base, &mut adj);
                for sym in &stmt.names {
                    if &**sym != "*" {
                        let qualified = format!("{base}.{sym}");
                        if mod_lookup.contains_key(&qualified) {
                            link_module_and_ancestors(
                                w,
                                &mod_lookup,
                                &mod_init_node,
                                init_nid,
                                &qualified,
                                &mut adj,
                            );
                        }
                    }
                }
            } else if let Some(raw_mod) = stmt.raw_module.as_deref() {
                // Non-src relative/local import fallback (e.g., inside tests/ or scripts/).
                link_module_and_ancestors(
                    w,
                    &mod_lookup,
                    &mod_init_node,
                    init_nid,
                    raw_mod,
                    &mut adj,
                );
                for sym in &stmt.names {
                    if &**sym != "*" {
                        let qualified = format!("{raw_mod}.{sym}");
                        if mod_lookup.contains_key(&qualified) {
                            link_module_and_ancestors(
                                w,
                                &mod_lookup,
                                &mod_init_node,
                                init_nid,
                                &qualified,
                                &mut adj,
                            );
                        }
                    }
                }
            }
        }

        // A module that reads its own namespace may use every name it imports.
        if sum.reads_module_namespace {
            for imp in &src.top_imports {
                let target = match imp.member.as_deref() {
                    Some(member) if imp.is_from => format!("{}.{member}", imp.module),
                    _ => imp.module.to_string(),
                };
                for tid in resolve_symbol(src_idx, &target) {
                    adj[init_nid].push(tid);
                }
            }
        }

        let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
        for def in &sum.defs {
            if def.parent_id == 0 {
                let nid = local_to_node[src_idx][&def.local_id];
                by_name.entry(&def.name).or_default().push(nid);

                // Mapped classes and metadata-registered tables/sequences define the schema
                // (`Base.metadata`), which migrations and `create_all` read.
                let in_metadata = (def.flags & def_flags::IN_ORM_METADATA) != 0
                    || (def.kind == DeadDefKind::Class
                        && classes.get(&nid).is_some_and(|c| c.is_orm));
                if (def.flags & def_flags::HAS_REG_DECORATOR) != 0
                    || sum.reads_module_namespace
                    || in_metadata
                {
                    adj[init_nid].push(nid);
                }
                if def.kind == DeadDefKind::Reexport
                    && let Some(target) = def.reexport_target.as_deref()
                {
                    for tid in resolve_symbol(src_idx, target) {
                        adj[nid].push(tid);
                        link_target_module(
                            w,
                            &mod_lookup,
                            &source_mod_names,
                            &nodes,
                            &mod_init_node,
                            nid,
                            tid,
                            &mut adj,
                        );
                    }
                }
            } else {
                let nid = local_to_node[src_idx][&def.local_id];
                let parent_nid = local_to_node[src_idx][&def.parent_id];
                if let Some(cinfo) = classes.get(&parent_nid) {
                    let keep_with_class = is_dunder(&def.name)
                        || (def.flags & def_flags::HAS_REG_DECORATOR) != 0
                        || (def.flags & def_flags::IS_PYDANTIC_HOOK) != 0
                        || (def.flags & def_flags::IS_ORM_HOOK) != 0
                        || (cinfo.is_pydantic && def.kind == DeadDefKind::Field)
                        || (cinfo.is_orm && def.kind == DeadDefKind::Field)
                        || (cinfo.is_typed_dict && def.kind == DeadDefKind::Field)
                        || (cinfo.is_enum && def.kind == DeadDefKind::Field)
                        || (cinfo.has_third_party_base
                            && matches!(def.kind, DeadDefKind::Method | DeadDefKind::Property)
                            && !def.name.starts_with('_'))
                        // `@override` of a method no workspace base defines overrides a
                        // third-party hook (even a private or classmethod one), which that
                        // library calls.
                        || ((def.flags & def_flags::IS_OVERRIDE) != 0
                            && cinfo.workspace_bases.iter().all(|&bid| {
                                lookup_class_member(&classes, bid, &def.name).is_empty()
                            }));
                    if keep_with_class {
                        adj[parent_nid].push(nid);
                    }
                }
            }
        }
        for group in by_name.values() {
            if group.len() > 1 {
                for &a in group {
                    for &b in group {
                        if a != b {
                            adj[a].push(b);
                        }
                    }
                }
            }
        }

        for r in &sum.refs {
            let owner_nid = local_to_node[src_idx][&r.owner_id];
            let targets = resolve_symbol(src_idx, &r.target);
            for tid in targets {
                if classes.contains_key(&tid) {
                    src_class_refs[src_idx].insert(tid);
                }
                if tid != owner_nid {
                    adj[owner_nid].push(tid);
                    link_target_module(
                        w,
                        &mod_lookup,
                        &source_mod_names,
                        &nodes,
                        &mod_init_node,
                        owner_nid,
                        tid,
                        &mut adj,
                    );
                }
                if r.as_value {
                    value_escaped_defs.insert(tid);
                }
            }
            if !r.target.starts_with('@')
                && let Some((cls_path, member)) = r.target.rsplit_once('.')
            {
                for cid in resolve_symbol(src_idx, cls_path) {
                    if classes.contains_key(&cid) {
                        adj[owner_nid].push(cid);
                        link_class_member(&classes, owner_nid, cid, member, &mut adj);
                        if r.as_value {
                            for mid in lookup_class_member(&classes, cid, member) {
                                value_escaped_defs.insert(mid);
                            }
                        }
                    }
                }
            }
        }

        for ar in &sum.attr_reads {
            let owner_nid = local_to_node[src_idx][&ar.owner_id];
            if ar.receiver_types.is_empty() {
                owner_unknown_attrs
                    .entry(owner_nid)
                    .or_default()
                    .push(ar.attr.to_string());
                continue;
            }
            let mut matched_any_class = false;
            for raw_ty in &ar.receiver_types {
                let cids = resolve_type_to_classes(src_idx, raw_ty);
                for cid in cids {
                    matched_any_class = true;
                    if ar.is_super {
                        if let Some(cinfo) = classes.get(&cid) {
                            for &bid in &cinfo.workspace_bases {
                                link_class_member(&classes, owner_nid, bid, &ar.attr, &mut adj);
                            }
                        }
                    } else {
                        for mid in lookup_class_member(&classes, cid, &ar.attr) {
                            if mid != owner_nid {
                                adj[owner_nid].push(mid);
                            }
                            if get_def(mid).is_some_and(|d| d.kind == DeadDefKind::Method) {
                                calls.entry(mid).or_default().push(ar.call.as_deref());
                            }
                        }
                    }
                }
            }
            if !matched_any_class {
                owner_unknown_attrs
                    .entry(owner_nid)
                    .or_default()
                    .push(ar.attr.to_string());
            }
        }

        for raw_ty in &sum.any_casts {
            for cid in resolve_type_to_classes(src_idx, raw_ty) {
                if let Some(cinfo) = classes.get(&cid) {
                    for mids in cinfo.members.values() {
                        adj[cid].extend(mids.iter().copied());
                    }
                }
            }
        }

        for raw_ty in &sum.escaped_types {
            for cid in resolve_type_to_classes(src_idx, raw_ty) {
                escaped_classes.insert(cid);
            }
        }

        for tf in &sum.type_flows {
            let from_cids = resolve_type_to_classes(src_idx, &tf.from_type);
            if from_cids.is_empty() {
                continue;
            }
            if let Some(target) = tf.to_type.strip_prefix("cast:") {
                let owner = local_to_node[src_idx][&tf.owner_id];
                for expected in resolve_type_to_classes(src_idx, target) {
                    for &actual in &from_cids {
                        if expected != actual {
                            casts.push((owner, expected, actual));
                        }
                    }
                }
                continue;
            }
            let to_cids: Vec<usize> = if let Some(rest) = tf.to_type.strip_prefix("param:") {
                if let Some((callee_raw, pos_str)) = rest.rsplit_once('#')
                    && let Ok(pos) = pos_str.parse::<usize>()
                {
                    resolve_callee_param_classes(
                        w,
                        &mod_lookup,
                        &nodes,
                        &mod_init_node,
                        &top_defs,
                        &classes,
                        src_idx,
                        callee_raw,
                        Some(pos),
                        None,
                    )
                } else {
                    Vec::new()
                }
            } else if let Some(rest) = tf.to_type.strip_prefix("kwparam:") {
                if let Some((callee_raw, kw_name)) = rest.rsplit_once('.') {
                    resolve_callee_param_classes(
                        w,
                        &mod_lookup,
                        &nodes,
                        &mod_init_node,
                        &top_defs,
                        &classes,
                        src_idx,
                        callee_raw,
                        None,
                        Some(kw_name),
                    )
                } else {
                    Vec::new()
                }
            } else {
                resolve_type_to_classes(src_idx, &tf.to_type)
            };
            // A value of class F flowing where T is expected: F's members stand in for T's,
            // whether T is a Protocol or a concrete class (duck-typed fakes and adapters).
            for &tcid in &to_cids {
                if classes.contains_key(&tcid) {
                    for &fcid in &from_cids {
                        if fcid != tcid && classes.contains_key(&fcid) {
                            wired_protocols.entry(tcid).or_default().insert(fcid);
                        }
                    }
                }
            }
        }
    }

    // `Model.model_validate(obj, from_attributes=True)` reads, by name, every field of `Model`
    // and of the models nested in it on `obj` (whose type is often unknown here): record those
    // names as attribute reads of unknown receiver type in the calling definition.
    let from_attributes_class = |cid: usize| -> bool {
        let mut stack = vec![cid];
        let mut seen = HashSet::new();
        while let Some(c) = stack.pop() {
            if !seen.insert(c) {
                continue;
            }
            if get_def(c).is_some_and(|d| (d.flags & def_flags::FROM_ATTRIBUTES) != 0) {
                return true;
            }
            if let Some(info) = classes.get(&c) {
                stack.extend(&info.workspace_bases);
            }
        }
        false
    };
    // Model field `(name, nested model classes)` pairs, own and inherited.
    let model_fields_cache: std::cell::RefCell<FieldCache> = Default::default();
    let model_fields = |cid: usize| -> std::rc::Rc<Vec<(String, Vec<usize>)>> {
        if let Some(hit) = model_fields_cache.borrow().get(&cid) {
            return hit.clone();
        }
        let mut out = Vec::new();
        let mut hierarchy = vec![cid];
        let mut seen = HashSet::new();
        while let Some(c) = hierarchy.pop() {
            if !seen.insert(c) {
                continue;
            }
            let Some(info) = classes.get(&c) else {
                continue;
            };
            hierarchy.extend(&info.workspace_bases);
            for mids in info.members.values() {
                for &mid in mids {
                    let Some(def) = get_def(mid).filter(|d| d.kind == DeadDefKind::Field) else {
                        continue;
                    };
                    let nested: Vec<usize> = def
                        .value_types
                        .iter()
                        .chain(&def.elem_types)
                        .flat_map(|t| resolve_type_to_classes(info.source_idx, t))
                        .filter(|n| classes.get(n).is_some_and(|ci| ci.is_pydantic))
                        .collect();
                    let mut nested = nested;
                    nested.sort_unstable();
                    nested.dedup();
                    out.push((def.name.to_string(), nested));
                }
            }
        }
        let out = std::rc::Rc::new(out);
        model_fields_cache.borrow_mut().insert(cid, out.clone());
        out
    };
    // Classes a source member's value may have (field annotation, property/method return).
    let member_value_classes = |cid: usize, name: &str| -> Vec<usize> {
        let mut out = Vec::new();
        for mid in lookup_class_member(&classes, cid, name) {
            if let Some(def) = get_def(mid) {
                let src = nodes[mid].source_idx;
                for t in def
                    .value_types
                    .iter()
                    .chain(&def.elem_types)
                    .chain(&def.return_types)
                {
                    out.extend(resolve_type_to_classes(src, t));
                }
            }
        }
        for (fsrc, t, _) in lookup_init_field_types(&classes, cid, name) {
            out.extend(resolve_type_to_classes(fsrc, &t));
        }
        out
    };
    // Index each pair once, including recursive types. A nested substitution
    // becomes active only when the corresponding field or method is used.
    let mut cast_members = HashMap::new();
    let mut work: Vec<_> = casts
        .iter()
        .map(|&(_, expected, actual)| (expected, actual))
        .collect();
    while let Some(pair @ (expected, actual)) = work.pop() {
        if cast_members.contains_key(&pair) {
            continue;
        }
        let (Some(interface), Some(value)) = (classes.get(&expected), classes.get(&actual)) else {
            continue;
        };
        let mut members = Vec::new();
        for name in interface
            .all_member_names
            .intersection(&value.all_member_names)
        {
            for member in lookup_class_member(&classes, expected, name) {
                let mut nested = Vec::new();
                let actual_values = member_value_classes(actual, name);
                for inner in member_value_classes(expected, name) {
                    for &concrete in &actual_values {
                        if inner != concrete {
                            nested.push((inner, concrete));
                        }
                    }
                }
                work.extend(nested.iter().copied());
                // A cast cannot make an impossible Python call bind. Keep an
                // implementation if any observed use could dispatch to it.
                let mut implementations = lookup_class_member(&classes, actual, name);
                if let Some(uses) = calls.get(&member) {
                    implementations.retain(|&mid| {
                        let Some(def) = get_def(mid) else { return true };
                        let Some(shape) = summary_of(&w.sources[nodes[mid].source_idx])
                            .and_then(|sum| sum.method_shapes.get(&def.local_id))
                        else {
                            return true;
                        };
                        uses.iter().any(|call| {
                            call.is_none_or(|args| shape.accepts(&def.param_types, args))
                        })
                    });
                }
                members.push(CastMember {
                    member,
                    implementations,
                    nested,
                });
            }
        }
        cast_members.insert(pair, members);
    }
    for (src_idx, src) in w.sources.iter().enumerate() {
        let Some(sum) = summary_of(src) else {
            continue;
        };
        for rr in &sum.reflective_reads {
            let owner_nid = local_to_node[src_idx][&rr.owner_id];
            let source_cids: Vec<usize> = rr
                .source_types
                .iter()
                .flat_map(|t| resolve_type_to_classes(src_idx, t))
                .collect();
            // Work list of (model class, classes of the value it is built from; empty = unknown).
            let models: Vec<usize> = rr
                .model_types
                .iter()
                .flat_map(|t| resolve_type_to_classes(src_idx, t))
                .collect();
            if !models
                .iter()
                .any(|c| classes.get(c).is_some_and(|ci| ci.is_pydantic))
            {
                // Not a workspace Pydantic model: any field of the source may be read.
                escaped_classes.extend(source_cids.iter().copied());
            }
            let mut work: Vec<(usize, Vec<usize>)> = models
                .into_iter()
                .filter(|&c| {
                    classes.get(&c).is_some_and(|ci| ci.is_pydantic)
                        && (rr.explicit || from_attributes_class(c))
                })
                .map(|c| (c, source_cids.clone()))
                .collect();
            // Fixpoint over (model, source classes): a model is re-processed only for source
            // classes it has not seen, so recursive models terminate.
            let mut seen_sources: HashMap<usize, HashSet<usize>> = HashMap::new();
            let mut unknown_models: HashSet<usize> = HashSet::new();
            let mut by_name: Vec<String> = Vec::new();
            while let Some((model, sources)) = work.pop() {
                let fresh: Vec<usize> = if sources.is_empty() {
                    if !unknown_models.insert(model) {
                        continue;
                    }
                    Vec::new()
                } else {
                    let seen = seen_sources.entry(model).or_default();
                    let fresh: Vec<usize> =
                        sources.into_iter().filter(|&c| seen.insert(c)).collect();
                    if fresh.is_empty() {
                        continue;
                    }
                    fresh
                };
                for (name, nested) in model_fields(model).iter() {
                    if fresh.is_empty() {
                        by_name.push(name.clone());
                        for &n in nested {
                            work.push((n, Vec::new()));
                        }
                        continue;
                    }
                    let mut next_sources = Vec::new();
                    for &sc in &fresh {
                        link_class_member(&classes, owner_nid, sc, name, &mut adj);
                        if !nested.is_empty() {
                            next_sources.extend(member_value_classes(sc, name));
                        }
                    }
                    next_sources.sort_unstable();
                    next_sources.dedup();
                    for &n in nested {
                        work.push((n, next_sources.clone()));
                    }
                }
            }
            if !by_name.is_empty() {
                owner_unknown_attrs
                    .entry(owner_nid)
                    .or_default()
                    .extend(by_name);
            }
        }
    }

    // `[dead_code].serialized`: classes (or every class of the modules) that are serialized or
    // public contracts, so their fields escape.
    for spec in &w.dead_code_serialized {
        let matched =
            resolve_entrypoint_spec(w, &mod_lookup, &mod_init_node, &top_defs, &classes, spec);
        if matched.is_empty() {
            manifest_problems.push(finding_at(
                &manifest_name,
                1,
                0,
                "LIT003",
                format!("dead_code.serialized matches no workspace class or module: {spec}"),
                None,
            ));
        }
        for nid in matched {
            if classes.contains_key(&nid) {
                escaped_classes.insert(nid);
            } else if get_def(nid).is_none() && !spec.contains(':') {
                let src = nodes[nid].source_idx;
                for (&cid, info) in &classes {
                    if info.source_idx == src {
                        escaped_classes.insert(cid);
                    }
                }
            }
        }
    }

    // Transitive serialization escape: any dataclass nested inside a Pydantic model or
    // an already-escaped dataclass (returned from boundary/router/workflow or serialized)
    // also escapes to serialization!
    {
        let mut escape_queue: VecDeque<usize> = VecDeque::new();
        for (&cid, cinfo) in &classes {
            if cinfo.is_pydantic || escaped_classes.contains(&cid) {
                escape_queue.push_back(cid);
            }
        }
        let mut expanded: HashSet<usize> = HashSet::new();
        while let Some(cid) = escape_queue.pop_front() {
            if !expanded.insert(cid) {
                continue;
            }
            let Some(cinfo) = classes.get(&cid) else {
                continue;
            };
            for &bid in &cinfo.workspace_bases {
                escaped_classes.insert(bid);
                if !expanded.contains(&bid) {
                    escape_queue.push_back(bid);
                }
            }
            let c_src = cinfo.source_idx;
            for mids in cinfo.members.values() {
                for &mid in mids {
                    let Some(def) = get_def(mid) else {
                        continue;
                    };
                    if def.kind != DeadDefKind::Field {
                        continue;
                    }
                    for raw_t in def.value_types.iter().chain(&def.elem_types) {
                        for nested_cid in resolve_type_to_classes(c_src, raw_t) {
                            if escaped_classes.insert(nested_cid) {
                                escape_queue.push_back(nested_cid);
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. Compute Production Roots and Test Roots (plus validate `[dead_code]` manifest specs).
    let mut prod_roots: Vec<usize> = Vec::new();
    let mut test_roots: Vec<usize> = Vec::new();
    let mut keep_nodes: HashSet<usize> = HashSet::new();

    // Collect pytest plugin module indices from `pytest.ini` / `pyproject.toml` and `conftest.py`.
    let mut pytest_plugin_srcs: HashSet<usize> = HashSet::new();
    for plugin in &w.pytest_plugins {
        if let Some(&idx) = mod_lookup.get(plugin) {
            pytest_plugin_srcs.insert(idx);
        }
    }
    for src in &w.sources {
        if let Some(sum) = summary_of(src) {
            for plugin in &sum.pytest_plugins {
                if let Some(&idx) = mod_lookup.get(&**plugin) {
                    pytest_plugin_srcs.insert(idx);
                }
            }
        }
    }

    let generated: Vec<bool> = w
        .sources
        .iter()
        .map(|src| {
            summary_of(src).is_some_and(|s| s.is_generated)
                || w.dead_code_generated
                    .iter()
                    .any(|g| crate::workspace::matches_glob(&src.filename, g))
        })
        .collect();

    for (src_idx, src) in w.sources.iter().enumerate() {
        let Some(sum) = summary_of(src) else {
            continue;
        };
        let init_nid = mod_init_node[src_idx];

        // Generated modules are regenerated, not edited: everything they define is a root, so
        // what they use stays live and nothing inside them is reported.
        if generated[src_idx] && !is_test_source(src) {
            prod_roots.push(init_nid);
            for def in &sum.defs {
                if def.kind != DeadDefKind::Param {
                    prod_roots.push(local_to_node[src_idx][&def.local_id]);
                }
            }
            continue;
        }

        if is_test_source(src) {
            let is_plugin = pytest_plugin_srcs.contains(&src_idx);
            if is_pytest_test_file(src) || is_plugin || sum.has_main_guard {
                test_roots.push(init_nid);
                for def in &sum.defs {
                    let nid = local_to_node[src_idx][&def.local_id];
                    let is_root = match def.kind {
                        DeadDefKind::Function if def.parent_id == 0 => {
                            def.name.starts_with("test_")
                                || PYTEST_LIFECYCLE_FUNCS.contains(&&*def.name)
                                || (def.flags & def_flags::IS_PYTEST_FIXTURE) != 0
                                || ((sum.is_conftest || is_plugin)
                                    && def.name.starts_with(PYTEST_HOOK_PREFIX))
                        }
                        DeadDefKind::Variable if def.parent_id == 0 => {
                            // Pytest reads module globals and discovers fixtures by object,
                            // including imported fixtures assigned to a local name.
                            PYTEST_MAGIC_GLOBALS.contains(&&*def.name)
                                || ((def.flags & def_flags::IS_NAME_ALIAS) != 0
                                    && adj[nid].iter().any(|&target| {
                                        get_def(target).is_some_and(|d| {
                                            d.flags & def_flags::IS_PYTEST_FIXTURE != 0
                                        })
                                    }))
                        }
                        DeadDefKind::Class if def.parent_id == 0 => def.name.starts_with("Test"),
                        DeadDefKind::Method => {
                            let parent_nid = local_to_node[src_idx][&def.parent_id];
                            let parent_is_test_cls =
                                get_def(parent_nid).is_some_and(|d| d.name.starts_with("Test"));
                            parent_is_test_cls
                                && (def.name.starts_with("test_")
                                    || PYTEST_LIFECYCLE_METHODS.contains(&&*def.name))
                        }
                        _ => false,
                    };
                    if is_root {
                        test_roots.push(nid);
                    }
                }
            }
            continue;
        }

        if is_migration_file(src) {
            prod_roots.push(init_nid);
            for def in &sum.defs {
                if def.parent_id == 0 {
                    prod_roots.push(local_to_node[src_idx][&def.local_id]);
                }
            }
        } else if is_library_root_init(src, w) || is_library_boundary_module(src, w) {
            prod_roots.push(init_nid);
            if let Some(exported) = &sum.static_all {
                for name in exported {
                    for &nid in top_defs
                        .get(&(src_idx, name.to_string()))
                        .into_iter()
                        .flatten()
                    {
                        prod_roots.push(nid);
                    }
                }
            } else {
                for def in &sum.defs {
                    if def.parent_id == 0 && !def.name.starts_with('_') {
                        prod_roots.push(local_to_node[src_idx][&def.local_id]);
                    }
                }
            }
        } else if is_executable_boundary(src, sum) {
            prod_roots.push(init_nid);
            if is_script_or_example(src) {
                for def in &sum.defs {
                    if def.parent_id == 0 && &*def.name == "main" {
                        prod_roots.push(local_to_node[src_idx][&def.local_id]);
                    }
                }
            }
        } else if src
            .path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n == "__main__.py")
        {
            prod_roots.push(init_nid);
        }
    }

    for ep in &w.pyproject_entrypoints {
        prod_roots.extend(resolve_entrypoint_spec(
            w,
            &mod_lookup,
            &mod_init_node,
            &top_defs,
            &classes,
            ep,
        ));
    }

    for ep in &w.dead_code_entrypoints {
        let matched =
            resolve_entrypoint_spec(w, &mod_lookup, &mod_init_node, &top_defs, &classes, ep);
        if matched.is_empty() {
            manifest_problems.push(finding_at(
                &manifest_name,
                1,
                0,
                "LIT003",
                format!("dead_code.entrypoints matches no workspace symbol or module: {ep}"),
                None,
            ));
        } else {
            prod_roots.extend(matched);
        }
    }

    // Dotted names and `module:attr` specs in text references (Makefiles, YAML, scripts outside
    // the workspace) are production roots when they name a workspace module or symbol.
    for path in &w.dead_code_text_refs.paths {
        let spec = if path.contains(':') {
            path.clone()
        } else {
            let parts: Vec<&str> = path.split('.').collect();
            let Some(split) = (1..=parts.len())
                .rev()
                .find(|&n| mod_lookup.contains_key(&parts[..n].join(".")))
            else {
                continue;
            };
            let module = parts[..split].join(".");
            match (parts.get(split), parts.get(split + 1)) {
                (Some(attr), Some(member)) => {
                    let member_spec = format!("{module}:{attr}.{member}");
                    let found = resolve_entrypoint_spec(
                        w,
                        &mod_lookup,
                        &mod_init_node,
                        &top_defs,
                        &classes,
                        &member_spec,
                    );
                    if !found.is_empty() {
                        prod_roots.extend(found);
                        continue;
                    }
                    format!("{module}:{attr}")
                }
                (Some(attr), None) => format!("{module}:{attr}"),
                _ => module,
            }
        };
        prod_roots.extend(resolve_entrypoint_spec(
            w,
            &mod_lookup,
            &mod_init_node,
            &top_defs,
            &classes,
            &spec,
        ));
    }

    for k in &w.dead_code_keep {
        for sym in &k.symbols {
            let matched =
                resolve_entrypoint_spec(w, &mod_lookup, &mod_init_node, &top_defs, &classes, sym);
            if matched.is_empty() {
                manifest_problems.push(finding_at(
                    &manifest_name,
                    1,
                    0,
                    "LIT003",
                    format!("dead_code.keep matches no workspace symbol or module: {sym}"),
                    None,
                ));
            } else {
                for nid in matched {
                    keep_nodes.insert(nid);
                    prod_roots.push(nid);
                }
            }
        }
    }

    // 5. Run Two-Pass Reachability with dynamic Protocol & Subclass dispatch fixed-point.
    let implementations = protocol_implementations(&classes, wired_protocols);
    let prod_reach = run_reachability(
        w,
        &nodes,
        &mod_init_node,
        &adj,
        &classes,
        &subclasses_of,
        &implementations,
        &casts,
        &cast_members,
        &owner_unknown_attrs,
        &src_class_refs,
        &prod_roots,
        true,
    );

    let mut all_roots = prod_roots.clone();
    all_roots.extend(&test_roots);
    let all_reach = run_reachability(
        w,
        &nodes,
        &mod_init_node,
        &adj,
        &classes,
        &subclasses_of,
        &implementations,
        &casts,
        &cast_members,
        &owner_unknown_attrs,
        &src_class_refs,
        &all_roots,
        false,
    );
    let prod_live = &prod_reach.live;
    let all_live = &all_reach.live;

    // Dead referrers of dead nodes, to name the dead code that still uses a finding.
    let mut dead_referrers: HashMap<usize, Vec<usize>> = HashMap::new();
    for (u, targets) in adj.iter().enumerate() {
        if prod_live[u] {
            continue;
        }
        for &v in targets {
            if v != u && !prod_live[v] {
                dead_referrers.entry(v).or_default().push(u);
            }
        }
    }
    let describe = |nid: usize| -> String {
        let src = &w.sources[nodes[nid].source_idx];
        match get_def(nid) {
            None => format!(
                "module '{}'",
                source_mod_names[nodes[nid].source_idx]
                    .as_deref()
                    .unwrap_or(&src.filename)
            ),
            Some(d) => {
                let parent = (d.parent_id != 0)
                    .then(|| local_to_node[nodes[nid].source_idx].get(&d.parent_id))
                    .flatten()
                    .and_then(|&p| get_def(p));
                match parent {
                    Some(p) => format!("'{}.{}' ({}:{})", p.name, d.name, src.filename, d.line),
                    None => format!("'{}' ({}:{})", d.name, src.filename, d.line),
                }
            }
        }
    };
    // Why a reported production definition is dead: the test code that reaches it, or the dead
    // code that still refers to it.
    let explain = |nid: usize| -> Option<String> {
        if all_live[nid] {
            let mut cur = nid;
            let mut by_name: Option<usize> = None;
            for _ in 0..512 {
                let (Pred::Node(p) | Pred::ByName(p)) = all_reach.pred[cur] else {
                    break;
                };
                if matches!(all_reach.pred[cur], Pred::ByName(_)) && by_name.is_none() {
                    by_name = Some(p);
                }
                if is_test_source(&w.sources[nodes[p].source_idx]) {
                    let mut reason = format!("reached from test code {}", describe(p));
                    if let Some(reader) = by_name {
                        reason.push_str(&format!(
                            " through a by-name match: {} reads an attribute of that name on a value of unknown type",
                            describe(reader)
                        ));
                    }
                    return Some(reason);
                }
                cur = p;
            }
            return None;
        }
        let meta = nodes[nid];
        let own_local = get_def(nid).map(|d| d.local_id);
        let inside = |r: usize| {
            nodes[r].source_idx == meta.source_idx
                && get_def(r).is_some_and(|d| Some(d.parent_id) == own_local)
        };
        let referrers = dead_referrers.get(&nid)?;
        let pick = referrers
            .iter()
            .copied()
            .filter(|&r| !inside(r))
            .min_by_key(|&r| is_test_source(&w.sources[nodes[r].source_idx]))?;
        Some(format!("only used by dead code: {}", describe(pick)))
    };
    let annotate = |mut f: Finding, nid: usize, src: &Source, verified: bool| -> Finding {
        if !is_test_source(src) {
            f.test_only = Some(all_live[nid]);
            f.reason = explain(nid);
        }
        if verified {
            let note = "carries a verification contract (`# @ verify` or `.verify.dfy`)";
            f.reason = Some(match f.reason.take() {
                Some(r) => format!("{r}; {note}"),
                None => note.to_owned(),
            });
        }
        f
    };

    let mut unknown_attr_reads: HashSet<String> = w.dead_code_text_refs.attributes.clone();
    for (&owner, attrs) in &owner_unknown_attrs {
        if all_live[owner] {
            unknown_attr_reads.extend(attrs.iter().cloned());
        }
    }

    // 6. Emit deterministic findings (`LIT510`, `LIT511`, `LIT512`, `LIT514`).
    let mut findings: Vec<Finding> = Vec::new();

    for (src_idx, src) in w.sources.iter().enumerate() {
        let Some(sum) = summary_of(src) else {
            continue;
        };
        if src.layer().is_empty() || generated[src_idx] {
            continue;
        }
        let init_nid = mod_init_node[src_idx];
        let is_test = is_test_source(src);

        if !src.is_marker_file {
            if !is_test {
                if !prod_live[init_nid] {
                    let mod_label = source_mod_names[src_idx]
                        .as_deref()
                        .unwrap_or(&src.filename);
                    let msg = if all_live[init_nid] {
                        format!(
                            "module '{mod_label}' is unreachable from production entrypoints (only imported by tests)"
                        )
                    } else {
                        format!("module '{mod_label}' is unreachable from production entrypoints")
                    };
                    findings.push(annotate(
                        finding_at(
                            &src.filename,
                            1,
                            0,
                            "LIT510",
                            msg,
                            Some(mod_label.to_owned()),
                        ),
                        init_nid,
                        src,
                        false,
                    ));
                    continue;
                }
            } else if !all_live[init_nid] {
                let mod_label = source_mod_names[src_idx]
                    .as_deref()
                    .unwrap_or(&src.filename);
                findings.push(finding_at(
                    &src.filename,
                    1,
                    0,
                    "LIT510",
                    format!("test helper module '{mod_label}' is unreachable from any test"),
                    Some(mod_label.to_owned()),
                ));
                continue;
            }
        }

        let read_params_set: HashSet<u32> = sum.read_params.iter().copied().collect();
        let live_slice = if is_test { all_live } else { prod_live };
        let proto_constrained = if is_test {
            &all_reach.proto_constrained
        } else {
            &prod_reach.proto_constrained
        };
        let verified: HashSet<u32> = sum.verified_defs.iter().copied().collect();

        for def in &sum.defs {
            let nid = local_to_node[src_idx][&def.local_id];
            if keep_nodes.contains(&nid) {
                continue;
            }
            match def.kind {
                DeadDefKind::Function
                | DeadDefKind::Class
                | DeadDefKind::Variable
                | DeadDefKind::TypeAlias
                | DeadDefKind::Reexport => {
                    if is_dunder(&def.name) || &*def.name == "_" {
                        continue;
                    }
                    if is_test && PYTEST_MAGIC_GLOBALS.contains(&&*def.name) {
                        continue;
                    }
                    if def.kind == DeadDefKind::Reexport && is_library_root_init(src, w) {
                        continue;
                    }
                    if !live_slice[nid] {
                        let kind_label = match def.kind {
                            DeadDefKind::Function => "function",
                            DeadDefKind::Class => "class",
                            DeadDefKind::Variable => "variable",
                            DeadDefKind::TypeAlias => "type alias",
                            DeadDefKind::Reexport => "re-export",
                            _ => "symbol",
                        };
                        let suffix = if !is_test && all_live[nid] {
                            " (only referenced by tests)"
                        } else {
                            ""
                        };
                        findings.push(annotate(
                            finding_at(
                                &src.filename,
                                def.line as usize,
                                def.column as usize,
                                "LIT511",
                                format!("unused {kind_label} '{}'{}", def.name, suffix),
                                Some(def.name.to_string()),
                            ),
                            nid,
                            src,
                            verified.contains(&def.local_id),
                        ));
                    }
                }
                DeadDefKind::Method | DeadDefKind::Property | DeadDefKind::Field => {
                    let parent_nid = local_to_node[src_idx][&def.parent_id];
                    if !live_slice[parent_nid] {
                        continue;
                    }
                    if is_dunder(&def.name) || &*def.name == "_" {
                        continue;
                    }
                    let Some(cinfo) = classes.get(&parent_nid) else {
                        continue;
                    };
                    if def.kind == DeadDefKind::Field
                        && (src.layer() != "core"
                            || !(cinfo.is_dataclass || cinfo.is_named_tuple)
                            || cinfo.is_pydantic
                            || cinfo.is_orm
                            || cinfo.is_typed_dict
                            || cinfo.is_enum
                            || escaped_classes.contains(&parent_nid)
                            || unknown_attr_reads.contains(&*def.name))
                    {
                        continue;
                    }
                    if !live_slice[nid] {
                        let cls_name = get_def(parent_nid).map_or("", |d| &*d.name);
                        let kind_label = match def.kind {
                            DeadDefKind::Method if cinfo.is_protocol => "protocol method",
                            DeadDefKind::Method => "method",
                            DeadDefKind::Property => "property",
                            DeadDefKind::Field => "dataclass field",
                            _ => "member",
                        };
                        let suffix = if !is_test && all_live[nid] {
                            " (only referenced by tests)"
                        } else {
                            ""
                        };
                        findings.push(annotate(
                            finding_at(
                                &src.filename,
                                def.line as usize,
                                def.column as usize,
                                "LIT512",
                                format!("unused {kind_label} '{cls_name}.{}'{}", def.name, suffix),
                                Some(format!("{cls_name}.{}", def.name)),
                            ),
                            nid,
                            src,
                            verified.contains(&def.local_id),
                        ));
                    }
                }
                DeadDefKind::Param => {
                    if def.name.starts_with('_') || matches!(&*def.name, "self" | "cls") {
                        continue;
                    }
                    if read_params_set.contains(&def.local_id) {
                        continue;
                    }
                    let fn_nid = local_to_node[src_idx][&def.parent_id];
                    if !live_slice[fn_nid] {
                        continue;
                    }
                    let Some(fn_def) = get_def(fn_nid) else {
                        continue;
                    };
                    if (fn_def.flags
                        & (def_flags::IS_STUB_BODY
                            | def_flags::IS_OVERRIDE
                            | def_flags::IS_OVERLOAD
                            | def_flags::HAS_REG_DECORATOR
                            | def_flags::IS_PYTEST_FIXTURE
                            | def_flags::IS_PYDANTIC_HOOK
                            | def_flags::IS_ORM_HOOK))
                        != 0
                    {
                        continue;
                    }
                    if is_dunder(&fn_def.name)
                        || value_escaped_defs.contains(&fn_nid)
                        || proto_constrained.contains(&fn_nid)
                    {
                        continue;
                    }
                    if is_test
                        && (fn_def.parent_id != 0
                            || fn_def.name.starts_with("test_")
                            || fn_def.name.starts_with(PYTEST_HOOK_PREFIX))
                    {
                        continue;
                    }
                    if fn_def.parent_id != 0 {
                        let cls_nid = local_to_node[src_idx][&fn_def.parent_id];
                        if let Some(cinfo) = classes.get(&cls_nid)
                            && (cinfo.is_protocol
                                || cinfo.has_third_party_base
                                || cinfo.is_pydantic
                                || cinfo.is_orm
                                || !cinfo.workspace_bases.is_empty()
                                || subclasses_of.contains_key(&cls_nid))
                        {
                            continue;
                        }
                    }
                    findings.push(finding_at(
                        &src.filename,
                        def.line as usize,
                        def.column as usize,
                        "LIT514",
                        format!("unused parameter '{}' in '{}'", def.name, fn_def.name),
                        Some(def.name.to_string()),
                    ));
                }
            }
        }
    }

    (findings, manifest_problems)
}

// Conformance is independent of liveness. Index inherited names once and
// reuse the same candidates in every round of both reachability passes.
fn protocol_implementations(
    classes: &HashMap<usize, ClassInfo>,
    mut wired: HashMap<usize, HashSet<usize>>,
) -> HashMap<usize, HashSet<usize>> {
    let mut by_member: HashMap<&str, Vec<usize>> = HashMap::new();
    for (&cid, class) in classes {
        if !class.is_protocol {
            for name in &class.all_member_names {
                by_member.entry(name).or_default().push(cid);
            }
        }
    }

    // Only observed flows can connect protocols to one another or
    // constrain a concrete parameter type.
    wired.retain(|pid, targets| {
        targets.remove(pid);
        let class = &classes[pid];
        !class.is_protocol || !class.protocol_members.is_empty()
    });
    for (&pid, protocol) in classes {
        if !protocol.is_protocol || protocol.protocol_members.is_empty() {
            continue;
        }
        let required = &protocol.protocol_members;
        let candidates = required
            .iter()
            .map(|name| by_member.get(name.as_str()).map_or(&[][..], Vec::as_slice))
            .min_by_key(|ids| ids.len())
            .unwrap_or_default();
        for &cid in candidates {
            if required.is_subset(&classes[&cid].all_member_names) {
                wired.entry(pid).or_default().insert(cid);
            }
        }
    }
    wired
}

struct CastMember {
    member: usize,
    implementations: Vec<usize>,
    nested: Vec<(usize, usize)>,
}

#[allow(clippy::too_many_arguments)]
fn run_reachability(
    w: &Workspace,
    nodes: &[NodeMeta],
    mod_init_node: &[usize],
    adj: &[Vec<usize>],
    classes: &HashMap<usize, ClassInfo>,
    subclasses_of: &HashMap<usize, Vec<usize>>,
    implementations: &HashMap<usize, HashSet<usize>>,
    casts: &[(usize, usize, usize)],
    cast_members: &HashMap<(usize, usize), Vec<CastMember>>,
    owner_unknown_attrs: &HashMap<usize, Vec<String>>,
    src_class_refs: &[HashSet<usize>],
    roots: &[usize],
    prod_only: bool,
) -> Reachability {
    let mut live = vec![false; nodes.len()];
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut proto_constrained: HashSet<usize> = HashSet::new();
    let mut pred: Vec<Pred> = vec![Pred::Root; nodes.len()];

    let mut enqueue = |nid: usize, from: Pred, live: &mut [bool], queue: &mut VecDeque<usize>| {
        if nid < live.len() && !live[nid] {
            live[nid] = true;
            pred[nid] = from;
            queue.push_back(nid);
        }
    };

    for &r in roots {
        if prod_only && is_test_source(&w.sources[nodes[r].source_idx]) {
            continue;
        }
        enqueue(r, Pred::Root, &mut live, &mut queue);
    }

    let mut active_casts = HashSet::new();
    let mut expanded_unknown_attrs: HashSet<String> = w.dead_code_text_refs.attributes.clone();
    // attr -> sources whose live code reads it on a receiver of unknown type.
    let mut unknown_attr_srcs: HashMap<String, HashSet<usize>> = HashMap::new();
    // (attr, source) -> first live reader there, for explaining by-name matches.
    let mut unknown_attr_reader: HashMap<(String, usize), usize> = HashMap::new();
    loop {
        let mut progress = false;
        while let Some(u) = queue.pop_front() {
            let u_src = nodes[u].source_idx;
            if prod_only && is_test_source(&w.sources[u_src]) {
                continue;
            }
            let m_init = mod_init_node[u_src];
            if !live[m_init] {
                enqueue(m_init, Pred::Node(u), &mut live, &mut queue);
                progress = true;
            }
            for &v in &adj[u] {
                if !live[v] {
                    enqueue(v, Pred::Node(u), &mut live, &mut queue);
                    progress = true;
                }
            }
            if let Some(attrs) = owner_unknown_attrs.get(&u) {
                for attr in attrs {
                    unknown_attr_reader
                        .entry((attr.clone(), u_src))
                        .or_insert(u);
                    if expanded_unknown_attrs.insert(attr.clone()) {
                        progress = true;
                    }
                    if unknown_attr_srcs
                        .entry(attr.clone())
                        .or_default()
                        .insert(u_src)
                    {
                        progress = true;
                    }
                }
            }
        }

        // Propagate workspace base -> live subclass overrides (including transitive subclasses).
        for (&base_cid, direct_children) in subclasses_of {
            let Some(base_info) = classes.get(&base_cid) else {
                continue;
            };
            let live_methods: Vec<(&str, usize)> = base_info
                .members
                .iter()
                .filter_map(|(mname, base_mids)| {
                    base_mids
                        .iter()
                        .copied()
                        .find(|&mid| live[mid])
                        .map(|from| (mname.as_str(), from))
                })
                .collect();
            if live_methods.is_empty() {
                continue;
            }
            let mut desc_queue: VecDeque<usize> = direct_children.iter().copied().collect();
            let mut desc_seen: HashSet<usize> = HashSet::new();
            while let Some(child_cid) = desc_queue.pop_front() {
                if !desc_seen.insert(child_cid) {
                    continue;
                }
                if let Some(grandchildren) = subclasses_of.get(&child_cid) {
                    desc_queue.extend(grandchildren.iter().copied());
                }
                if !live[child_cid] {
                    continue;
                }
                if prod_only && is_test_source(&w.sources[nodes[child_cid].source_idx]) {
                    continue;
                }
                for &(mname, from) in &live_methods {
                    if let Some(child_mids) = classes[&child_cid].members.get(mname) {
                        for &cmid in child_mids {
                            if !live[cmid] {
                                enqueue(cmid, Pred::Node(from), &mut live, &mut queue);
                                progress = true;
                            }
                        }
                    }
                }
            }
        }

        // A live typed cast only exposes members used via its declared target.
        for &(owner, expected, actual) in casts {
            if live[owner] {
                active_casts.insert((expected, actual));
            }
        }
        let mut nested = Vec::new();
        for pair in &active_casts {
            let Some(members) = cast_members.get(pair) else {
                continue;
            };
            for dispatch in members {
                if !live[dispatch.member] {
                    continue;
                }
                nested.extend(dispatch.nested.iter().copied());
                for &mid in &dispatch.implementations {
                    if prod_only && is_test_source(&w.sources[nodes[mid].source_idx]) {
                        continue;
                    }
                    proto_constrained.insert(mid);
                    if !live[mid] {
                        enqueue(mid, Pred::Node(dispatch.member), &mut live, &mut queue);
                        progress = true;
                    }
                }
            }
        }
        for pair in nested {
            progress |= active_casts.insert(pair);
        }

        // Propagate Protocol -> conforming live concrete classes (wired OR structural, NO subclassing required).
        for (&pid, candidates) in implementations {
            if !live[pid] {
                continue;
            }
            let pinfo = &classes[&pid];
            let required = if pinfo.is_protocol {
                &pinfo.protocol_members
            } else {
                &pinfo.all_member_names
            };
            let live_proto_members: Vec<_> = required
                .iter()
                .filter_map(|name| {
                    lookup_class_member(classes, pid, name)
                        .into_iter()
                        .find(|&mid| live[mid])
                        .map(|mid| (name, mid))
                })
                .collect();
            if live_proto_members.is_empty() {
                continue;
            }
            for &cid in candidates {
                if !live[cid] || (prod_only && is_test_source(&w.sources[classes[&cid].source_idx]))
                {
                    continue;
                }
                for &(mname, from) in &live_proto_members {
                    for cmid in lookup_class_member(classes, cid, mname) {
                        proto_constrained.insert(cmid);
                        if !live[cmid] {
                            enqueue(cmid, Pred::Node(from), &mut live, &mut queue);
                            progress = true;
                        }
                    }
                }
            }
        }

        if !expanded_unknown_attrs.is_empty() {
            for (&cid, cinfo) in classes {
                if !live[cid] {
                    continue;
                }
                if prod_only && is_test_source(&w.sources[cinfo.source_idx]) {
                    continue;
                }
                for (mname, mids) in &cinfo.members {
                    if mids.iter().all(|&mid| live[mid]) {
                        continue;
                    }
                    // A read of unknown receiver type matches every concrete class's member by
                    // name, but a Protocol's member only when the reading module defines or
                    // refers to that Protocol (values typed by a TypeVar bound, an unresolved
                    // generic, or an unpacked tuple element usually come from such code).
                    let reader_src = if cinfo.is_protocol {
                        unknown_attr_srcs
                            .get(mname)
                            .and_then(|srcs| {
                                srcs.iter().copied().find(|&s| {
                                    s == cinfo.source_idx || src_class_refs[s].contains(&cid)
                                })
                            })
                            .map(Some)
                    } else if expanded_unknown_attrs.contains(mname) {
                        // `None` inside: a text reference (template, script), not a reader.
                        Some(
                            unknown_attr_srcs
                                .get(mname)
                                .and_then(|srcs| srcs.iter().copied().min()),
                        )
                    } else {
                        None
                    };
                    if let Some(rs) = reader_src {
                        let from = rs
                            .and_then(|rs| unknown_attr_reader.get(&(mname.clone(), rs)))
                            .map_or(Pred::Root, |&r| Pred::ByName(r));
                        for &mid in mids {
                            if !live[mid] {
                                enqueue(mid, from, &mut live, &mut queue);
                                progress = true;
                            }
                        }
                    }
                }
            }
        }

        if !progress && queue.is_empty() {
            break;
        }
    }

    Reachability {
        live,
        proto_constrained,
        pred,
    }
}

/// Why a node became live: a root, an edge from another node, or a by-name match of an
/// attribute read on a receiver of unknown type in that node.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pred {
    Root,
    Node(usize),
    ByName(usize),
}

struct Reachability {
    live: Vec<bool>,
    proto_constrained: HashSet<usize>,
    pred: Vec<Pred>,
}

fn lookup_class_member(
    classes: &HashMap<usize, ClassInfo>,
    cid: usize,
    member: &str,
) -> Vec<usize> {
    let mut out = Vec::new();
    let mut stack = vec![cid];
    let mut seen = HashSet::new();
    while let Some(curr) = stack.pop() {
        if !seen.insert(curr) {
            continue;
        }
        let Some(info) = classes.get(&curr) else {
            continue;
        };
        if let Some(mids) = info.members.get(member) {
            out.extend(mids.iter().copied());
        }
        stack.extend(&info.workspace_bases);
    }
    out
}

fn lookup_init_field_types(
    classes: &HashMap<usize, ClassInfo>,
    cid: usize,
    attr: &str,
) -> Vec<(usize, Box<str>, bool)> {
    // Returns `(source_idx, raw_type, is_elem)`.
    let mut out = Vec::new();
    let mut stack = vec![cid];
    let mut seen = HashSet::new();
    while let Some(curr) = stack.pop() {
        if !seen.insert(curr) {
            continue;
        }
        let Some(info) = classes.get(&curr) else {
            continue;
        };
        if let Some((direct, elem)) = info.init_fields.get(attr) {
            for t in direct {
                out.push((info.source_idx, t.clone(), false));
            }
            for t in elem {
                out.push((info.source_idx, t.clone(), true));
            }
        }
        stack.extend(&info.workspace_bases);
    }
    out
}

fn link_class_member(
    classes: &HashMap<usize, ClassInfo>,
    owner_nid: usize,
    cid: usize,
    member: &str,
    adj: &mut [Vec<usize>],
) {
    for mid in lookup_class_member(classes, cid, member) {
        if mid != owner_nid {
            adj[owner_nid].push(mid);
        }
    }
}

fn link_module_and_ancestors(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    mod_init_node: &[usize],
    owner_nid: usize,
    mod_name: &str,
    adj: &mut [Vec<usize>],
) {
    for (dot, _) in mod_name.match_indices('.') {
        let prefix = &mod_name[..dot];
        if let Some(&idx) = mod_lookup.get(prefix)
            && w.sources[idx].is_marker_file
        {
            let target = mod_init_node[idx];
            if target != owner_nid {
                adj[owner_nid].push(target);
            }
        }
    }
    if let Some(&idx) = mod_lookup.get(mod_name) {
        let target = mod_init_node[idx];
        if target != owner_nid {
            adj[owner_nid].push(target);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn link_target_module(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    source_mod_names: &[Option<String>],
    nodes: &[NodeMeta],
    mod_init_node: &[usize],
    owner_nid: usize,
    target_nid: usize,
    adj: &mut [Vec<usize>],
) {
    let target_src = nodes[target_nid].source_idx;
    if target_src != nodes[owner_nid].source_idx {
        let t_init = mod_init_node[target_src];
        if t_init != owner_nid {
            adj[owner_nid].push(t_init);
        }
        if let Some(tmod) = source_mod_names[target_src].as_deref() {
            link_module_and_ancestors(w, mod_lookup, mod_init_node, owner_nid, tmod, adj);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_symbol_rec(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    mod_init_node: &[usize],
    top_defs: &HashMap<(usize, String), Vec<usize>>,
    from_src: usize,
    target: &str,
    seen: &mut HashSet<(usize, String)>,
    out: &mut Vec<usize>,
) {
    if !seen.insert((from_src, target.to_owned())) {
        return;
    }
    if let Some(local) = target.strip_prefix('@') {
        if let Some(nids) = top_defs.get(&(from_src, local.to_owned())) {
            out.extend(nids.iter().copied());
        }
        return;
    }
    if let Some(&midx) = mod_lookup.get(target) {
        out.push(mod_init_node[midx]);
        return;
    }
    if let Some((mod_part, sym_part)) = target.rsplit_once('.')
        && let Some(&midx) = mod_lookup.get(mod_part)
    {
        if let Some(nids) = top_defs.get(&(midx, sym_part.to_owned())) {
            out.extend(nids.iter().copied());
            return;
        }
        let src = &w.sources[midx];
        for imp in &src.top_imports {
            if &*imp.local == sym_part {
                if imp.is_from
                    && let Some(member) = imp.member.as_deref()
                {
                    let next = format!("{}.{member}", imp.module);
                    resolve_symbol_rec(
                        w,
                        mod_lookup,
                        mod_init_node,
                        top_defs,
                        midx,
                        &next,
                        seen,
                        out,
                    );
                } else {
                    resolve_symbol_rec(
                        w,
                        mod_lookup,
                        mod_init_node,
                        top_defs,
                        midx,
                        &imp.module,
                        seen,
                        out,
                    );
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_type_rec(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    nodes: &[NodeMeta],
    mod_init_node: &[usize],
    top_defs: &HashMap<(usize, String), Vec<usize>>,
    classes: &HashMap<usize, ClassInfo>,
    from_src: usize,
    raw: &str,
    depth: usize,
    visited: &mut HashSet<(usize, String)>,
    out: &mut Vec<usize>,
) {
    if depth > 8 {
        return;
    }
    let key = (from_src, raw.to_owned());
    if !visited.insert(key.clone()) {
        return;
    }
    resolve_type_rec_inner(
        w,
        mod_lookup,
        nodes,
        mod_init_node,
        top_defs,
        classes,
        from_src,
        raw,
        depth,
        visited,
        out,
    );
    visited.remove(&key);
}

#[allow(clippy::too_many_arguments)]
fn resolve_type_rec_inner(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    nodes: &[NodeMeta],
    mod_init_node: &[usize],
    top_defs: &HashMap<(usize, String), Vec<usize>>,
    classes: &HashMap<usize, ClassInfo>,
    from_src: usize,
    raw: &str,
    depth: usize,
    visited: &mut HashSet<(usize, String)>,
    out: &mut Vec<usize>,
) {
    // 1. Subscript element extraction: `[expr]` -> elem_types of the target variable/field/function.
    if let Some(inner) = raw.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        // Element of a call result: `[>callee]` -> element types of the callee's return.
        if let Some(callee) = inner.strip_prefix('>') {
            let mut fn_nids = Vec::new();
            if let Some(rest) = callee.strip_prefix('.')
                && let Some((recv_raw, method_name)) = rest.rsplit_once('.')
            {
                let mut recv_classes = Vec::new();
                resolve_type_rec(
                    w,
                    mod_lookup,
                    nodes,
                    mod_init_node,
                    top_defs,
                    classes,
                    from_src,
                    recv_raw,
                    depth + 1,
                    visited,
                    &mut recv_classes,
                );
                for rcid in recv_classes {
                    fn_nids.extend(lookup_class_member(classes, rcid, method_name));
                }
            } else {
                let mut sym_seen = HashSet::new();
                resolve_symbol_rec(
                    w,
                    mod_lookup,
                    mod_init_node,
                    top_defs,
                    from_src,
                    callee,
                    &mut sym_seen,
                    &mut fn_nids,
                );
            }
            for fnid in fn_nids {
                let meta = nodes[fnid];
                if let Some(d_idx) = meta.def_idx
                    && let Some(sum) = summary_of(&w.sources[meta.source_idx])
                    && matches!(
                        sum.defs[d_idx].kind,
                        DeadDefKind::Function | DeadDefKind::Method | DeadDefKind::Property
                    )
                {
                    for et in &sum.defs[d_idx].elem_types {
                        resolve_type_rec(
                            w,
                            mod_lookup,
                            nodes,
                            mod_init_node,
                            top_defs,
                            classes,
                            meta.source_idx,
                            et,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                }
            }
            return;
        }
        // Check `.base.attr` field/property elem_types first.
        if let Some(attr_expr) = inner.strip_prefix('.')
            && let Some((base_raw, attr)) = attr_expr.rsplit_once('.')
        {
            let mut base_classes = Vec::new();
            resolve_type_rec(
                w,
                mod_lookup,
                nodes,
                mod_init_node,
                top_defs,
                classes,
                from_src,
                base_raw,
                depth + 1,
                visited,
                &mut base_classes,
            );
            for bcid in base_classes {
                for (fsrc, fty, is_elem) in lookup_init_field_types(classes, bcid, attr) {
                    if is_elem {
                        resolve_type_rec(
                            w,
                            mod_lookup,
                            nodes,
                            mod_init_node,
                            top_defs,
                            classes,
                            fsrc,
                            &fty,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                }
                for mid in lookup_class_member(classes, bcid, attr) {
                    let meta = nodes[mid];
                    if let Some(d_idx) = meta.def_idx
                        && let Some(sum) = summary_of(&w.sources[meta.source_idx])
                    {
                        for et in &sum.defs[d_idx].elem_types {
                            resolve_type_rec(
                                w,
                                mod_lookup,
                                nodes,
                                mod_init_node,
                                top_defs,
                                classes,
                                meta.source_idx,
                                et,
                                depth + 1,
                                visited,
                                out,
                            );
                        }
                    }
                }
            }
            return;
        }
        let mut sym_seen = HashSet::new();
        let mut targets = Vec::new();
        resolve_symbol_rec(
            w,
            mod_lookup,
            mod_init_node,
            top_defs,
            from_src,
            inner,
            &mut sym_seen,
            &mut targets,
        );
        for tid in targets {
            let meta = nodes[tid];
            if let Some(d_idx) = meta.def_idx
                && let Some(sum) = summary_of(&w.sources[meta.source_idx])
            {
                let def = &sum.defs[d_idx];
                if def.kind == DeadDefKind::Reexport
                    && let Some(rt) = def.reexport_target.as_deref()
                {
                    resolve_type_rec(
                        w,
                        mod_lookup,
                        nodes,
                        mod_init_node,
                        top_defs,
                        classes,
                        meta.source_idx,
                        &format!("[{rt}]"),
                        depth + 1,
                        visited,
                        out,
                    );
                } else {
                    for et in &def.elem_types {
                        resolve_type_rec(
                            w,
                            mod_lookup,
                            nodes,
                            mod_init_node,
                            top_defs,
                            classes,
                            meta.source_idx,
                            et,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                }
            }
        }
        return;
    }

    // 2. Chained attribute / property / field type lookup: `.<base>.<attr>`.
    if let Some(rest) = raw.strip_prefix('.')
        && let Some((base_raw, attr)) = rest.rsplit_once('.')
    {
        // First try resolving `base_raw` as a class type (e.g., `self._repos.agent`).
        let mut base_classes = Vec::new();
        resolve_type_rec(
            w,
            mod_lookup,
            nodes,
            mod_init_node,
            top_defs,
            classes,
            from_src,
            base_raw,
            depth + 1,
            visited,
            &mut base_classes,
        );
        for bcid in base_classes {
            for (fsrc, fty, is_elem) in lookup_init_field_types(classes, bcid, attr) {
                if !is_elem {
                    resolve_type_rec(
                        w,
                        mod_lookup,
                        nodes,
                        mod_init_node,
                        top_defs,
                        classes,
                        fsrc,
                        &fty,
                        depth + 1,
                        visited,
                        out,
                    );
                }
            }
            for mid in lookup_class_member(classes, bcid, attr) {
                let meta = nodes[mid];
                if let Some(d_idx) = meta.def_idx
                    && let Some(sum) = summary_of(&w.sources[meta.source_idx])
                {
                    let def = &sum.defs[d_idx];
                    let types = match def.kind {
                        DeadDefKind::Field => &def.value_types,
                        DeadDefKind::Property | DeadDefKind::Method => &def.return_types,
                        _ => &def.value_types,
                    };
                    for t in types {
                        resolve_type_rec(
                            w,
                            mod_lookup,
                            nodes,
                            mod_init_node,
                            top_defs,
                            classes,
                            meta.source_idx,
                            t,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                }
            }
        }
        // Also try as a module attribute (`mod.Symbol`) if `base_raw` is a module!
        if !base_raw.starts_with(['.', '>', '[', '@']) {
            let qualified = format!("{base_raw}.{attr}");
            resolve_type_rec(
                w,
                mod_lookup,
                nodes,
                mod_init_node,
                top_defs,
                classes,
                from_src,
                &qualified,
                depth + 1,
                visited,
                out,
            );
        }
        return;
    }

    // 3. Call result: `><callee>` (class constructor, function/method return type, or `[container]()`).
    if let Some(callee) = raw.strip_prefix('>') {
        // `>callee$i=T`: a generic callee returning the type of its `i`-th argument.
        if let Some((callee_part, rest)) = callee.split_once('$') {
            let Some((idx, arg_ty)) = rest.split_once('=') else {
                return;
            };
            let marker = format!("$arg{idx}");
            let mut fn_nids = Vec::new();
            if let Some(r) = callee_part.strip_prefix('.')
                && let Some((recv_raw, method_name)) = r.rsplit_once('.')
            {
                let mut recv_classes = Vec::new();
                resolve_type_rec(
                    w,
                    mod_lookup,
                    nodes,
                    mod_init_node,
                    top_defs,
                    classes,
                    from_src,
                    recv_raw,
                    depth + 1,
                    visited,
                    &mut recv_classes,
                );
                for rcid in recv_classes {
                    fn_nids.extend(lookup_class_member(classes, rcid, method_name));
                }
            } else {
                let mut sym_seen = HashSet::new();
                resolve_symbol_rec(
                    w,
                    mod_lookup,
                    mod_init_node,
                    top_defs,
                    from_src,
                    callee_part,
                    &mut sym_seen,
                    &mut fn_nids,
                );
            }
            let returns_arg = fn_nids.iter().any(|&f| {
                let meta = nodes[f];
                meta.def_idx.is_some_and(|d| {
                    summary_of(&w.sources[meta.source_idx])
                        .is_some_and(|sum| sum.defs[d].return_types.iter().any(|t| **t == *marker))
                })
            });
            if returns_arg {
                resolve_type_rec(
                    w,
                    mod_lookup,
                    nodes,
                    mod_init_node,
                    top_defs,
                    classes,
                    from_src,
                    arg_ty,
                    depth + 1,
                    visited,
                    out,
                );
            }
            return;
        }
        // Call on a subscripted class map: `>[WORKBOOK_FORM_SERVICES]` -> resolve `[WORKBOOK_FORM_SERVICES]`.
        if callee.starts_with('[') {
            resolve_type_rec(
                w,
                mod_lookup,
                nodes,
                mod_init_node,
                top_defs,
                classes,
                from_src,
                callee,
                depth + 1,
                visited,
                out,
            );
            return;
        }
        // Method call on a receiver expression: `>.<recv>.<method>`.
        if let Some(rest) = callee.strip_prefix('.')
            && let Some((recv_raw, method_name)) = rest.rsplit_once('.')
        {
            let mut recv_classes = Vec::new();
            resolve_type_rec(
                w,
                mod_lookup,
                nodes,
                mod_init_node,
                top_defs,
                classes,
                from_src,
                recv_raw,
                depth + 1,
                visited,
                &mut recv_classes,
            );
            for rcid in recv_classes {
                for mid in lookup_class_member(classes, rcid, method_name) {
                    let meta = nodes[mid];
                    if let Some(d_idx) = meta.def_idx
                        && let Some(sum) = summary_of(&w.sources[meta.source_idx])
                    {
                        for ret in &sum.defs[d_idx].return_types {
                            resolve_type_rec(
                                w,
                                mod_lookup,
                                nodes,
                                mod_init_node,
                                top_defs,
                                classes,
                                meta.source_idx,
                                ret,
                                depth + 1,
                                visited,
                                out,
                            );
                        }
                    }
                }
            }
            // Also handle module-qualified function calls `>.mod.func` -> `>mod.func`.
            if !recv_raw.starts_with(['.', '>', '[', '@']) {
                resolve_type_rec(
                    w,
                    mod_lookup,
                    nodes,
                    mod_init_node,
                    top_defs,
                    classes,
                    from_src,
                    &format!(">{recv_raw}.{method_name}"),
                    depth + 1,
                    visited,
                    out,
                );
            }
            return;
        }

        let mut sym_seen = HashSet::new();
        let mut targets = Vec::new();
        resolve_symbol_rec(
            w,
            mod_lookup,
            mod_init_node,
            top_defs,
            from_src,
            callee,
            &mut sym_seen,
            &mut targets,
        );
        if targets.is_empty()
            && let Some((recv_raw, method_name)) = callee.rsplit_once('.')
        {
            let mut recv_classes = Vec::new();
            resolve_type_rec(
                w,
                mod_lookup,
                nodes,
                mod_init_node,
                top_defs,
                classes,
                from_src,
                recv_raw,
                depth + 1,
                visited,
                &mut recv_classes,
            );
            for rcid in recv_classes {
                targets.extend(lookup_class_member(classes, rcid, method_name));
            }
        }
        for tid in targets {
            if let Some(cinfo) = classes.get(&tid) {
                // Calling an instance of a class with `__call__` (a callable Protocol, a factory
                // object) yields `__call__`'s return; a Protocol is never constructed.
                for mid in lookup_class_member(classes, tid, "__call__") {
                    let meta = nodes[mid];
                    if let Some(d_idx) = meta.def_idx
                        && let Some(sum) = summary_of(&w.sources[meta.source_idx])
                    {
                        for ret in &sum.defs[d_idx].return_types {
                            resolve_type_rec(
                                w,
                                mod_lookup,
                                nodes,
                                mod_init_node,
                                top_defs,
                                classes,
                                meta.source_idx,
                                ret,
                                depth + 1,
                                visited,
                                out,
                            );
                        }
                    }
                }
                if !cinfo.is_protocol {
                    out.push(tid);
                }
                continue;
            }
            let meta = nodes[tid];
            if let Some(d_idx) = meta.def_idx
                && let Some(sum) = summary_of(&w.sources[meta.source_idx])
            {
                let def = &sum.defs[d_idx];
                if def.kind == DeadDefKind::Reexport
                    && let Some(rt) = def.reexport_target.as_deref()
                {
                    resolve_type_rec(
                        w,
                        mod_lookup,
                        nodes,
                        mod_init_node,
                        top_defs,
                        classes,
                        meta.source_idx,
                        &format!(">{rt}"),
                        depth + 1,
                        visited,
                        out,
                    );
                } else {
                    for ret in &def.return_types {
                        resolve_type_rec(
                            w,
                            mod_lookup,
                            nodes,
                            mod_init_node,
                            top_defs,
                            classes,
                            meta.source_idx,
                            ret,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                    // Callable variable / alias (e.g., `Factory = MyClass` -> `Factory()`).
                    for vt in &def.value_types {
                        resolve_type_rec(
                            w,
                            mod_lookup,
                            nodes,
                            mod_init_node,
                            top_defs,
                            classes,
                            meta.source_idx,
                            vt,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                }
            }
        }
        return;
    }

    // 4. Direct class / alias / variable lookup.
    let mut sym_seen = HashSet::new();
    let mut targets = Vec::new();
    resolve_symbol_rec(
        w,
        mod_lookup,
        mod_init_node,
        top_defs,
        from_src,
        raw,
        &mut sym_seen,
        &mut targets,
    );
    for tid in targets {
        if classes.contains_key(&tid) {
            out.push(tid);
        } else {
            let meta = nodes[tid];
            if let Some(d_idx) = meta.def_idx
                && let Some(sum) = summary_of(&w.sources[meta.source_idx])
            {
                let def = &sum.defs[d_idx];
                if def.kind == DeadDefKind::Reexport
                    && let Some(rt) = def.reexport_target.as_deref()
                {
                    resolve_type_rec(
                        w,
                        mod_lookup,
                        nodes,
                        mod_init_node,
                        top_defs,
                        classes,
                        meta.source_idx,
                        rt,
                        depth + 1,
                        visited,
                        out,
                    );
                } else {
                    for vt in &def.value_types {
                        resolve_type_rec(
                            w,
                            mod_lookup,
                            nodes,
                            mod_init_node,
                            top_defs,
                            classes,
                            meta.source_idx,
                            vt,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_callee_param_classes(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    nodes: &[NodeMeta],
    mod_init_node: &[usize],
    top_defs: &HashMap<(usize, String), Vec<usize>>,
    classes: &HashMap<usize, ClassInfo>,
    from_src: usize,
    callee_raw: &str,
    pos: Option<usize>,
    kw_name: Option<&str>,
) -> Vec<usize> {
    let mut fn_nids = Vec::new();
    if let Some(rest) = callee_raw.strip_prefix('.')
        && let Some((recv_raw, method_name)) = rest.rsplit_once('.')
    {
        let mut recv_classes = Vec::new();
        let mut visited = HashSet::new();
        resolve_type_rec(
            w,
            mod_lookup,
            nodes,
            mod_init_node,
            top_defs,
            classes,
            from_src,
            recv_raw,
            0,
            &mut visited,
            &mut recv_classes,
        );
        for rcid in recv_classes {
            fn_nids.extend(lookup_class_member(classes, rcid, method_name));
        }
        if !recv_raw.starts_with(['.', '>', '[', '@']) {
            let mut sym_seen = HashSet::new();
            let mut targets = Vec::new();
            let qualified = format!("{recv_raw}.{method_name}");
            resolve_symbol_rec(
                w,
                mod_lookup,
                mod_init_node,
                top_defs,
                from_src,
                &qualified,
                &mut sym_seen,
                &mut targets,
            );
            for tid in targets {
                if classes.contains_key(&tid) {
                    fn_nids.extend(lookup_class_member(classes, tid, "__init__"));
                } else {
                    fn_nids.push(tid);
                }
            }
        }
    } else {
        let mut sym_seen = HashSet::new();
        let mut targets = Vec::new();
        resolve_symbol_rec(
            w,
            mod_lookup,
            mod_init_node,
            top_defs,
            from_src,
            callee_raw,
            &mut sym_seen,
            &mut targets,
        );
        for tid in targets {
            if classes.contains_key(&tid) {
                fn_nids.extend(lookup_class_member(classes, tid, "__init__"));
            } else {
                fn_nids.push(tid);
            }
        }
    }
    let mut out = Vec::new();
    for fnid in fn_nids {
        let meta = nodes[fnid];
        let Some(d_idx) = meta.def_idx else {
            continue;
        };
        let Some(sum) = summary_of(&w.sources[meta.source_idx]) else {
            continue;
        };
        let def = &sum.defs[d_idx];
        let ptypes: Option<&[Box<str>]> = if let Some(idx) = pos {
            def.param_types.get(idx).map(|(_, t)| &**t)
        } else if let Some(kw) = kw_name {
            def.param_types
                .iter()
                .find(|(n, _)| &**n == kw)
                .map(|(_, t)| &**t)
        } else {
            None
        };
        if let Some(types) = ptypes {
            let mut visited = HashSet::new();
            for t in types {
                resolve_type_rec(
                    w,
                    mod_lookup,
                    nodes,
                    mod_init_node,
                    top_defs,
                    classes,
                    meta.source_idx,
                    t,
                    0,
                    &mut visited,
                    &mut out,
                );
            }
        }
    }
    out
}

fn resolve_entrypoint_spec(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    mod_init_node: &[usize],
    top_defs: &HashMap<(usize, String), Vec<usize>>,
    classes: &HashMap<usize, ClassInfo>,
    spec: &str,
) -> Vec<usize> {
    let mut out = Vec::new();
    let (mod_part, attr_part) = match spec.split_once(':') {
        Some((m, a)) => (m, Some(a)),
        None => (spec, None),
    };
    if let Some(prefix) = mod_part.strip_suffix(".*") {
        let dot_prefix = format!("{prefix}.");
        for (mod_name, &src_idx) in mod_lookup {
            if mod_name == prefix || mod_name.starts_with(&dot_prefix) {
                if let Some(attr) = attr_part {
                    resolve_attr_in_module(
                        w,
                        mod_lookup,
                        mod_init_node,
                        top_defs,
                        classes,
                        src_idx,
                        attr,
                        &mut out,
                    );
                } else {
                    out.push(mod_init_node[src_idx]);
                }
            }
        }
        return out;
    }
    let Some(&src_idx) = mod_lookup.get(mod_part) else {
        return out;
    };
    if let Some(attr) = attr_part {
        resolve_attr_in_module(
            w,
            mod_lookup,
            mod_init_node,
            top_defs,
            classes,
            src_idx,
            attr,
            &mut out,
        );
    } else {
        out.push(mod_init_node[src_idx]);
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn resolve_attr_in_module(
    w: &Workspace,
    mod_lookup: &HashMap<String, usize>,
    mod_init_node: &[usize],
    top_defs: &HashMap<(usize, String), Vec<usize>>,
    classes: &HashMap<usize, ClassInfo>,
    src_idx: usize,
    attr: &str,
    out: &mut Vec<usize>,
) {
    if let Some((cls_name, mem_name)) = attr.split_once('.') {
        if let Some(cids) = top_defs.get(&(src_idx, cls_name.to_owned())) {
            for &cid in cids {
                if classes.contains_key(&cid) {
                    out.push(cid);
                    out.extend(lookup_class_member(classes, cid, mem_name));
                }
            }
        }
    } else if let Some(nids) = top_defs.get(&(src_idx, attr.to_owned())) {
        out.push(mod_init_node[src_idx]);
        out.extend(nids.iter().copied());
    } else {
        let mut seen = HashSet::new();
        let mut resolved = Vec::new();
        if let Some(m) = w.sources[src_idx].module.as_deref() {
            resolve_symbol_rec(
                w,
                mod_lookup,
                mod_init_node,
                top_defs,
                src_idx,
                &format!("{m}.{attr}"),
                &mut seen,
                &mut resolved,
            );
        }
        if !resolved.is_empty() {
            out.push(mod_init_node[src_idx]);
            out.extend(resolved);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn run_dead_code(files: &[(&str, &str)]) -> Vec<(String, String, String)> {
        let dir = std::env::temp_dir().join(format!(
            "leesh_dc_test_{}_{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("pyproject.toml"), "[project]\nname = \"app\"\n").unwrap();
        fs::write(
            dir.join("leesh.toml"),
            "[workspace]\nkind = \"server\"\n\n[dead_code]\nentrypoints = [\"app.domains.orders.service:run\"]\n",
        )
        .unwrap();
        for (rel, body) in files {
            let p = dir.join(rel);
            if let Some(parent) = p.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(p, body).unwrap();
        }
        let ws = crate::workspace::load_with_options(&dir, Some(true), &[]).unwrap();
        let (findings, manifest_problems) = check(&ws);
        let _ = fs::remove_dir_all(&dir);
        assert_eq!(manifest_problems, Vec::<Finding>::new());
        findings
            .into_iter()
            .map(|f| (f.code, f.filename, f.message))
            .collect()
    }

    #[test]
    fn transitive_subclasses_typed_dict_escape_method_wiring_and_local_fixes() {
        let findings = run_dead_code(&[
            ("src/app/__init__.py", ""),
            ("src/app/domains/__init__.py", ""),
            ("src/app/domains/orders/__init__.py", ""),
            (
                "src/app/domains/orders/service.py",
                "\
from dataclasses import dataclass, asdict
from typing import Protocol, TypedDict

class Base:
    def compute(self) -> int:
        return 1

class Mid(Base):
    pass

class Leaf(Mid):
    def compute(self) -> int:
        return 2

class BaseTD(TypedDict):
    a: int

class SubTD(BaseTD):
    b: int

@dataclass(frozen=True)
class Nested:
    val: int

@dataclass(frozen=True)
class BaseRec:
    nested: Nested

@dataclass(frozen=True)
class ChildRec(BaseRec):
    extra: str

class Handler(Protocol):
    def handle(self) -> int: ...

class Impl:
    def handle(self) -> int:
        return 3

class Runner:
    def accept(self, h: Handler) -> int:
        return h.handle()

class CustomItem:
    def ping(self) -> int:
        return 4

class CustomRepo:
    def get(self, key: str) -> CustomItem:
        _ = key
        return CustomItem()

class SvcA:
    def work(self) -> int:
        return 5

class SvcB:
    def work(self) -> int:
        return 6

@dataclass(frozen=True)
class KeyObj:
    k: int

def run(flag: bool, b: Base, td: SubTD) -> int:
    _ = Leaf()
    x = b.compute()
    r = Runner()
    x += r.accept(Impl())
    item = CustomRepo().get('a')
    x += item.ping()
    if flag:
        svc = SvcA()
    else:
        svc = SvcB()
    x += svc.work()
    _ = asdict(ChildRec(nested=Nested(val=1), extra='ok'))
    _ = {KeyObj(k=i) for i in range(2)}
    _ = td
    return x
",
            ),
        ]);
        let service = "src/app/domains/orders/service.py";
        assert_eq!(
            findings,
            vec![
                (
                    "LIT514".into(),
                    service.into(),
                    "unused parameter 'key' in 'get'".into()
                ),
                (
                    "LIT514".into(),
                    service.into(),
                    "unused parameter 'td' in 'run'".into()
                ),
            ]
        );
    }

    #[test]
    fn local_import_shadows_dead_top_level_and_module_targets_are_visited() {
        let findings = run_dead_code(&[
            ("src/app/__init__.py", ""),
            ("src/app/domains/__init__.py", ""),
            ("src/app/domains/orders/__init__.py", ""),
            (
                "src/app/domains/orders/core.py",
                "def helper() -> int:\n    return 1\n",
            ),
            (
                "src/app/domains/orders/service.py",
                "\
class Key:
    pass

REGISTRY: dict[object, int] = {}
REGISTRY[Key] = 1

def helper() -> int:
    return 0

def run() -> int:
    from app.domains.orders.core import helper
    return helper() + len(REGISTRY)
",
            ),
        ]);
        // `service.helper` is dead because `run` shadowed it with `from ...core import helper`,
        // while `Key` is live because module-level `REGISTRY[Key] = 1` visits its target.
        assert!(
            findings
                .iter()
                .any(|(code, _, msg)| code == "LIT511" && msg.contains("helper")),
            "expected service.helper to be dead, got: {findings:?}"
        );
        assert!(
            !findings.iter().any(|(_, _, msg)| msg.contains("Key")),
            "Key should be live via module-level subscript target, got: {findings:?}"
        );
    }
}
