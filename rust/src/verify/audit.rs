//! Shared trust boundary for Python proofs and mutations.
use super::{
    lint,
    lower::{LowerReport, Selection, VerifyError},
    runner::CheckOutcome,
};
use serde_json::{Value, json};
use std::path::Path;

pub(super) fn validate(report: &LowerReport, code: &str) -> Result<(), VerifyError> {
    if report.ir.prelude.format_date_iso && report.ir.prelude.date_of {
        return Err(VerifyError::new(
            "date formatting cannot model datetime timezone conversion",
        ));
    }
    if report.sidecar_path.is_some() || !report.ir.spec_decls.is_empty() {
        return Err(VerifyError::new(
            "Python proofs do not accept raw proof declarations or sidecars",
        ));
    }
    let lines = code.lines().collect::<Vec<_>>();
    let stripped = lint::strip_dafny_comments_and_strings(&lines);
    let mut forbidden = Vec::new();
    for line in &stripped {
        if line.contains("{:axiom}") {
            forbidden.push(line.trim());
        }
    }
    if !forbidden.is_empty() {
        return Err(VerifyError::new(format!(
            "trusted axiom in Python proof: {}",
            forbidden.join(", ")
        )));
    }
    let text = stripped.join("\n");
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    if [
        "{:axiom",
        "{:verify",
        "{:extern",
        "{:only",
        "{:focus",
        "{:start_checking_here",
    ]
    .iter()
    .any(|a| compact.contains(a))
        || text
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|w| matches!(w, "assume" | "expect" | "include"))
    {
        return Err(VerifyError::new(
            "unverified assumption or proof escape in Python proof",
        ));
    }
    Ok(())
}

pub(super) fn blocked(target: String, diagnostic: &str) -> Value {
    json!({"target":target,"status":"blocked","diagnostic":diagnostic.trim()})
}

pub(super) fn checked(
    target: String,
    status: &str,
    verified: usize,
    report: &LowerReport,
    outcome: &CheckOutcome,
) -> Value {
    let ir = &report.ir;
    let functions = ir
        .functions
        .iter()
        .chain(ir.dataclasses.iter().flat_map(|d| &d.methods))
        .chain(ir.enums.iter().flat_map(|e| &e.methods))
        .chain(ir.unions.iter().flat_map(|u| &u.methods));
    let conditions = functions
        .filter(|f| !f.requires.is_empty())
        .map(|f| {
            let source = f.loc.as_ref().map(|l| format!("{}:{}", l.path, l.line));
            json!({"function": f.name, "requires": f.requires, "source": source})
        })
        .collect::<Vec<_>>();
    let mut row = json!({"target":target,"status":status,"verified":verified,"preconditions":conditions,
       "generated":outcome.verified_path,"diagnostic":outcome.output.trim(),"axioms":[]});
    if !report.finilei_modules.is_empty() {
        row["finilei_modules"] = json!(report.finilei_modules);
        row["adapter_assumption"] = json!(
            "The configured adapter and Finilei 0.6 compiler faithfully model the installed Finilei runtime and interop"
        );
    }
    row
}

pub(super) fn write(path: &Path, mode: Selection, targets: Vec<Value>) -> Result<(), String> {
    let data = json!({"schema":1,"sidecars":"excluded","mode":if mode==Selection::Automatic {"auto"} else {"python-tests"},
        "assumptions":["Static annotations describe runtime inputs and imports resolve as written",
        "Dynamic str, int, bool, list, dict and Mapping checks use builtin semantics without overrides or spoofed classes. Collections are finite and acyclic",
        "Dynamic record tests use concrete frozen dataclasses without subclass overlap, cycles or spoofed classes",
        "Collection freezes use ordinary builtin behavior, including a runtime with builtin frozendict when referenced",
        "Pure values with no hidden mutation, monkey patching, I/O or concurrency",
        "Mathematical integers and reals, finite sequences and maps, modeled time and UUID values",
        "Numeric datetime formatting assumes UTC inputs in the Python datetime range",
        "Date formatting uses exact datetime.date values and CPython 3.14 numeric directives with four-digit years",
        "Unicode scalar strings with CPython 3.14 Unicode 16.0.0 mappings and character classes",
        "The Python translator, Dafny and its solver are trusted. Check the generated model against Python"],
        "targets":targets});
    let bytes = serde_json::to_vec_pretty(&data).map_err(|e| e.to_string())?;
    std::fs::write(path, bytes).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// Check the negation of domain inhabitation separately. If even an impossible
/// postcondition verifies, an otherwise green proof is vacuous.
pub(super) fn check_domain(
    dafny: &Path,
    report: &LowerReport,
    name: &str,
    timeout: Option<u64>,
) -> Result<(), VerifyError> {
    let symbol = super::ir::sanitize_ident(name);
    let Some(index) = report
        .ir
        .functions
        .iter()
        .position(|f| f.name == symbol && !f.requires.is_empty())
    else {
        return Ok(());
    };
    let mut challenge = report.ir.clone();
    let f = &mut challenge.functions[index];
    f.ensures.push("false".into());
    f.ensures_locs.push(f.loc.clone());
    if super::dafny_proves_assert_false(dafny, &challenge, &symbol, timeout.unwrap_or(10).min(10)) {
        return Err(VerifyError::new(format!(
            "vacuous proof for {name}: even an impossible postcondition holds under its preconditions"
        )));
    }
    Ok(())
}
