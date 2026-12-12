//! When a loop indexes every row by one field, then conditionally groups
//! the same row, every grouped row should have an entry in the first index.
//! Dafny checks this candidate on entry and every loop backedge.
use super::*;

pub(super) fn infer(lowerer: &Lowerer, stmt: &py::Stmt, env: &LocalEnv) -> Option<String> {
    let py::Stmt::For(f) = stmt else { return None };
    let row = f.target.as_name_expr()?.id.as_str();
    let [first, py::Stmt::If(branch)] = f.body.as_slice() else {
        return None;
    };
    let [second] = branch.body.as_slice() else {
        return None;
    };
    if !branch.elif_else_clauses.is_empty() {
        return None;
    }
    let (index, key, item) = mutations::bucket_append(first)?;
    let (groups, _, member) = mutations::bucket_append(second)?;
    let py::Expr::Attribute(attr) = key else {
        return None;
    };
    if [attr.value.as_ref(), item, member]
        .iter()
        .any(|e| !matches!(e, py::Expr::Name(n) if n.id.as_str() == row))
    {
        return None;
    }
    let (index, Type::Map(key_ty, values)) = env.vars.get(index.as_name_expr()?.id.as_str())?
    else {
        return None;
    };
    let (groups, Type::Map(_, buckets)) = env.vars.get(groups.as_name_expr()?.id.as_str())? else {
        return None;
    };
    if index == groups || values != buckets {
        return None;
    }
    let Type::Seq(element) = values.as_ref() else {
        return None;
    };
    let Type::Dataclass(record) = element.as_ref() else {
        return None;
    };
    let field = lowerer
        .dataclass_meta
        .get(record)?
        .fields
        .iter()
        .find(|f| f.py_name == attr.attr.as_str() && f.ty == **key_ty)?;
    Some(format!(
        "forall bucket'key, bucket'i :: bucket'key in {groups} && 0 <= bucket'i < |{groups}[bucket'key]| ==> {groups}[bucket'key][bucket'i].{} in {index}",
        field.name
    ))
}
