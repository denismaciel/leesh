//! Generate typed declarations shared by a module's accepted exports.
use super::{Check, DeclKindMeta, Program, Ty, Value};
use finilei_ir::MatchTag;
use std::collections::BTreeMap;

#[derive(Default, Clone)]
pub struct Model {
    declarations: BTreeMap<String, String>,
}

fn enum_variants(p: &Program, id: usize) -> Check<&[finilei_ir::VariantMeta]> {
    let decl = &p.declarations[id];
    let DeclKindMeta::Enum { variants } = &decl.kind else {
        return Err("expected enum".into());
    };
    if decl.opaque
        || !decl.type_parameters.is_empty()
        || variants.is_empty()
        || variants.iter().any(|v| !v.fields.is_empty())
    {
        return Err("expected fieldless enum".into());
    }
    Ok(variants)
}

impl Model {
    pub fn render(&self) -> String {
        let mut text = String::from(
            "from __future__ import annotations\nfrom dataclasses import dataclass\nfrom enum import Enum\n",
        );
        for decl in self.declarations.values() {
            text.push_str(decl);
        }
        text
    }

    pub fn enumeration(&mut self, p: &Program, id: usize) -> Check<String> {
        let members = enum_variants(p, id)?;
        let name = format!("FiniEnum{id}");
        self.declarations.entry(name.clone()).or_insert_with(|| {
            let mut def = format!("class {name}(Enum):\n");
            for v in members {
                def += &format!("    {} = '{}'\n", v.name, v.name);
            }
            def
        });
        Ok(name)
    }

    pub fn variant(&mut self, p: &Program, id: usize, index: u16) -> Check<String> {
        let name = self.enumeration(p, id)?;
        let member = &enum_variants(p, id)?[index as usize].name;
        Ok(format!("{name}.{member}"))
    }

    pub fn wrapper(&mut self, ctor: &str, field: &str, ty: &str) -> String {
        let name = format!("Fini{ctor}{}", ty.replace(" | ", "Or"));
        self.declarations.entry(name.clone()).or_insert_with(|| {
            let body = if field.is_empty() {
                "pass".into()
            } else {
                format!("{field}: {ty}")
            };
            format!("@dataclass(frozen=True)\nclass {name}:\n    {body}\n")
        });
        name
    }

    pub fn ty(&mut self, p: &Program, t: &Ty) -> Check<String> {
        match t {
            Ty::Str => Ok("str".into()),
            Ty::Int => Ok("int".into()),
            Ty::Bool => Ok("bool".into()),
            Ty::Named(id, args) if args.is_empty() => self.enumeration(p, *id),
            Ty::Option(inner) if !matches!(**inner, Ty::Option(_) | Ty::Result(..)) => {
                let ty = self.ty(p, inner)?;
                let some = self.wrapper("Some", "value", &ty);
                let none = self.wrapper("Nothing", "", "");
                Ok(format!("{some} | {none}"))
            }
            Ty::Result(ok, err) => {
                let (ok, err) = (self.ty(p, ok)?, self.ty(p, err)?);
                let a = self.wrapper("Ok", "value", &ok);
                let b = self.wrapper("Err", "error", &err);
                Ok(format!("{a} | {b}"))
            }
            _ => Err(format!("unsupported scalar {t:?}")),
        }
    }

    pub fn wrap(
        &mut self,
        p: &Program,
        result: &Ty,
        op: &finilei_ir::Op,
        value: Value,
    ) -> Check<Value> {
        use finilei_ir::Op;
        let (ctor, field, t) = match (op, result) {
            (Op::MakeOk, Ty::Result(ok, _)) => ("Ok", "value", ok),
            (Op::MakeErr, Ty::Result(_, err)) => ("Err", "error", err),
            (Op::MakeSome, Ty::Option(t)) => ("Some", "value", t),
            (Op::MakeSome, Ty::Result(ok, _)) if matches!(**ok, Ty::Option(_)) => {
                let Ty::Option(t) = ok.as_ref() else {
                    unreachable!()
                };
                ("Some", "value", t)
            }
            _ => return Err("unsupported intermediate wrapper".into()),
        };
        let ty = self.ty(p, t)?;
        let name = self.wrapper(ctor, field, &ty);
        Ok(Value::Code(format!("{name}({})", value.code()?)))
    }

    pub fn test(
        &mut self,
        p: &Program,
        tag: MatchTag,
        subject: &str,
        excluded: &[MatchTag],
    ) -> Check<Option<String>> {
        use MatchTag::*;
        let (cond, others) = match tag {
            Variant { decl, variant } => {
                let value = self.variant(p, decl, variant)?;
                let others = enum_variants(p, decl)?
                    .iter()
                    .enumerate()
                    .map(|(i, _)| Variant {
                        decl,
                        variant: i as u16,
                    })
                    .collect::<Vec<_>>();
                (format!("{subject} == {value}"), others)
            }
            Some | Nothing => {
                self.wrapper("Nothing", "", "");
                let neg = if tag == Some { "not " } else { "" };
                (
                    format!("{neg}isinstance({subject}, FiniNothing)"),
                    vec![Some, Nothing],
                )
            }
            _ => return Result::Err(format!("unsupported tag {tag:?}")),
        };
        // Failure of the final exhaustive arm leads to an empty VM stack.
        // Prune that edge only after every other tag has been excluded.
        Result::Ok((!others.iter().all(|t| *t == tag || excluded.contains(t))).then_some(cond))
    }
}
