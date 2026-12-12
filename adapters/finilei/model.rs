//! Generate typed declarations shared by a module's accepted exports.
use super::{Check, DeclKindMeta, Program, Ty, Value, records};
use finilei_ir::MatchTag;
use std::collections::BTreeMap;

#[derive(Default, Clone)]
pub struct Model {
    visiting: std::collections::BTreeSet<usize>,
    declarations: BTreeMap<String, String>,
}

fn enum_variants(p: &Program, id: usize) -> Check<&[finilei_ir::VariantMeta]> {
    let decl = &p.declarations[id];
    let DeclKindMeta::Enum { variants } = &decl.kind else {
        return Err("unsupported struct model".into());
    };
    if decl.opaque || !decl.type_parameters.is_empty() || variants.is_empty() {
        return Err("unsupported enum".into());
    }
    Ok(variants)
}

impl Model {
    pub fn character_fold(&mut self, id: usize, ty: &str, step: &str) -> String {
        let name = format!("FiniFold{id}");
        self.declarations.entry(name.clone()).or_insert_with(|| {
            format!(
                "def {name}(text: str, initial: {ty}, /) -> {ty}:
    if len(text) == 0:
        return initial
    state = {name}(text[:len(text) - 1], initial)
    char = text[len(text) - 1]
    return {step}
"
            )
        });
        name
    }

    pub fn render(&self) -> String {
        let mut text = String::from(
            "from __future__ import annotations\nfrom dataclasses import dataclass\nfrom enum import Enum\n",
        );
        for decl in self.declarations.values() {
            text.push_str(decl);
        }
        text
    }

    // Represent data-carrying variants by distinct frozen records. All their
    // public constructors return the same union so callers can narrow on tags.
    fn payload(&mut self, p: &Program, id: usize) -> Check<String> {
        let variants = enum_variants(p, id)?;
        if !self.visiting.insert(id) {
            return Err("recursive enum".into());
        }
        let mut names = vec![];
        for (i, v) in variants.iter().enumerate() {
            let name = format!("FiniVariant{id}V{i}");
            if !self.declarations.contains_key(&name) {
                let mut def = format!("@dataclass(frozen=True)\nclass {name}:\n");
                if v.fields.is_empty() {
                    def += "    pass\n";
                }
                for (field, ty) in &v.fields {
                    if !records::identifier(field) {
                        return Err("unsupported field name".into());
                    }
                    def += &format!("    {field}: {}\n", self.ty(p, ty)?);
                }
                self.declarations.insert(name.clone(), def);
            }
            names.push(name);
        }
        self.visiting.remove(&id);
        Ok(names.join(" | "))
    }

    pub fn constructor(&mut self, p: &Program, id: usize, index: u16, name: &str) -> Check<String> {
        let ty = self.enumeration(p, id)?;
        let fields = &enum_variants(p, id)?[index as usize].fields;
        let mut params = vec![];
        let mut args = vec![];
        for (i, (_, t)) in fields.iter().enumerate() {
            if matches!(t, Ty::List(_)) {
                return Err("unconverted list in Python variant constructor".into());
            }
            params.push(format!("param{i}: {}", self.ty(p, t)?));
            args.push(format!("param{i}"));
        }
        if !params.is_empty() {
            params.push("/".into());
        }
        let value = self.variant(p, id, index, args)?;
        Ok(format!(
            "def {name}({}) -> {ty}:\n    return {value}\n",
            params.join(", ")
        ))
    }

    pub fn enumeration(&mut self, p: &Program, id: usize) -> Check<String> {
        let members = enum_variants(p, id)?;
        if members.iter().any(|v| !v.fields.is_empty()) {
            return self.payload(p, id);
        }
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

    pub fn variant(
        &mut self,
        p: &Program,
        id: usize,
        index: u16,
        args: Vec<String>,
    ) -> Check<String> {
        let name = self.enumeration(p, id)?;
        if name.starts_with("FiniVariant") {
            return Ok(format!("FiniVariant{id}V{index}({})", args.join(", ")));
        }
        let member = &enum_variants(p, id)?[index as usize].name;
        Ok(format!("{name}.{member}"))
    }

    pub fn wrapper(&mut self, ctor: &str, field: &str, ty: &str) -> String {
        let tag = ty
            .replace(" | ", "Or")
            .replace("tuple[", "List")
            .replace(", ...]", "End");
        let name = format!("Fini{ctor}{tag}");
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

    pub fn record(&mut self, p: &Program, id: usize) -> Check<String> {
        let name = format!("FiniRecord{id}");
        if self.declarations.contains_key(&name) {
            return Ok(name);
        }
        let fields = records::fields(p, id)?;
        if !self.visiting.insert(id) {
            return Err("recursive struct".into());
        }
        let mut def = format!("@dataclass(frozen=True)\nclass {name}:\n");
        if fields.is_empty() {
            def += "    pass\n";
        }
        let mut names = std::collections::BTreeSet::new();
        for (field, ty) in fields {
            if !records::identifier(field) || !names.insert(field) {
                return Err("unsupported or ambiguous struct field".into());
            }
            def += &format!("    {field}: {}\n", self.ty(p, ty)?);
        }
        self.visiting.remove(&id);
        self.declarations.insert(name.clone(), def);
        Ok(name)
    }

    pub fn struct_constructor(&mut self, p: &Program, id: usize, name: &str) -> Check<String> {
        let public = &p.modules[&p.entry];
        if !records::identifier(name)
            || name.starts_with("Fini")
            || matches!(
                name,
                "Some"
                    | "Nothing"
                    | "Ok"
                    | "Err"
                    | "Enum"
                    | "dataclass"
                    | "bool"
                    | "str"
                    | "int"
                    | "len"
                    | "all"
                    | "isinstance"
            )
            || public.functions.contains_key(name)
            || public.variants.contains_key(name)
            || public.capabilities.contains_key(name)
            || !p.declarations[id].public
        {
            return Err("unsupported struct constructor".into());
        }
        let record = self.record(p, id)?;
        let mut params = vec![];
        let mut args = vec![];
        for (field, ty) in records::fields(p, id)? {
            // The Python dataclass constructor stores its argument verbatim.
            // Only VM-produced records guarantee tuple-valued list fields.
            if matches!(ty, Ty::List(_)) {
                return Err("unconverted list in Python struct constructor".into());
            }
            if field == &record {
                return Err("shadowed struct constructor".into());
            }
            params.push(format!("{field}: {}", self.ty(p, ty)?));
            args.push(field.as_str());
        }
        Ok(format!(
            "def {name}({}) -> {record}:\n    return {record}({})\n",
            params.join(", "),
            args.join(", ")
        ))
    }

    pub fn ty(&mut self, p: &Program, t: &Ty) -> Check<String> {
        match t {
            Ty::Str => Ok("str".into()),
            Ty::Int => Ok("int".into()),
            Ty::Bool => Ok("bool".into()),
            Ty::List(inner) if matches!(**inner, Ty::Int | Ty::Str | Ty::Bool | Ty::Named(..)) => {
                Ok(format!("tuple[{}, ...]", self.ty(p, inner)?))
            }
            Ty::Named(id, args) if args.is_empty() => match p.declarations[*id].kind {
                DeclKindMeta::Struct { .. } => self.record(p, *id),
                DeclKindMeta::Enum { .. } => self.enumeration(p, *id),
            },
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
                let ty = self.enumeration(p, decl)?;
                let cond = if ty.starts_with("FiniVariant") {
                    format!("isinstance({subject}, FiniVariant{decl}V{variant})")
                } else {
                    format!("{subject} == {}", self.variant(p, decl, variant, vec![])?)
                };
                let others = enum_variants(p, decl)?
                    .iter()
                    .enumerate()
                    .map(|(i, _)| Variant {
                        decl,
                        variant: i as u16,
                    })
                    .collect::<Vec<_>>();
                (cond, others)
            }
            ListExact(n) => return Result::Ok(Option::Some(format!("len({subject}) == {n}"))),
            ListAtLeast(0) => return Result::Ok(Option::None),
            ListAtLeast(n) => return Result::Ok(Option::Some(format!("len({subject}) >= {n}"))),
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
