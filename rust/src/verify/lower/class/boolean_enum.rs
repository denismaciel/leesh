//! Closed, plain Enum domains with exactly True and False, optionally None.
//! Enum members are always truthy. Their payloads are ordinary bool/Option<bool>.
use super::*;

#[derive(Debug, Clone)]
pub(in crate::verify::lower) struct BooleanMembers {
    yes: String,
    no: String,
    absent: Option<String>,
}

impl BooleanMembers {
    pub(in crate::verify::lower) fn detect(
        lowerer: &Lowerer,
        module: &str,
        class: &py::StmtClassDef,
    ) -> Option<Self> {
        if !lowerer.python_mode || !class.decorator_list.is_empty() || class.type_params.is_some() {
            return None;
        }
        let pm = lowerer.loader.get(module);
        let args = class.arguments.as_ref()?;
        if !args.keywords.is_empty() {
            return None;
        }
        let base = match args.args.as_slice() {
            [py::Expr::Name(n)]
                if pm
                    .imports
                    .get(n.id.as_str())
                    .is_some_and(|i| i.module == "enum" && i.name == "Enum") =>
            {
                n
            }
            [py::Expr::Attribute(a)] if a.attr.as_str() == "Enum" => {
                let n = a.value.as_name_expr()?;
                if !pm
                    .module_imports
                    .get(n.id.as_str())
                    .is_some_and(|m| m == "enum")
                {
                    return None;
                }
                n
            }
            _ => return None,
        };
        pm.require_unique(base.id.as_str()).ok()?;
        let (mut yes, mut no, mut absent) = (None, None, None);
        let mut names = HashSet::new();
        for stmt in &class.body {
            let (id, value) = match stmt {
                py::Stmt::Assign(a) if a.targets.len() == 1 => {
                    let slot = match a.value.as_ref() {
                        py::Expr::BooleanLiteral(b) if b.value => &mut yes,
                        py::Expr::BooleanLiteral(_) => &mut no,
                        py::Expr::NoneLiteral(_) => &mut absent,
                        _ => return None,
                    };
                    (a.targets[0].as_name_expr()?.id.as_str(), Some(slot))
                }
                py::Stmt::FunctionDef(f) => {
                    match f.decorator_list.as_slice() {
                        [] => {}
                        [d] if d.expression.as_name_expr()?.id.as_str() == "classmethod" => {
                            let line = pm.line_index.line_of(class.name.range().start().to_usize());
                            lowerer
                                .check_builtin(module, "classmethod", &LocalEnv::default(), line)
                                .ok()?;
                        }
                        _ => return None,
                    }
                    (f.name.as_str(), None)
                }
                _ if is_docstring_stmt(stmt) => continue,
                _ => return None,
            };
            let name = sanitize_ident(id);
            if id.starts_with('_')
                || matches!(id, "value" | "name" | "classmethod")
                || !names.insert(name.clone())
            {
                return None;
            }
            // Python aliases equal enum values. Never create distinct constructors for them.
            if let Some(slot) = value
                && slot.replace(name).is_some()
            {
                return None;
            }
        }
        Some(Self {
            yes: yes?,
            no: no?,
            absent,
        })
    }

    pub(in crate::verify::lower) fn value(&self, receiver: Expr) -> (Expr, Type) {
        let boolean = |value| {
            let literal = Expr::BoolLit(value);
            if self.absent.is_some() {
                Expr::Some(Box::new(literal))
            } else {
                literal
            }
        };
        let mut arms = vec![
            (MatchPattern::Ctor(self.yes.clone()), boolean(true)),
            (MatchPattern::Ctor(self.no.clone()), boolean(false)),
        ];
        let ty = if let Some(absent) = &self.absent {
            arms.push((MatchPattern::Ctor(absent.clone()), Expr::NoneLit));
            Type::Option(Box::new(Type::Bool))
        } else {
            Type::Bool
        };
        (
            Expr::Match {
                scrutinee: Box::new(receiver),
                arms,
            },
            ty,
        )
    }

    pub(in crate::verify::lower) fn construct(
        &self,
        name: &str,
        arg: Expr,
        ty: &Type,
    ) -> Option<Expr> {
        let member = |id: &str| Expr::EnumLit {
            enum_name: name.to_owned(),
            member: id.to_owned(),
        };
        let boolean = |test| Expr::If {
            cond: Box::new(test),
            then_br: Box::new(member(&self.yes)),
            else_br: Box::new(member(&self.no)),
        };
        match ty {
            Type::Bool => Some(boolean(arg)),
            Type::NoneOnly if arg == Expr::NoneLit => Some(member(self.absent.as_ref()?)),
            Type::Option(t) if **t == Type::Bool => {
                let binder = "enum'payload".to_string();
                Some(Expr::Match {
                    scrutinee: Box::new(arg),
                    arms: vec![
                        (
                            MatchPattern::CtorBind("Some".into(), binder.clone()),
                            boolean(Expr::Var(binder)),
                        ),
                        (
                            MatchPattern::Ctor("None".into()),
                            member(self.absent.as_ref()?),
                        ),
                    ],
                })
            }
            _ => None,
        }
    }
}
