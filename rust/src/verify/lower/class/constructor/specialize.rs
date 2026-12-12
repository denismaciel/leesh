//! Follow the concrete path through a frozen record's validators. Every branch
//! choice is also checked against the constructed value in Dafny. Unknown
//! conditions, reachable custom code, and changes of representation are refused.
use super::*;

mod numeric;
mod sequences;
use ruff_python_ast::visitor::{self, Visitor};

#[derive(Default)]
struct Scope {
    locals: HashSet<String>,
    unsupported: bool,
}

impl<'a> Visitor<'a> for Scope {
    fn visit_stmt(&mut self, stmt: &'a py::Stmt) {
        // A dead local binding still affects scope. Restrict statements with
        // implicit bindings even on paths excluded by constructor arguments.
        match stmt {
            py::Stmt::If(_)
            | py::Stmt::For(_)
            | py::Stmt::Assign(_)
            | py::Stmt::AnnAssign(_)
            | py::Stmt::Return(_)
            | py::Stmt::Raise(_)
            | py::Stmt::Assert(_)
            | py::Stmt::Expr(_)
            | py::Stmt::Pass(_) => visitor::walk_stmt(self, stmt),
            _ => self.unsupported = true,
        }
    }

    fn visit_expr(&mut self, expr: &'a py::Expr) {
        match expr {
            py::Expr::Yield(_) | py::Expr::YieldFrom(_) | py::Expr::Await(_) => {
                self.unsupported = true
            }
            py::Expr::Name(n) if n.ctx != py::ExprContext::Load => {
                self.locals.insert(n.id.to_string());
            }
            _ => visitor::walk_expr(self, expr),
        }
    }
}

struct Path<'a, 'b> {
    lowerer: &'a Lowerer,
    ctx: &'a mut GuardContext<'b>,
    args: &'a [Expr],
    steps: Vec<Step>,
    active: HashSet<String>,
    budget: usize,
}

impl<'a> GuardContext<'a> {
    pub(super) fn helper(&self, name: &str) -> Option<&'a py::StmtFunctionDef> {
        if name.starts_with("__") {
            return None;
        }
        let py::Stmt::ClassDef(class) = &self.module.stmts[self.meta.class_stmt_idx] else {
            return None;
        };
        let mut matching = class.body.iter().filter_map(|s| match s {
            py::Stmt::FunctionDef(f) if f.name.as_str() == name => Some(f),
            _ => None,
        });
        let helper = matching.next()?;
        if matching.next().is_some()
            || self.meta.fields.iter().any(|f| f.py_name == name)
            || class.body.iter().any(|s| match s {
                py::Stmt::Assign(a) => a
                    .targets
                    .iter()
                    .any(|t| matches!(t,py::Expr::Name(n) if n.id.as_str()==name)),
                py::Stmt::AnnAssign(a) => {
                    matches!(a.target.as_ref(),py::Expr::Name(n) if n.id.as_str()==name)
                }
                _ => false,
            })
        {
            return None;
        }
        Some(helper)
    }
}

// Parser maps and literal sequences have a known finite representation.
// A bare sequence parameter might refer to a user-defined iterable.
fn constructed_sequence(expr: &Expr) -> bool {
    match expr {
        Expr::NoneLit | Expr::SeqMap { .. } | Expr::SeqLit(_) => true,
        Expr::If {
            then_br, else_br, ..
        } => constructed_sequence(then_br) && constructed_sequence(else_br),
        Expr::Let { body, .. } | Expr::Assert { body, .. } | Expr::Some(body) => {
            constructed_sequence(body)
        }
        _ => false,
    }
}

impl Path<'_, '_> {
    fn value(&self, expr: &py::Expr) -> Option<&Expr> {
        let field = self.ctx.data_field(expr)?;
        let index = self
            .ctx
            .meta
            .fields
            .iter()
            .position(|f| f.py_name == field.py_name)?;
        self.args.get(index)
    }

    // Follow only unambiguous imports of the actual enum in the input type.
    fn enum_test(
        &self,
        scope: &Scope,
        left: &py::Expr,
        right: &py::Expr,
    ) -> Option<(bool, String)> {
        let Expr::EnumLit { enum_name, member } = self.value(left)? else {
            return None;
        };
        let (field, Type::Enum(ty)) = self.ctx.field(left)? else {
            return None;
        };
        let py::Expr::Attribute(a) = right else {
            return None;
        };
        let py::Expr::Name(base) = a.value.as_ref() else {
            return None;
        };
        let mut alias = base.id.as_str();
        if alias == "self" || scope.locals.contains(alias) || ty != enum_name {
            return None;
        }
        let meta = self.lowerer.enum_meta.get(ty)?;
        let mut module = self.ctx.module;
        let mut seen = HashSet::new();
        loop {
            module.require_unique(alias).ok()?;
            if !seen.insert((&module.module_name, alias)) {
                return None;
            }
            if let Some(idx) = module.classes.get(alias) {
                if module.module_name != meta.module || *idx != meta.class_stmt_idx {
                    return None;
                }
                break;
            }
            let import = module.imports.get(alias)?;
            module = self.lowerer.loader.modules.get(&import.module)?;
            alias = &import.name;
        }
        let py::Stmt::ClassDef(c) = &module.stmts[meta.class_stmt_idx] else {
            return None;
        };
        let [py::Expr::Name(base)] = c.bases() else {
            return None;
        };
        module.require_unique(base.id.as_str()).ok()?;
        let import = module.imports.get(base.id.as_str())?;
        if import.module != "enum"
            || !matches!(import.name.as_str(), "Enum" | "StrEnum")
            || !c.keywords().is_empty()
            || !c.decorator_list.is_empty()
            || c.type_params.is_some()
        {
            return None;
        }
        let mut names = HashSet::new();
        let mut values = HashSet::new();
        for stmt in &c.body {
            if is_docstring_stmt(stmt) {
                continue;
            }
            let py::Stmt::Assign(assign) = stmt else {
                return None;
            };
            let ([py::Expr::Name(name)], py::Expr::StringLiteral(raw)) =
                (assign.targets.as_slice(), assign.value.as_ref())
            else {
                return None;
            };
            let name = name.id.as_str();
            if name.starts_with('_')
                || name == "mro"
                || sanitize_ident(name) != name
                || !names.insert(name)
                || !values.insert(raw.value.to_str())
            {
                return None;
            }
        }
        let expected = a.attr.as_str();
        if !names.contains(expected) || !names.contains(member.as_str()) {
            return None;
        }
        Some((member == expected, format!("{field} == {ty}.{expected}")))
    }

    fn optional_annotation(&self, key: &str) -> Option<&py::Expr> {
        self.ctx.optional_annotation(key)
    }

    fn sequence_length(&mut self, expr: &py::Expr) -> Option<usize> {
        let length = self.literal_length(expr)?;
        let (name, Type::Option(ty)) = self.ctx.field(expr)? else {
            return None;
        };
        if !matches!(ty.as_ref(), Type::Seq(_)) {
            return None;
        }
        self.steps.push(Step::Check(format!(
            "{name}.Some? && |{name}.value| == {length}"
        )));
        Some(length)
    }

    // A read-only property is a separate scope. In particular a generator
    // over an empty input cannot evaluate its filters or projections.
    fn property(&mut self, attr: &py::ExprAttribute) -> Option<bool> {
        if !matches!(attr.value.as_ref(), py::Expr::Name(n) if n.id.as_str()=="self")
            || !self.ctx.unshadowed("property")
        {
            return None;
        }
        let name = attr.attr.as_str();
        let f = self.ctx.helper(name)?;
        let [decorator] = f.decorator_list.as_slice() else {
            return None;
        };
        if !self_only(f)
            || !matches!(&decorator.expression,py::Expr::Name(n) if n.id.as_str()=="property")
            || !self.active.insert(name.to_owned())
        {
            return None;
        }
        self.budget = self.budget.checked_sub(1)?;
        let mut body = f.body.as_slice();
        if body.first().is_some_and(is_docstring_stmt) {
            body = &body[1..];
        }
        let [py::Stmt::Return(r)] = body else {
            return None;
        };
        let expr = r.value.as_deref()?;
        if py::helpers::any_over_body(body, |e| {
            matches!(
                e,
                py::Expr::Named(_)
                    | py::Expr::Yield(_)
                    | py::Expr::YieldFrom(_)
                    | py::Expr::Await(_)
            )
        }) {
            return None;
        }
        let result = if let py::Expr::Call(call) = expr
            && let Some(n) = call.func.as_name_expr()
            && matches!(
                n.id.as_str(),
                "any" | "all" | "tuple" | "frozenset" | "list" | "set"
            )
            && self.ctx.unshadowed(n.id.as_str())
            && call.arguments.keywords.is_empty()
            && let [py::Expr::Generator(g)] = call.arguments.args.as_slice()
            && g.generators.iter().all(|c| !c.is_async)
        {
            let outer = &g.generators.first()?.iter;
            let py::Expr::BoolOp(b) = outer else {
                return None;
            };
            let [field, fallback] = b.values.as_slice() else {
                return None;
            };
            if b.op != py::BoolOp::Or
                || !(matches!(fallback, py::Expr::Tuple(t) if t.elts.is_empty())
                    || matches!(fallback, py::Expr::List(l) if l.elts.is_empty()))
                || !matches!(self.ctx.field(field)?.1, Type::Option(t) if matches!(t.as_ref(), Type::Seq(_)))
                || self.choose(&Scope::default(), &HashMap::new(), field)?
            {
                return None;
            }
            n.id.as_str() == "all"
        } else {
            self.choose(&Scope::default(), &HashMap::new(), expr)?
        };
        self.active.remove(name);
        Some(result)
    }

    fn choose(
        &mut self,
        scope: &Scope,
        filtered: &HashMap<String, Vec<i64>>,
        expr: &py::Expr,
    ) -> Option<bool> {
        let (outcome, predicate) = match expr {
            py::Expr::UnaryOp(u) if u.op == py::UnaryOp::Not => {
                return Some(!self.choose(scope, filtered, &u.operand)?);
            }
            py::Expr::BoolOp(b) => {
                let stop = b.op == py::BoolOp::Or;
                for child in &b.values {
                    if self.choose(scope, filtered, child)? == stop {
                        return Some(stop);
                    }
                }
                return Some(!stop);
            }
            py::Expr::Name(n) => return Some(!filtered.get(n.id.as_str())?.is_empty()),
            py::Expr::Call(call) => return self.finite_test(scope, filtered, call),
            py::Expr::Attribute(a) if self.ctx.data_field(expr).is_none() => {
                return self.property(a);
            }
            py::Expr::Attribute(_) => {
                let truth = match self.value(expr)? {
                    Expr::Some(_) => return Some(self.sequence_length(expr)? != 0),
                    Expr::NoneLit => {
                        let (name, Type::Option(_)) = self.ctx.field(expr)? else {
                            return None;
                        };
                        self.steps.push(Step::Check(format!("{name}.None?")));
                        return Some(false);
                    }
                    Expr::BoolLit(b) => *b,
                    Expr::StrLit(s) => !s.is_empty(),
                    Expr::SeqLit(v) => !v.is_empty(),
                    _ => return None,
                };
                (truth, self.ctx.test(expr)?)
            }
            py::Expr::Compare(c) => {
                let [left, right] = c.operands.as_ref() else {
                    return None;
                };
                let [op] = c.ops.as_ref() else { return None };
                if let (py::Expr::Call(call), py::Expr::NumberLiteral(n)) = (left, right)
                    && matches!(call.func.as_ref(),py::Expr::Name(n) if n.id.as_str()=="len")
                    && self.ctx.unshadowed("len")
                    && !scope.locals.contains("len")
                    && call.arguments.keywords.is_empty()
                    && let [arg] = call.arguments.args.as_ref()
                    && let py::Number::Int(num) = &n.value
                {
                    let length = if let py::Expr::Name(n) = arg {
                        filtered.get(n.id.as_str())?.len()
                    } else {
                        self.sequence_length(arg)?
                    };
                    let expected = num.to_string().parse::<usize>().ok()?;
                    return numeric::compare(length, *op, expected);
                }
                if let (py::Expr::Subscript(a), py::Expr::Subscript(b)) = (left, right) {
                    let lhs = numeric::item(filtered, a)?;
                    let rhs = numeric::item(filtered, b)?;
                    return numeric::compare(lhs, *op, rhs);
                }
                match (op, self.value(left)?, right) {
                    (py::CmpOp::In | py::CmpOp::NotIn, Expr::StrLit(s), py::Expr::Set(set)) => {
                        let (field, Type::Str) = self.ctx.field(left)? else {
                            return None;
                        };
                        let mut found = false;
                        for item in &set.elts {
                            let py::Expr::StringLiteral(raw) = item else {
                                return None;
                            };
                            found |= s == raw.value.to_str();
                        }
                        self.steps.push(Step::Check(format!(
                            "{field} == {}",
                            format_expr_for_spec(self.value(left)?)
                        )));
                        return Some(found == (*op == py::CmpOp::In));
                    }
                    (
                        py::CmpOp::Is | py::CmpOp::IsNot,
                        Expr::NoneLit | Expr::Some(_),
                        py::Expr::NoneLiteral(_),
                    ) => {
                        let absent = matches!(self.value(left)?, Expr::NoneLit);
                        (absent == (*op == py::CmpOp::Is), self.ctx.test(expr)?)
                    }
                    (
                        py::CmpOp::Eq | py::CmpOp::NotEq,
                        Expr::StrLit(s),
                        py::Expr::StringLiteral(lit),
                    ) => (
                        (s == lit.value.to_str()) == (*op == py::CmpOp::Eq),
                        self.ctx.test(expr)?,
                    ),
                    (
                        py::CmpOp::Eq | py::CmpOp::NotEq,
                        Expr::Some(v),
                        py::Expr::StringLiteral(lit),
                    ) => {
                        let Expr::StrLit(value) = v.as_ref() else {
                            return None;
                        };
                        let (field, Type::Option(t)) = self.ctx.field(left)? else {
                            return None;
                        };
                        if **t != Type::Str {
                            return None;
                        }
                        let result = (value == lit.value.to_str()) == (*op == py::CmpOp::Eq);
                        self.steps.push(Step::Check(format!(
                            "{field}.Some? && {field}.value == {}",
                            format_expr_for_spec(v)
                        )));
                        return Some(result);
                    }
                    (py::CmpOp::Is, Expr::EnumLit { .. }, _) => {
                        self.enum_test(scope, left, right)?
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        self.steps.push(Step::Check(if outcome {
            predicate
        } else {
            format!("!({predicate})")
        }));
        Some(outcome)
    }

    fn call(
        &mut self,
        scope: &Scope,
        filtered: &HashMap<String, Vec<i64>>,
        call: &py::ExprCall,
    ) -> Option<()> {
        let py::Expr::Attribute(method) = call.func.as_ref() else {
            return None;
        };
        let py::Expr::Name(receiver) = method.value.as_ref() else {
            return None;
        };
        if !call.arguments.keywords.is_empty() {
            return None;
        }
        if receiver.id.as_str() == "self" && call.arguments.args.is_empty() {
            let name = method.attr.as_str();
            let helper = self.ctx.helper(name)?;
            return self.method(helper);
        }
        let [py::Expr::Name(this), py::Expr::StringLiteral(key), rhs] =
            call.arguments.args.as_ref()
        else {
            return None;
        };
        if receiver.id.as_str() != "object"
            || method.attr.as_str() != "__setattr__"
            || this.id.as_str() != "self"
            || !self.ctx.unshadowed("object")
            || scope.locals.contains("object")
        {
            return None;
        }
        let key = key.value.to_str();
        if let py::Expr::If(choice) = rhs {
            let py::Expr::Compare(test) = choice.test.as_ref() else {
                return None;
            };
            let [field, py::Expr::NoneLiteral(_)] = test.operands.as_ref() else {
                return None;
            };
            if !matches!(test.ops.as_ref(), [py::CmpOp::IsNot])
                || self.ctx.data_field(field)?.py_name != key
                || !matches!(choice.orelse.as_ref(), py::Expr::NoneLiteral(_))
            {
                return None;
            }
            // If absent, no conversion is evaluated. Otherwise validate
            // both the origin of the sequence and the converter.
            if matches!(self.value(field)?, Expr::NoneLit) {
                self.choose(scope, filtered, &choice.test)?;
                return Some(());
            }
            if scope.locals.contains("tuple") || scope.locals.contains("frozendict") {
                return None;
            }
            let finite =
                self.literal_length(field).is_some() || constructed_sequence(self.value(field)?);
            if let Some((_, helper)) = freeze::mapping(&choice.body)
                && scope.locals.contains(helper)
            {
                return None;
            }
            return self
                .ctx
                .optional_freeze(key, choice, finite, &mut self.steps);
        }
        let py::Expr::Call(freeze) = rhs else {
            return None;
        };
        let py::Expr::Name(factory) = freeze.func.as_ref() else {
            return None;
        };
        let name = factory.id.as_str();
        if scope.locals.contains(name) || name == "self" {
            return None;
        }
        if self.ctx.freezes_same_value(key, rhs) {
            return Some(());
        }
        self.normalize_float(key, name, freeze)
    }

    // Keep only exact numeric literals and check every original field.
    fn filtered_numbers(&mut self, assign: &py::StmtAssign) -> Option<(String, Vec<i64>)> {
        let [py::Expr::Name(target)] = assign.targets.as_slice() else {
            return None;
        };
        let py::Expr::ListComp(comp) = assign.value.as_ref() else {
            return None;
        };
        let [genr] = comp.generators.as_slice() else {
            return None;
        };
        let py::Expr::Name(bound) = &genr.target else {
            return None;
        };
        let py::Expr::Tuple(fields) = &genr.iter else {
            return None;
        };
        let [py::Expr::Compare(filter)] = genr.ifs.as_slice() else {
            return None;
        };
        if genr.is_async
            || !matches!(filter.ops.as_ref(), [py::CmpOp::IsNot])
            || !matches!(filter.operands.as_ref(),[py::Expr::Name(n),py::Expr::NoneLiteral(_)] if n.id==bound.id)
            || !matches!(comp.elt.as_ref(),py::Expr::Name(n) if n.id==bound.id)
        {
            return None;
        }
        let mut values = Vec::new();
        for expr in &fields.elts {
            let (field, Type::Option(_)) = self.ctx.field(expr)? else {
                return None;
            };
            if matches!(self.value(expr)?, Expr::NoneLit) {
                self.steps.push(Step::Check(format!("{field}.None?")));
            } else {
                values.push(self.check_number(expr)?);
            }
        }
        Some((target.id.to_string(), values))
    }

    fn statements(
        &mut self,
        scope: &Scope,
        filtered: &mut HashMap<String, Vec<i64>>,
        body: &[py::Stmt],
    ) -> Option<bool> {
        for stmt in body {
            self.ctx.hook_line = self
                .ctx
                .module
                .line_index
                .line_of(stmt.range().start().to_usize());
            match stmt {
                py::Stmt::Expr(e) if !is_docstring_stmt(stmt) => {
                    let py::Expr::Call(call) = e.value.as_ref() else {
                        return None;
                    };
                    self.call(scope, filtered, call)?;
                }
                py::Stmt::Assign(a) => {
                    let (name, values) = self.filtered_numbers(a)?;
                    filtered.insert(name, values);
                }
                py::Stmt::If(branch) => {
                    let selected = if self.choose(scope, filtered, &branch.test)? {
                        Some(&branch.body)
                    } else {
                        let mut selected = None;
                        for clause in &branch.elif_else_clauses {
                            if let Some(test) = &clause.test
                                && !self.choose(scope, filtered, test)?
                            {
                                continue;
                            }
                            selected = Some(&clause.body);
                            break;
                        }
                        selected
                    };
                    if let Some(selected) = selected
                        && self.statements(scope, filtered, selected)?
                    {
                        return Some(true);
                    }
                }
                py::Stmt::Return(r)
                    if matches!(r.value.as_deref(), None | Some(py::Expr::NoneLiteral(_))) =>
                {
                    return Some(true);
                }
                py::Stmt::Assert(a) if a.msg.is_none() && scope.locals.is_empty() => {
                    self.steps.push(Step::Check(self.ctx.test(&a.test)?))
                }
                _ if is_docstring_stmt(stmt) => (),
                _ => return None,
            }
        }
        Some(false)
    }

    fn method(&mut self, f: &py::StmtFunctionDef) -> Option<()> {
        self.budget = self.budget.checked_sub(1)?;
        if !plain_method(f) || !self.active.insert(f.name.to_string()) {
            return None;
        }
        let mut scope = Scope::default();
        scope.visit_body(&f.body);
        if scope.unsupported || scope.locals.contains("self") {
            return None;
        }
        self.statements(&scope, &mut HashMap::new(), &f.body)?;
        self.active.remove(f.name.as_str());
        Some(())
    }
}

pub(super) fn steps(
    lowerer: &Lowerer,
    ctx: &mut GuardContext<'_>,
    hook: &py::StmtFunctionDef,
    value: &Expr,
) -> Option<Vec<Step>> {
    let Expr::DataclassCtor { args, .. } = value else {
        return None;
    };
    if args.len() != ctx.meta.fields.len() {
        return None;
    }
    let mut path = Path {
        lowerer,
        ctx,
        args,
        active: HashSet::new(),
        // Bound expansion of nested or repeatedly invoked validators.
        budget: 64,
        steps: Vec::new(),
    };
    path.method(hook)?;
    (!path.steps.is_empty()).then_some(path.steps)
}
