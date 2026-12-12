//! Only the source of a synchronous traversal is exempt from the alias
//! check. A body, fallback or search argument can still leak or mutate it.
use super::*;

impl Uses<'_> {
    pub(super) fn traversal(&mut self, f: &py::StmtFor) {
        self.reject_capture = true;
        self.visit_expr(&f.target);
        self.visit_body(&f.body);
        self.reject_capture = false;
        self.visit_body(&f.orelse);
    }

    pub(super) fn eager_read(&mut self, call: &py::ExprCall) -> bool {
        if !call.arguments.keywords.is_empty() {
            return false;
        }
        let args = call.arguments.args.as_slice();
        let direct = matches!(args, [arg] if name(arg) == Some(self.container));
        if let py::Expr::Attribute(a) = call.func.as_ref() {
            if matches!(a.attr.as_str(), "index" | "count")
                && name(&a.value) == Some(self.container)
                && args.len() == 1
            {
                self.reject_capture = true;
                self.visit_arguments(&call.arguments);
                self.reject_capture = false;
                return true;
            }
            return direct
                && a.attr.as_str() == "join"
                && matches!(a.value.as_ref(), py::Expr::StringLiteral(_));
        }
        let Some(id) = name(&call.func).filter(|id| (self.builtin)(id)) else {
            return false;
        };
        // Scalar results and shallow snapshots never expose the original
        // container. Its nested values remain borrowed.
        if direct
            && matches!(
                id,
                "len" | "bool" | "list" | "tuple" | "set" | "frozenset" | "sorted"
            )
        {
            return true;
        }
        let (g, fallback) = match (id, args) {
            ("any" | "all", [py::Expr::Generator(g)]) => (g, None),
            ("next", [py::Expr::Generator(g), default]) => (g, Some(default)),
            _ => return false,
        };
        let [comp] = g.generators.as_slice() else {
            return false;
        };
        if comp.is_async || name(&comp.iter) != Some(self.container) {
            return false;
        }
        self.reject_capture = true;
        self.visit_expr(&comp.target);
        for test in &comp.ifs {
            self.visit_expr(test);
        }
        self.visit_expr(&g.elt);
        if let Some(value) = fallback {
            self.visit_expr(value);
        }
        self.reject_capture = false;
        true
    }
}
