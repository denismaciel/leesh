//! Only the length is modeled. No encoded bytes escape into the bytes type.
use super::*;

fn literal(expr: &py::Expr) -> Option<&str> {
    expr.as_string_literal_expr().map(|s| s.value.to_str())
}

fn byte_order_mark(args: &py::Arguments) -> Option<i64> {
    let (mut encoding, mut errors) = match args.args.as_ref() {
        [] => (None, None),
        [name] => (Some(literal(name)?), None),
        [name, handler] => (Some(literal(name)?), Some(literal(handler)?)),
        _ => return None,
    };
    for kw in &args.keywords {
        match kw.arg.as_deref()? {
            "encoding" if encoding.is_none() => encoding = Some(literal(&kw.value)?),
            "errors" if errors.is_none() => errors = Some(literal(&kw.value)?),
            _ => return None,
        }
    }
    if errors.is_some_and(|mode| mode != "strict") {
        return None;
    }
    match encoding?.to_ascii_lowercase().replace('_', "-").as_str() {
        "utf-16-le" | "utf-16le" | "utf-16-be" | "utf-16be" => Some(0),
        "utf-16" | "utf16" | "u16" => Some(2),
        _ => None,
    }
}

impl Lowerer {
    pub(super) fn utf16_length(
        &mut self,
        module: &str,
        arg: &py::Expr,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<Expr>, VerifyError> {
        let py::Expr::Call(encode) = arg else {
            return Ok(None);
        };
        let py::Expr::Attribute(source) = encode.func.as_ref() else {
            return Ok(None);
        };
        if source.attr.as_str() != "encode" {
            return Ok(None);
        }
        let (text, ty) = self.lower_expr(module, &source.value, env, None)?;
        if ty != Type::Str {
            return Ok(None);
        }
        self.check_builtin(module, "len", env, line)?;
        self.check_helper_name(module, "len", encode.range())?;
        let bom = byte_order_mark(&encode.arguments).ok_or_else(|| {
            self.err_node(
                module,
                encode.range(),
                "encoded length requires a literal UTF-16 codec and strict errors",
            )
        })?;
        let length = Expr::Call {
            callee: "Py'Utf16Bytes".into(),
            args: vec![text],
        };
        Ok(Some(if bom == 0 {
            length
        } else {
            Expr::BinOp {
                op: BinOp::Add,
                left: Box::new(length),
                right: Box::new(Expr::IntLit(bom)),
            }
        }))
    }
}
