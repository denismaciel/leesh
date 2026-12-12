//! Keep encoding and hashing together. Neither the intermediate bytes nor
//! the mutable hash object can escape into Leesh's abstract bytes model.
use super::*;

impl Lowerer {
    pub(super) fn sha256_hex(
        &mut self,
        module: &str,
        call: &py::ExprCall,
        env: &LocalEnv,
        line: usize,
    ) -> Result<Option<(Expr, Type)>, VerifyError> {
        let py::Expr::Attribute(hex) = call.func.as_ref() else {
            return Ok(None);
        };
        if hex.attr.as_str() != "hexdigest" {
            return Ok(None);
        }
        let pm = self.loader.get(module);
        let Some(hash) = hex.value.as_call_expr() else {
            return Ok(None);
        };
        if !pm.imported_call(&hash.func, env, "hashlib", "sha256") {
            return Ok(None);
        }
        let unsupported = || {
            VerifyError::new(format!(
                "line {line}: expected hashlib.sha256(text.encode('utf-8')).hexdigest()"
            ))
        };
        let binding = match hash.func.as_ref() {
            py::Expr::Name(n) => n,
            py::Expr::Attribute(a) => a.value.as_name_expr().ok_or_else(unsupported)?,
            _ => return Err(unsupported()),
        };
        pm.require_unique(binding.id.as_str())?;
        let [py::Expr::Call(encode)] = hash.arguments.args.as_ref() else {
            return Err(unsupported());
        };
        let py::Expr::Attribute(source) = encode.func.as_ref() else {
            return Err(unsupported());
        };
        let utf8 = match encode.arguments.args.as_ref() {
            [] => true,
            [py::Expr::StringLiteral(name)] => matches!(
                name.value.to_str().to_ascii_lowercase().as_str(),
                "utf8" | "utf-8" | "utf_8"
            ),
            _ => false,
        };
        if !call.arguments.args.is_empty()
            || !call.arguments.keywords.is_empty()
            || !hash.arguments.keywords.is_empty()
            || source.attr.as_str() != "encode"
            || !encode.arguments.keywords.is_empty()
            || !utf8
        {
            return Err(unsupported());
        }
        let (text, ty) = self.lower_expr(module, &source.value, env, None)?;
        if ty != Type::Str {
            return Err(unsupported());
        }
        Ok(Some((
            Expr::Call {
                callee: "Py'Sha256Hex".into(),
                args: vec![text],
            },
            Type::Str,
        )))
    }
}
