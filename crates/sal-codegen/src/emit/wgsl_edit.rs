//! Lowering for `edit record.field` arguments. Core WGSL only lets a pointer to a whole
//! `var` be passed to a function, so such a call goes through a wrapper that copies the
//! field into a local, calls the callee, and writes the local back. A wrapper keeps the
//! call usable in any expression position without reordering evaluation.

use super::wgsl_wrappers::WrapperKey;
use super::{TARGET, WgslFnState, wgsl_type};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{Expr, FnSig, ParamMode, TypeExpr};
use std::fmt::Write as _;

pub(super) fn wgsl_ident(name: &str) -> String {
    match name {
        // WGSL 1.0 §15.1 keywords
        "alias" | "break" | "case" | "const" | "const_assert" | "continue" | "continuing"
        | "default" | "diagnostic" | "discard" | "else" | "enable" | "false" | "fn" | "for"
        | "if" | "let" | "loop" | "override" | "requires" | "return" | "struct" | "switch"
        | "true" | "var" | "while"
        // WGSL 1.0 §15.2 reserved words & Naga-reserved words
        | "NULL" | "Self" | "abstract" | "alignas" | "alignof" | "as" | "asm" | "async"
        | "auto" | "await" | "become" | "cast" | "catch" | "class" | "constexpr" | "crate"
        | "delete" | "do" | "enum" | "explicit" | "export" | "extends" | "extern" | "final"
        | "finally" | "friend" | "goto" | "impl" | "implements" | "import" | "in" | "inline"
        | "instanceof" | "interface" | "is" | "macro" | "match" | "mod" | "move" | "mut"
        | "mutable" | "namespace" | "new" | "nil" | "noexcept" | "null" | "nullptr"
        | "object" | "operator" | "package" | "priv" | "protected" | "pub" | "public"
        | "readonly" | "ref" | "register" | "restrict" | "self" | "signed" | "sizeof"
        | "static" | "static_assert" | "super" | "template" | "this" | "thread_local"
        | "throw" | "trait" | "try" | "type" | "typedef" | "typeid" | "typename" | "typeof"
        | "union" | "unsafe" | "unsigned" | "unsized" | "use" | "using" | "virtual" | "void"
        | "volatile" | "wgsl" | "where" | "writeonly" | "yield" => format!("sal_{name}"),
        _ => name.to_string(),
    }
}

/// Root variable and `.a.b` field path (empty for a whole variable) of an `edit` argument.
pub(super) fn edit_place(expr: &Expr) -> Result<(&str, String), EmitError> {
    match expr {
        Expr::Var(name, _) => Ok((name, String::new())),
        Expr::FieldAccess { base, field, .. } => {
            let (root, path) = edit_place(base)?;
            Ok((root, format!("{path}.{}", wgsl_ident(field))))
        }
        _ => Err(unsupported(
            TARGET,
            "`edit` argument that is not a variable or record field",
        )),
    }
}

/// Register the wrapper for a call whose `fields` (argument index, root, path) edit record
/// fields, and return its name. The caller passes each root pointer in place of the field.
/// Call aliasing rules guarantee no two arguments share a root.
// @sace-calls available_wrapper_name
// @sace-calls register_wrapper
pub(super) fn edit_wrapper(
    sig: &FnSig,
    fields: &[(usize, &str, String)],
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
) -> Result<String, EmitError> {
    let callee = wgsl_ident(&sig.name);
    let mut stem = format!("sal_edit_{callee}");
    let mut shape = Vec::with_capacity(fields.len());
    let mut wrappers = st.wrappers.borrow_mut();
    let (mut params, mut args) = (Vec::new(), Vec::new());
    let (mut copy_in, mut copy_out) = (String::new(), String::new());
    for (idx, p) in sig.params.iter().enumerate() {
        let ty = wgsl_type(&p.ty, ctx)?;
        let arg = wrappers.available_wrapper_name(&format!("sal_argument{idx}"));
        if let Some((_, root, path)) = fields.iter().find(|field| field.0 == idx) {
            let root_ty = st
                .locals
                .get(*root)
                .ok_or_else(|| unsupported(TARGET, format!("`edit` of unknown `{root}`")))?;
            let root_ty = wgsl_type(root_ty, ctx)?;
            let _ = write!(stem, "_{idx}_{}{root_ty}", root_ty.len());
            for field in path.split('.').skip(1) {
                let _ = write!(stem, "_{}{field}", field.len());
            }
            let temporary = wrappers.available_wrapper_name(&format!("sal_field{idx}"));
            let _ = writeln!(copy_in, "    var {temporary}: {ty} = (*{arg}){path};");
            let _ = writeln!(copy_out, "    (*{arg}){path} = {temporary};");
            params.push(format!("{arg}: ptr<function, {root_ty}>"));
            args.push(format!("&{temporary}"));
            shape.push((idx, root_ty, path.clone()));
        } else {
            let pointer = p.mode == ParamMode::Edit;
            params.push(if pointer {
                format!("{arg}: ptr<function, {ty}>")
            } else {
                format!("{arg}: {ty}")
            });
            args.push(arg);
        }
    }
    let call = format!("{callee}({})", args.join(", "));
    let (ret, body) = if ctx.resolve_base(&sig.ret) == &TypeExpr::named("Unit") {
        (String::new(), format!("{copy_in}    {call};\n{copy_out}"))
    } else {
        let ty = wgsl_type(&sig.ret, ctx)?;
        let result = wrappers.available_wrapper_name("sal_result");
        (
            format!(" -> {ty}"),
            format!("{copy_in}    let {result}: {ty} = {call};\n{copy_out}    return {result};\n"),
        )
    };
    let declaration = format!("({}){ret} {{\n{body}}}\n\n", params.join(", "));
    Ok(wrappers.register_wrapper(
        WrapperKey::Edit(sig.name.clone(), shape),
        &stem,
        &declaration,
    ))
}

#[cfg(test)]
mod tests {
    use super::wgsl_ident;
    use crate::{EmitTarget, emit_module};
    use sal_core::{check_module, parse_module};

    #[test]
    fn wgsl_keywords_and_reserved_words_escape_consistently() {
        assert_eq!(wgsl_ident("add"), "add");
        assert_eq!(wgsl_ident("active"), "active");
        assert_eq!(wgsl_ident("sal_fault"), "sal_fault");
        for kw in [
            "alias", "break", "case", "const", "const_assert", "continue", "continuing",
            "default", "diagnostic", "discard", "else", "enable", "false", "fn", "for", "if",
            "let", "loop", "override", "requires", "return", "struct", "switch", "true", "var",
            "while",
        ] {
            assert_eq!(wgsl_ident(kw), format!("sal_{kw}"));
        }
        let sal_valid_kws = [
            "default", "switch", "register", "restrict", "auto", "signed", "unsigned", "volatile",
            "goto", "sizeof", "static", "const", "self", "trait", "pub", "ref", "move", "loop",
            "yield", "delete", "export", "import", "new", "void", "typeof", "object", "in", "is",
            "class", "var", "fn", "struct", "discard", "enable", "alias", "const_assert",
            "diagnostic", "override",
        ];
        for kw in sal_valid_kws {
            assert_eq!(wgsl_ident(kw), format!("sal_{kw}"));
            let src = format!(
                "record KwBox\n  {kw}: Int32\nend\n\
                 function bump(edit v: Int32) returns Int32\n  effects none\ndo\n\
                   v = v + 1\n  return v\nend\n\
                 function {kw}({kw}: Int32, boxIn: KwBox) returns Int32\n  effects none\ndo\n\
                   let mut loc: Int32 = {kw} + boxIn.{kw}\n  return loc\nend\n\
                 function callEntry(x: Int32) returns Int32\n  effects none\ndo\n\
                   let mut {kw}: KwBox = KwBox({kw}: x)\n\
                   let a: Int32 = bump(edit {kw}.{kw})\n\
                   return a + {kw}(x, {kw})\nend\n"
            );
            let parsed = parse_module(&src);
            assert!(parsed.is_ok(), "parse failed for `{kw}`");
            let Ok(module) = parsed else { continue };
            assert!(check_module(&module).is_ok(), "check failed for `{kw}`");
            let emitted = emit_module(&module, EmitTarget::Wgsl);
            assert!(emitted.is_ok(), "emit WGSL failed for `{kw}`");
            let Ok(wgsl) = emitted else { continue };
            let esc = format!("sal_{kw}");
            assert!(wgsl.contains(&format!("    {esc}: i32,")), "missing struct field `{esc}`:\n{wgsl}");
            assert!(wgsl.contains(&format!("fn {esc}({esc}: i32, boxIn: KwBox) -> i32")), "missing fn/param `{esc}`:\n{wgsl}");
            assert!(wgsl.contains(&format!("var {esc}: KwBox = KwBox(x);")), "missing local `{esc}`:\n{wgsl}");
            assert!(wgsl.contains(&format!("(*sal_argument0).{esc}")), "missing edit wrapper field `{esc}`:\n{wgsl}");
        }
    }
}
