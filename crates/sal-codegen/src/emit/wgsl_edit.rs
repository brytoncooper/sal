//! Lowering for `edit record.field` arguments and operand sequencing in WGSL.
//! Core WGSL only lets a pointer to a whole `var` be passed to a function, so such a call
//! goes through a wrapper that copies the field into a local, calls the callee, and writes
//! the local back. `sequence_wgsl_operands` sequences multi-call and `edit`/read operands
//! into ordered `let` temporaries so evaluation order stays strictly left-to-right.

use super::wgsl_wrappers::WrapperKey;
use super::{TARGET, WgslFnState, WgslSetup, wgsl_type};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{Expr, FnSig, ParamMode, TypeExpr, UnaryOp};
use std::fmt::Write as _;

pub(super) struct WgslOperand<'a> {
    pub(super) ty: Option<&'a TypeExpr>,
    pub(super) pos: usize,
    pub(super) had_call: bool,
    pub(super) had_user_call: bool,
    pub(super) is_literal: bool,
    pub(super) is_edit: bool,
}

pub(super) fn is_pure_wgsl_literal(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => true,
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
            matches!(inner.as_ref(), Expr::IntLit(..) | Expr::FloatLit(..))
        }
        Expr::UnitWrap { expr: inner, .. } => is_pure_wgsl_literal(inner),
        _ => false,
    }
}

// @sace-calls capture_operand
pub(super) fn sequence_wgsl_operands(
    setup: &mut WgslSetup,
    values: &mut [String],
    ops: &[WgslOperand<'_>],
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
) -> Result<(), EmitError> {
    if ops.len() < 2 {
        return Ok(());
    }
    let end = setup.statements.len();
    let Some(last) = ops.last() else {
        return Ok(());
    };
    let mut later_call = last.had_call;
    let mut later_user_call = last.had_user_call;
    let mut later_non_lit = !last.is_literal && !last.is_edit;
    for i in (0..ops.len() - 1).rev() {
        let op = &ops[i];
        let needs_hoist = !op.is_edit
            && ((op.pos < end && !op.is_literal)
                || (op.had_call && later_call)
                || (op.had_user_call && later_non_lit)
                || (!op.is_literal && later_user_call));
        if needs_hoist {
            setup.capture_operand(&mut values[i], op.ty, op.pos, ctx, st)?;
        }
        later_call |= op.had_call;
        later_user_call |= op.had_user_call;
        later_non_lit |= !op.is_literal && !op.is_edit;
    }
    Ok(())
}

pub(super) fn wgsl_ident(name: &str) -> String {
    match name {
        // WGSL 1.0 §15.1 keywords
        "alias" | "break" | "case" | "const" | "const_assert" | "continue" | "continuing"
        | "default" | "diagnostic" | "discard" | "else" | "enable" | "false" | "fn" | "for"
        | "if" | "let" | "loop" | "override" | "requires" | "return" | "struct" | "switch"
        | "true" | "var" | "while"
        // WGSL 1.0 §15.2 reserved words & Naga-reserved words
        | "NULL" | "Self" | "abstract" | "alignas" | "alignof" | "as" | "asm" | "asm_fragment"
        | "async" | "attribute" | "auto" | "await" | "become" | "binding_array" | "cast"
        | "catch" | "class" | "co_await" | "co_return" | "co_yield" | "coherent"
        | "column_major" | "common" | "compile" | "compile_fragment" | "concept" | "const_cast"
        | "consteval" | "constexpr" | "constinit" | "crate" | "debugger" | "decltype"
        | "delete" | "demote" | "demote_to_helper" | "do" | "dynamic_cast" | "enum"
        | "explicit" | "export" | "extends" | "extern" | "external" | "fallthrough" | "filter"
        | "final" | "finally" | "friend" | "from" | "fxgroup" | "get" | "goto" | "groupshared"
        | "highp" | "impl" | "implements" | "import" | "in" | "inline" | "instanceof"
        | "interface" | "is" | "layout" | "lowp" | "macro" | "macro_rules" | "match"
        | "mediump" | "meta" | "mod" | "module" | "move" | "mut" | "mutable" | "namespace"
        | "new" | "nil" | "noexcept" | "noinline" | "nointerpolation" | "noperspective"
        | "null" | "nullptr" | "object" | "of" | "operator" | "package" | "packoffset"
        | "partition" | "pass" | "patch" | "pixelfragment" | "precise" | "precision"
        | "premerge" | "priv" | "protected" | "pub" | "public" | "readonly" | "ref"
        | "regardless" | "register" | "reinterpret_cast" | "require" | "resource"
        | "restrict" | "self" | "set" | "shared" | "signed" | "sizeof" | "smooth" | "snorm"
        | "static" | "static_assert" | "static_cast" | "std" | "subroutine" | "super"
        | "target" | "template" | "this" | "thread_local" | "throw" | "trait" | "try" | "type"
        | "typedef" | "typeid" | "typename" | "typeof" | "union" | "unless" | "unorm"
        | "unsafe" | "unsigned" | "unsized" | "use" | "using" | "varying" | "virtual" | "void"
        | "volatile" | "wgsl" | "where" | "with" | "writeonly" | "yield"
        // WGSL 1.0 predeclared scalar, vector, matrix, container, sampler & builtin names
        | "bool" | "i32" | "u32" | "f32" | "f16"
        | "vec2" | "vec3" | "vec4"
        | "vec2f" | "vec2i" | "vec2u" | "vec2h"
        | "vec3f" | "vec3i" | "vec3u" | "vec3h"
        | "vec4f" | "vec4i" | "vec4u" | "vec4h"
        | "mat2x2" | "mat2x3" | "mat2x4" | "mat3x2" | "mat3x3" | "mat3x4"
        | "mat4x2" | "mat4x3" | "mat4x4"
        | "mat2x2f" | "mat2x3f" | "mat2x4f" | "mat3x2f" | "mat3x3f" | "mat3x4f"
        | "mat4x2f" | "mat4x3f" | "mat4x4f"
        | "mat2x2h" | "mat2x3h" | "mat2x4h" | "mat3x2h" | "mat3x3h" | "mat3x4h"
        | "mat4x2h" | "mat4x3h" | "mat4x4h"
        | "array" | "atomic" | "ptr" | "sampler" | "sampler_comparison" | "bitcast" => {
            format!("sal_{name}")
        }
        other if other.starts_with("texture_") => format!("sal_{other}"),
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
/// Call aliasing rules only let arguments share a root through disjoint fields; those share
/// one root pointer, since WGSL rejects aliased pointer arguments.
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
    let mut roots: Vec<(&str, usize, String)> = Vec::new();
    for (idx, p) in sig.params.iter().enumerate() {
        let ty = wgsl_type(&p.ty, ctx)?;
        let arg = wrappers.available_wrapper_name(&format!("sal_argument{idx}"));
        if let Some((_, root, path)) = fields.iter().find(|field| field.0 == idx) {
            let root_ty = st
                .locals
                .get(*root)
                .ok_or_else(|| unsupported(TARGET, format!("`edit` of unknown `{root}`")))?;
            let mut root_ty = wgsl_type(root_ty, ctx)?;
            let shared = roots.iter().find(|r| r.0 == *root).map(|r| (r.1, r.2.clone()));
            let _ = write!(stem, "_{idx}_{}{root_ty}", root_ty.len());
            for field in path.split('.').skip(1) {
                let _ = write!(stem, "_{}{field}", field.len());
            }
            let temporary = wrappers.available_wrapper_name(&format!("sal_field{idx}"));
            let pointer = shared.as_ref().map_or(arg.as_str(), |s| s.1.as_str());
            let _ = writeln!(copy_in, "    var {temporary}: {ty} = (*{pointer}){path};");
            let _ = writeln!(copy_out, "    (*{pointer}){path} = {temporary};");
            if let Some((first, _)) = shared {
                let _ = write!(stem, "_s{first}");
                root_ty = format!("@{first}");
            } else {
                params.push(format!("{arg}: ptr<function, {root_ty}>"));
                roots.push((root, idx, arg.clone()));
            }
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
            "while", "bool", "i32", "u32", "f32", "f16", "vec2", "vec3", "vec4", "vec2f", "vec2i",
            "vec2u", "vec2h", "vec3f", "vec3i", "vec3u", "vec3h", "vec4f", "vec4i", "vec4u",
            "vec4h", "mat2x2", "mat2x3", "mat2x4", "mat3x2", "mat3x3", "mat3x4", "mat4x2",
            "mat4x3", "mat4x4", "mat2x2f", "mat3x3f", "mat4x4f", "mat2x2h", "mat4x4h", "array",
            "atomic", "ptr", "sampler", "sampler_comparison", "bitcast", "texture_1d",
            "texture_2d", "texture_2d_array", "texture_3d", "texture_cube", "texture_cube_array",
            "texture_multisampled_2d", "texture_storage_1d", "texture_storage_2d",
            "texture_storage_2d_array", "texture_storage_3d", "texture_depth_2d",
            "texture_depth_2d_array", "texture_depth_cube", "texture_depth_cube_array",
            "texture_depth_multisampled_2d", "texture_external",
        ] {
            assert_eq!(wgsl_ident(kw), format!("sal_{kw}"));
        }
        let sal_valid_kws = [
            "default", "switch", "register", "restrict", "auto", "signed", "unsigned", "volatile",
            "goto", "sizeof", "static", "const", "self", "trait", "pub", "ref", "move", "loop",
            "yield", "delete", "export", "import", "new", "void", "typeof", "object", "in", "is",
            "class", "var", "fn", "struct", "discard", "enable", "alias", "const_assert",
            "diagnostic", "override", "vec2", "vec3", "vec4", "vec2f", "vec3i", "vec4u", "mat4x4",
            "mat4x4f", "array", "atomic", "ptr", "sampler", "sampler_comparison", "f16", "f32",
            "i32", "u32", "bool", "texture_2d", "texture_storage_2d", "texture_depth_2d",
            "texture_external",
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

    #[test]
    fn wgsl_sequences_multi_call_and_edit_read_operands_left_to_right() {
        let src = "\
record Pair\n  a: Int32\n  b: Int32\nend\n\
function evalBump(edit ctr: Int32, d: Int32) returns Int32\n  effects none\ndo\n\
  ctr = ctr + d\n  return ctr\nend\n\
function prog15() returns Int32\n  effects none\ndo\n\
  let mut ctr: Int32 = 0\n\
  return evalBump(edit ctr, 10) + (evalBump(edit ctr, 20) * evalBump(edit ctr, 3))\nend\n\
function multiArg() returns Int32\n  effects none\ndo\n\
  let mut ctr: Int32 = 0\n\
  let a: Int32 = evalBump(edit ctr, 1) * 100 + evalBump(edit ctr, 2)\n\
  let b: Int32 = ctr + evalBump(edit ctr, 10)\n\
  let c: Int32 = evalBump(edit ctr, 5) + ctr\n\
  let mut other: Int32 = 0\n\
  let p: Pair = Pair(a: evalBump(edit ctr, 1), b: evalBump(edit other, 2))\n\
  return a + b + c + p.a + p.b\nend\n";
        let parsed = parse_module(src);
        assert!(parsed.is_ok(), "parse failed");
        let Ok(module) = parsed else { return };
        assert!(check_module(&module).is_ok());
        let emitted = emit_module(&module, EmitTarget::Wgsl);
        assert!(emitted.is_ok(), "emit WGSL failed");
        let Ok(wgsl) = emitted else { return };
        let p10 = wgsl.find("= evalBump(&ctr, 10);");
        let p20 = wgsl.find("= evalBump(&ctr, 20);");
        assert!(matches!((p10, p20), (Some(a), Some(b)) if a < b), "evalBump(10) must precede evalBump(20):\n{wgsl}");
        assert!(wgsl.contains("= evalBump(&ctr, 1);"), "first edit-call operand hoisted:\n{wgsl}");
        let (p1, p2) = (wgsl.find("evalBump(&ctr, 1)"), wgsl.find("evalBump(&ctr, 2)"));
        assert!(matches!((p1, p2), (Some(a), Some(b)) if a < b), "evalBump(1) must precede evalBump(2):\n{wgsl}");
        assert!(wgsl.contains("= ctr;\n"), "read before edit captured:\n{wgsl}");
        assert!(wgsl.contains("= evalBump(&ctr, 5);"), "edit before read hoisted:\n{wgsl}");
    }
}
