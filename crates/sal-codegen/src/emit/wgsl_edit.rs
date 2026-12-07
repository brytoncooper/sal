//! Lowering for `edit record.field` arguments. Core WGSL only lets a pointer to a whole
//! `var` be passed to a function, so such a call goes through a wrapper that copies the
//! field into a local, calls the callee, and writes the local back. A wrapper keeps the
//! call usable in any expression position without reordering evaluation.

use super::wgsl_wrappers::WrapperKey;
use super::{TARGET, WgslFnState, wgsl_type};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{Expr, FnSig, ParamMode, TypeExpr};
use std::fmt::Write as _;

/// Root variable and `.a.b` field path (empty for a whole variable) of an `edit` argument.
pub(super) fn edit_place(expr: &Expr) -> Result<(&str, String), EmitError> {
    match expr {
        Expr::Var(name, _) => Ok((name, String::new())),
        Expr::FieldAccess { base, field, .. } => {
            let (root, path) = edit_place(base)?;
            Ok((root, format!("{path}.{field}")))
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
    let mut stem = format!("sal_edit_{}", sig.name);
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
    let call = format!("{}({})", sig.name, args.join(", "));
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
