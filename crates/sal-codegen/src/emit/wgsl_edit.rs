//! Lowering for `edit record.field` arguments. Core WGSL only lets a pointer to a whole
//! `var` be passed to a function, so such a call goes through a wrapper that copies the
//! field into a local, calls the callee, and writes the local back. A wrapper keeps the
//! call usable in any expression position without reordering evaluation.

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
        _ => Err(unsupported(TARGET, "`edit` argument that is not a variable or record field")),
    }
}

/// Register the wrapper for a call whose `fields` (argument index, root, path) edit record
/// fields, and return its name. The caller passes each root pointer in place of the field.
/// Call aliasing rules guarantee no two arguments share a root.
pub(super) fn edit_wrapper(
    sig: &FnSig,
    fields: &[(usize, &str, String)],
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
) -> Result<String, EmitError> {
    // The name encodes argument positions, root types and paths, so equal calls share it.
    let mut name = format!("sal_edit_{}", sig.name);
    let (mut params, mut args) = (Vec::new(), Vec::new());
    let (mut copy_in, mut copy_out) = (String::new(), String::new());
    for (idx, p) in sig.params.iter().enumerate() {
        let ty = wgsl_type(&p.ty, ctx)?;
        let arg = &p.name;
        if let Some((_, root, path)) = fields.iter().find(|field| field.0 == idx) {
            let root_ty = st.locals.get(*root).ok_or_else(|| unsupported(TARGET, format!("`edit` of unknown `{root}`")))?;
            let root_ty = wgsl_type(root_ty, ctx)?;
            let _ = write!(name, "_{idx}_{}{root_ty}", root_ty.len());
            for field in path.split('.').skip(1) {
                let _ = write!(name, "_{}{field}", field.len());
            }
            params.push(format!("{arg}: ptr<function, {root_ty}>"));
            let _ = writeln!(copy_in, "    var sal_field{idx}: {ty} = (*{arg}){path};");
            let _ = writeln!(copy_out, "    (*{arg}){path} = sal_field{idx};");
            args.push(format!("&sal_field{idx}"));
        } else {
            let pointer = p.mode == ParamMode::Edit;
            params.push(if pointer { format!("{arg}: ptr<function, {ty}>") } else { format!("{arg}: {ty}") });
            args.push(arg.clone());
        }
    }
    let call = format!("{}({})", sig.name, args.join(", "));
    let (ret, body) = if ctx.resolve_base(&sig.ret) == &TypeExpr::named("Unit") {
        (String::new(), format!("{copy_in}    {call};\n{copy_out}"))
    } else {
        let ty = wgsl_type(&sig.ret, ctx)?;
        (format!(" -> {ty}"), format!("{copy_in}    let sal_result: {ty} = {call};\n{copy_out}    return sal_result;\n"))
    };
    let code = format!("fn {name}({}){ret} {{\n{body}}}\n\n", params.join(", "));
    st.edit_wrappers.borrow_mut().insert(name.clone(), code);
    Ok(name)
}
