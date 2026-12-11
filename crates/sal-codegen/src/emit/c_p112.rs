//! Phase 1.1.2 C11 views and text: `Slice<T>` over scalar array elements lowers to a per-element
//! `struct { const T *base; int64_t len; }` (zero copy: `base` points into the viewed array),
//! whose typedef joins the preamble and the `--header` output, with bounds-checked `_sub` /
//! `_get` helpers that trap (or raise the fault flag) exactly like the native backends:
//! `subSlice` unless `0 <= lo <= hi <= len`, `sliceGet` unless `0 <= i < len`.
//!
//! `String` is a NUL-terminated UTF-8 `const char *`, so text compares bytewise through
//! `strcmp` (unsigned bytes, like every other backend), `stringLength` is `strlen` and
//! `stringByteAt` is bounds checked; literals with an embedded NUL fail closed.

#![forbid(unsafe_code)]

use super::c_expr::{CFnState, TARGET, c_type};
use super::c_p111::{c_array_parts, emit_seq, trap};
use super::c_runtime::CUses;
use super::c_seq::CSetup;
use super::super::p112_views::{render_view, require_view_place};
use super::super::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, TypeExpr};
use std::fmt::Write as _;

/// The bounds-checked helpers of view `name` over elements of C type `elem`
/// (`trap_sub` / `trap_get`: the target's trap statements for each helper).
fn c_view_helpers(name: &str, elem: &str, trap_sub: &str, trap_get: &str) -> String {
    format!(
        "static inline {name} {name}_sub({name} s, int64_t lo, int64_t hi) {{ if (lo < 0 || hi < lo || hi > s.len) {trap_sub} s.base += lo; s.len = hi - lo; return s; }}\n\
         static inline {elem} {name}_get({name} s, int64_t i) {{ if ((uint64_t)i >= (uint64_t)s.len) {trap_get} return s.base[i]; }}"
    )
}

/// `Slice<T>` over a scalar element: a per-element view struct whose typedef and bounds-checked
/// helpers join the preamble; every other generic type fails closed.
// @sace-calls c_view_helpers
// @sace-calls trap
pub fn c_generic_type(name: &str, args: &[TypeExpr], ctx: &EmitContext, uses: &mut CUses) -> Result<String, EmitError> {
    let scalar = |t: &TypeExpr| ctx.int_width(t).is_some() || matches!(ctx.resolve_base(t), TypeExpr::Named(n) if matches!(n.as_str(), "Bool" | "Float" | "Float64" | "Float32"));
    match (name, args) {
        ("Slice", [elem]) if scalar(elem) => {
            let et = c_type(elem, ctx, uses)?;
            let view = format!("sal_slice_{}", et.replace(' ', "_"));
            let (trap_sub, trap_get) = (trap(uses, 5, " s"), trap(uses, 5, &format!(" ({et})0")));
            uses.slice_typedefs.insert(format!("typedef struct {{ const {et} *base; int64_t len; }} {view};"));
            uses.p111_helpers.insert(c_view_helpers(&view, &et, &trap_sub, &trap_get));
            Ok(view)
        }
        ("Slice", _) => Err(unsupported(TARGET, "Slice views over non-scalar elements")),
        _ => Err(unsupported(TARGET, format!("generic type `{name}`"))),
    }
}

/// `asSlice` / `subSlice` / `sliceGet` / `sliceLength` over C11 view structs.
// @sace-calls c_array_parts
// @sace-calls emit_seq
// @sace-calls render_view
// @sace-calls require_int
// @sace-calls typed_or
// @sace-calls require_view_place
pub(super) fn c_view_call(callee: &str, args: &[CallArg], ctx: &EmitContext, st: &mut CFnState<'_>, uses: &mut CUses, setup: &mut CSetup) -> Result<String, EmitError> {
    let int = TypeExpr::named("Int");
    let Some((first, rest)) = args.split_first() else {
        return Err(unsupported(TARGET, format!("`{callee}` without operands")));
    };
    let first_ty = ctx
        .infer_expr_type(&first.expr, &st.locals)
        .ok_or_else(|| unsupported(TARGET, format!("`{callee}` on an untyped operand")))?;
    let (view_ty, len) = if callee == "asSlice" {
        require_view_place(TARGET, &first.expr)?;
        let (elem, size) = c_array_parts(&first_ty, ctx)?;
        (TypeExpr::Generic { name: "Slice".into(), args: vec![elem] }, size)
    } else {
        (first_ty.clone(), 0)
    };
    let view = c_type(&view_ty, ctx, uses)?;
    let index_tys: Vec<TypeExpr> = rest.iter().map(|a| ctx.typed_or(&a.expr, &int, &st.locals)).collect();
    let mut items: Vec<(&Expr, &TypeExpr)> = vec![(&first.expr, &first_ty)];
    for (arg, ty) in rest.iter().zip(&index_tys) {
        ctx.require_int(ty, TARGET, "slice index")?;
        items.push((&arg.expr, ty));
    }
    let ops = emit_seq(&items, ctx, st, uses, setup)?;
    let code = render_view(TARGET, callee, &ops, &view, len)
        .ok_or_else(|| unsupported(TARGET, format!("`{callee}` with {} operand(s)", args.len())))?;
    Ok(if matches!(callee, "subSlice" | "sliceGet") { setup.effect(code) } else { code })
}

/// A C string literal holding exactly the UTF-8 bytes of `s` (octal escapes for control and
/// non-ASCII bytes, `\?` against trigraphs); an embedded NUL fails closed, since every C
/// `String` operation would stop at it.
pub(super) fn c_str_lit(s: &str) -> Result<String, EmitError> {
    if s.contains('\0') {
        return Err(unsupported(TARGET, "String literal with an embedded NUL byte"));
    }
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' | b'\\' | b'?' => {
                out.push('\\');
                out.push(char::from(b));
            }
            0x20..=0x7e => out.push(char::from(b)),
            _ => {
                let _ = write!(out, "\\{b:03o}");
            }
        }
    }
    out.push('"');
    Ok(out)
}

/// `String` `==` / `!=` / `<` / `<=` / `>` / `>=`: `strcmp` orders by unsigned bytes, i.e.
/// UTF-8 byte-lexicographic order.
// @sace-calls emit_seq
pub(super) fn c_string_cmp(op: BinOp, lhs: &Expr, rhs: &Expr, ctx: &EmitContext, st: &mut CFnState<'_>, uses: &mut CUses, setup: &mut CSetup) -> Result<String, EmitError> {
    let text = TypeExpr::named("String");
    let tok = match op {
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        _ => return Err(unsupported(TARGET, format!("String operator `{op}`"))),
    };
    match emit_seq(&[(lhs, &text), (rhs, &text)], ctx, st, uses, setup)?.as_slice() {
        [l, r] => {
            uses.uses_memcpy = true;
            Ok(format!("(strcmp({l}, {r}) {tok} 0)"))
        }
        _ => Err(unsupported(TARGET, "String comparison operands")),
    }
}

/// `stringEquals` / `stringLength` / `stringByteAt` over UTF-8 `const char *` text (`<string.h>`
/// joins the preamble through `uses_memcpy`).
// @sace-calls emit_seq
// @sace-calls trap
// @sace-calls require_int
// @sace-calls typed_or
pub(super) fn c_text_call(callee: &str, args: &[CallArg], ctx: &EmitContext, st: &mut CFnState<'_>, uses: &mut CUses, setup: &mut CSetup) -> Result<String, EmitError> {
    let text = TypeExpr::named("String");
    let index = match (callee, args) {
        ("stringByteAt", [_, i]) => ctx.typed_or(&i.expr, &TypeExpr::named("Int"), &st.locals),
        _ => text.clone(),
    };
    if callee == "stringByteAt" {
        ctx.require_int(&index, TARGET, "string byte index")?;
    }
    let items: Vec<(&Expr, &TypeExpr)> = args.iter().enumerate().map(|(k, a)| (&a.expr, if k == 1 && callee == "stringByteAt" { &index } else { &text })).collect();
    let ops = emit_seq(&items, ctx, st, uses, setup)?;
    uses.uses_memcpy = true;
    match (callee, ops.as_slice()) {
        ("stringEquals", [a, b]) => Ok(format!("(strcmp({a}, {b}) == 0)")),
        ("stringLength", [s]) => Ok(format!("((int64_t)strlen({s}))")),
        ("stringByteAt", [s, i]) => {
            let fail = trap(uses, 5, " 0");
            uses.p111_helpers.insert(format!(
                "static inline int64_t sal_str_byte_at(const char *s, int64_t i) {{ if (i < 0 || (uint64_t)i >= (uint64_t)strlen(s)) {fail} return (int64_t)(unsigned char)s[i]; }}"
            ));
            Ok(setup.effect(format!("sal_str_byte_at({s}, (int64_t)({i}))")))
        }
        _ => Err(unsupported(TARGET, format!("`{callee}` with {} operand(s)", args.len()))),
    }
}
