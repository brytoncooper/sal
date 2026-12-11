//! Phase 1.1.1 C11 lowering: `break` / `continue` (a `goto` when a lowered `match`
//! `switch` sits between the `break` and its loop), exact-width bitwise operators,
//! checked shifts and rotates (count `0 <= n < bits`, no UB on promotion or signed
//! shifts), bounds-checked arrays, value-copy array locals, and assertions.

#![forbid(unsafe_code)]

use super::c_expr::{CFnState, TARGET, c_decl, c_type, emit_c_expr, strip_outer_parens};
use super::c_ops::c_ident;
use super::c_runtime::{CUses, c_width_suffix, c_width_type};
use super::c_seq::{COperand, CSetup, is_pure_c_literal};
use super::emit_c_stmt;
use super::super::p111_walk::is_loose;
use super::super::p112_views::{TEXT_CALLS, VIEW_CALLS};
use super::super::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, Span, Stmt, TypeExpr};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

/// Enclosing loops of the statement being emitted: `(label id, switch depth at entry, label used)`.
#[derive(Default)]
pub struct CLoops {
    stack: Vec<(usize, usize, bool)>,
    switch_depth: usize,
    next: usize,
}

impl CLoops {
    pub fn enter_switch(&mut self) {
        self.switch_depth += 1;
    }

    pub fn leave_switch(&mut self) {
        self.switch_depth = self.switch_depth.saturating_sub(1);
    }
}

pub(super) fn trap(uses: &mut CUses, code: u8, ret: &str) -> String {
    if uses.fault_flag {
        format!("{{ sal_fault = 1; sal_fault_code = {code}; return{ret}; }}")
    } else {
        uses.uses_abort = true;
        "abort();".to_string()
    }
}

fn unsigned_of(w: IntWidth) -> IntWidth {
    match w {
        IntWidth::Int8 | IntWidth::UInt8 => IntWidth::UInt8,
        IntWidth::Int16 | IntWidth::UInt16 => IntWidth::UInt16,
        IntWidth::Int32 | IntWidth::UInt32 => IntWidth::UInt32,
        IntWidth::Int64 | IntWidth::UInt64 => IntWidth::UInt64,
    }
}

/// Registers the checked `shl` / `shr` / `rotl` / `rotr` helper for a value and count width.
fn c_shift_helper(uses: &mut CUses, op: &str, w: IntWidth, cw: IntWidth) -> String {
    let name = format!("sal_{op}_{}_{}", c_width_suffix(w), c_width_suffix(cw));
    let (t, ct, ut) = (c_width_type(w), c_width_type(cw), c_width_type(unsigned_of(w)));
    let bits = w.bit_width();
    let neg = if cw.is_signed() { "n < 0 || " } else { "" };
    let body = match op {
        "shl" => format!("return ({t})({ut})((uint64_t)({ut})a << n);"),
        "shr" if w.is_signed() => format!("return ({t})(a < 0 ? ~(~a >> n) : a >> n);"),
        "shr" => format!("return ({t})(a >> n);"),
        "rotl" => format!("uint64_t u = ({ut})a; return ({t})({ut})((u << n) | (u >> (({bits} - n) % {bits})));"),
        _ => format!("uint64_t u = ({ut})a; return ({t})({ut})((u >> n) | (u << (({bits} - n) % {bits})));"),
    };
    let ov = trap(uses, 1, " 0");
    uses.p111_helpers.insert(format!("static inline {t} {name}({t} a, {ct} n) {{ if ({neg}n >= {bits}) {ov} {body} }}"));
    name
}

/// Registers the index check for a count width: traps unless `0 <= i < n`.
fn c_index_helper(uses: &mut CUses, cw: IntWidth) -> String {
    let name = format!("sal_idx_{}", c_width_suffix(cw));
    let ct = c_width_type(cw);
    let neg = if cw.is_signed() { "i < 0 || " } else { "" };
    let oob = trap(uses, 5, " 0");
    uses.p111_helpers.insert(format!(
        "static inline uint64_t {name}({ct} i, uint64_t n) {{ if ({neg}(uint64_t)i >= n) {oob} return (uint64_t)i; }}"
    ));
    name
}

/// Emits operands left to right, hoisting earlier ones when a later one has effects.
// @sace-calls sequence_operands
pub(super) fn emit_seq(
    items: &[(&Expr, &TypeExpr)],
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<Vec<String>, EmitError> {
    let mut vals = Vec::with_capacity(items.len());
    let mut ops = Vec::with_capacity(items.len());
    for &(expr, ty) in items {
        let (e0, s0) = (setup.effects, setup.stmts.len());
        vals.push(emit_c_expr(expr, Some(ty), ctx, st, uses, setup)?);
        let had_effect = setup.effects > e0 || setup.stmts.len() > s0;
        ops.push(COperand { ty: Some(ty), pos: setup.stmts.len(), had_effect, is_literal: is_pure_c_literal(expr), is_edit: false });
    }
    let _ = setup.sequence_operands(&mut vals, &ops, ctx, st, uses)?;
    Ok(vals)
}

// @sace-calls c_shift_helper
// @sace-calls typed_or
// @sace-calls require_int
pub fn emit_c_bitwise(
    (op, lhs, rhs): (BinOp, &Expr, &Expr),
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    let ty = ctx
        .binary_operand_type(op, lhs, rhs, expected, &st.locals)
        .ok_or_else(|| unsupported(TARGET, format!("untyped `{op}` operands")))?;
    let w = ctx.require_int(&ty, TARGET, "bitwise operator")?;
    let shift = matches!(op, BinOp::Shl | BinOp::Shr);
    let count_ty = if shift { ctx.typed_or(rhs, &ty, &st.locals) } else { ty.clone() };
    let cw = ctx.require_int(&count_ty, TARGET, "shift count")?;
    let vals = emit_seq(&[(lhs, &ty), (rhs, &count_ty)], ctx, st, uses, setup)?;
    let [l, r] = <[String; 2]>::try_from(vals).map_err(|_| unsupported(TARGET, "bitwise operands"))?;
    let sym = match op {
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        _ => {
            let name = c_shift_helper(uses, if op == BinOp::Shl { "shl" } else { "shr" }, w, cw);
            return Ok(setup.effect(format!("{name}({l}, {r})")));
        }
    };
    Ok(format!("(({})({l} {sym} {r}))", c_width_type(w)))
}

// @sace-calls require_int
pub fn emit_c_bit_not(
    inner: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    let hint = if inner.is_untyped_numeric() { expected.cloned() } else { None };
    let ty = hint
        .or_else(|| ctx.infer_expr_type(inner, &st.locals))
        .ok_or_else(|| unsupported(TARGET, "untyped `~` operand"))?;
    let w = ctx.require_int(&ty, TARGET, "`~`")?;
    let v = emit_c_expr(inner, Some(&ty), ctx, st, uses, setup)?;
    Ok(format!("(({})~{v})", c_width_type(w)))
}

/// Element type and length; C arrays of arrays cannot be assigned element-wise.
// @sace-calls array_parts
pub(super) fn c_array_parts(ty: &TypeExpr, ctx: &EmitContext) -> Result<(TypeExpr, usize), EmitError> {
    match ctx.array_parts(ty) {
        Some((elem, _)) if ctx.array_parts(&elem).is_some() => Err(unsupported(TARGET, "nested Array element access")),
        Some(parts) => Ok(parts),
        None => Err(unsupported(TARGET, format!("array operation on `{ty}`"))),
    }
}

// @sace-calls infer_array_lit
pub fn emit_c_array_lit(
    elements: &[Expr],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    let ty = expected
        .filter(|t| matches!(ctx.resolve_base(t), TypeExpr::Array { .. }))
        .cloned()
        .or_else(|| ctx.infer_array_lit(elements, &st.locals))
        .ok_or_else(|| unsupported(TARGET, "untyped array literal"))?;
    let (elem, size) = c_array_parts(&ty, ctx)?;
    if size != elements.len() || size == 0 {
        return Err(unsupported(TARGET, "array literal length mismatch"));
    }
    let items: Vec<(&Expr, &TypeExpr)> = elements.iter().map(|e| (e, &elem)).collect();
    let vals = emit_seq(&items, ctx, st, uses, setup)?;
    Ok(format!("({}[{size}]){{ {} }}", c_type(&elem, ctx, uses)?, vals.join(", ")))
}

/// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` and `assert` / `assertEq`.
// @sace-calls c_shift_helper
// @sace-calls c_index_helper
// @sace-calls c_array_parts
// @sace-calls typed_or
// @sace-calls rotate_type
// @sace-calls require_int
// @sace-calls bind
// @sace-calls c_view_call
// @sace-calls c_text_call
pub fn emit_c_p111_call(
    callee: &str,
    args: &[CallArg],
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Option<Result<String, EmitError>> {
    let int = TypeExpr::named("Int");
    let run = |st: &mut CFnState<'_>, uses: &mut CUses, setup: &mut CSetup| -> Result<String, EmitError> {
        match (callee, args) {
            ("rotateLeft" | "rotateRight", [value, count]) => {
                let ty = ctx.rotate_type(&value.expr, expected, &st.locals);
                let count_ty = ctx.typed_or(&count.expr, &ty, &st.locals);
                let (w, cw) = (ctx.require_int(&ty, TARGET, callee)?, ctx.require_int(&count_ty, TARGET, callee)?);
                let vals = emit_seq(&[(&value.expr, &ty), (&count.expr, &count_ty)], ctx, st, uses, setup)?;
                let name = c_shift_helper(uses, if callee == "rotateLeft" { "rotl" } else { "rotr" }, w, cw);
                Ok(setup.effect(format!("{name}({})", vals.join(", "))))
            }
            ("arrayGet" | "arraySet", [arr, index, rest @ ..]) => {
                let arr_ty = ctx
                    .infer_expr_type(&arr.expr, &st.locals)
                    .ok_or_else(|| unsupported(TARGET, format!("{callee} on unknown type")))?;
                let (elem, size) = c_array_parts(&arr_ty, ctx)?;
                let index_ty = ctx.typed_or(&index.expr, &int, &st.locals);
                let check = c_index_helper(uses, ctx.require_int(&index_ty, TARGET, "array index")?);
                let place = emit_c_expr(&arr.expr, None, ctx, st, uses, setup)?;
                let index = emit_c_expr(&index.expr, Some(&index_ty), ctx, st, uses, setup)?;
                let Some(value) = rest.first() else {
                    return Ok(setup.effect(format!("({place}[{check}({index}, {size}u)])")));
                };
                // Index, bounds check, then value: the check runs before the value's effects.
                let slot = setup.bind("uint64_t", format!("{check}({index}, {size}u)"), st);
                let value = emit_c_expr(&value.expr, Some(&elem), ctx, st, uses, setup)?;
                Ok(setup.effect(format!("({place}[{slot}] = {value})")))
            }
            ("assert" | "assertEq", [first, rest @ ..]) => {
                let cond = match rest {
                    [second] => {
                        let typed = if is_loose(&first.expr) { &second.expr } else { &first.expr };
                        let ty = ctx.infer_expr_type(typed, &st.locals);
                        if ty.as_ref().is_none_or(|t| ctx.int_width(t).is_none() && !ctx.is_decimal(t) && !matches!(ctx.resolve_base(t), TypeExpr::Named(n) if matches!(n.as_str(), "Bool" | "Float" | "Float64" | "Float32"))) {
                            return Err(unsupported(TARGET, "assertEq on non-scalar values"));
                        }
                        let (lhs, rhs) = (Box::new(first.expr.clone()), Box::new(second.expr.clone()));
                        Expr::Binary { op: BinOp::Eq, lhs, rhs, span: Span::default() }
                    }
                    _ => first.expr.clone(),
                };
                let c = emit_c_expr(&cond, Some(&TypeExpr::named("Bool")), ctx, st, uses, setup)?;
                let fail = trap(uses, 6, "");
                uses.p111_helpers.insert(format!("static inline void sal_assert(bool c) {{ if (!c) {fail} }}"));
                Ok(setup.effect(format!("sal_assert({})", strip_outer_parens(&c))))
            }
            (view, _) if VIEW_CALLS.contains(&view) => super::c_p112::c_view_call(view, args, ctx, st, uses, setup),
            (text, _) if TEXT_CALLS.contains(&text) => super::c_p112::c_text_call(text, args, ctx, st, uses, setup),
            _ => Err(unsupported(TARGET, format!("call to `{callee}`"))),
        }
    };
    (matches!(callee, "rotateLeft" | "rotateRight" | "arrayGet" | "arraySet" | "assert" | "assertEq") || VIEW_CALLS.contains(&callee) || TEXT_CALLS.contains(&callee))
        .then(|| run(st, uses, setup))
}

/// `arrayLength(a)`: the constant length; a non-place operand (e.g. an array literal with
/// calls) is still evaluated, left of a comma.
pub fn emit_c_array_length(
    arr: &Expr,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Result<String, EmitError> {
    let arr_ty = ctx.infer_expr_type(arr, &st.locals).ok_or_else(|| unsupported(TARGET, "arrayLength on unknown type"))?;
    let TypeExpr::Array { size, .. } = ctx.resolve_base(&arr_ty) else {
        return Err(unsupported(TARGET, "arrayLength on non-Array"));
    };
    if arr.place_path().is_some() {
        return Ok(format!("{size}LL"));
    }
    let value = emit_c_expr(arr, Some(&arr_ty), ctx, st, uses, setup)?;
    Ok(format!("((void)({value}), {size}LL)"))
}

fn c_sizeof(ty: &TypeExpr, ctx: &EmitContext, uses: &mut CUses) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Array { elem, size } => Ok(format!("({size}u * {})", c_sizeof(elem, ctx, uses)?)),
        _ => Ok(format!("sizeof({})", c_type(ty, ctx, uses)?)),
    }
}

/// `let` binding; arrays are declared then filled with `memcpy` (C arrays do not assign).
// @sace-calls flush
// @sace-calls c_sizeof
pub fn emit_c_let(
    out: &mut String,
    stmt: &Stmt,
    pad: &str,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let Stmt::Let { name, ty, value, .. } = stmt else { return Ok(()) };
    if let Some(t) = ty {
        let _ = c_decl(t, name, ctx, uses)?;
    }
    let mut setup = CSetup::default();
    let rhs = emit_c_expr(value, ty.as_ref(), ctx, st, uses, &mut setup)?;
    let var_ty = match ty {
        Some(t) => t.clone(),
        None => ctx
            .infer_expr_type(value, &st.locals)
            .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?,
    };
    let decl = c_decl(&var_ty, name, ctx, uses)?;
    setup.flush(out, pad);
    if matches!(ctx.resolve_base(&var_ty), TypeExpr::Array { .. }) {
        uses.uses_memcpy = true;
        let size = c_sizeof(&var_ty, ctx, uses)?;
        let _ = writeln!(out, "{pad}{decl}; memcpy({}, {rhs}, {size});", c_ident(name));
    } else {
        // Compiler temporaries (e.g. a monomorphized `withContext` context evaluated on the
        // `Ok` path for its effects only) may be unread.
        let unread = if name.starts_with("__sal_") { format!(" (void){};", c_ident(name)) } else { String::new() };
        let _ = writeln!(out, "{pad}{decl} = {rhs};{unread}");
    }
    st.record_ptrs.remove(name.as_str());
    st.scalar_ptrs.remove(name.as_str());
    st.locals.insert(name.clone(), var_ty);
    Ok(())
}

// @sace-calls flush
// @sace-calls c_sizeof
pub fn emit_c_assign(
    out: &mut String,
    target: &Expr,
    value: &Expr,
    pad: &str,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let target_ty = ctx.infer_expr_type(target, &st.locals);
    let mut setup = CSetup::default();
    let lhs = emit_c_expr(target, None, ctx, st, uses, &mut setup)?;
    let rhs = emit_c_expr(value, target_ty.as_ref(), ctx, st, uses, &mut setup)?;
    setup.flush(out, pad);
    match target_ty.as_ref().filter(|t| matches!(ctx.resolve_base(t), TypeExpr::Array { .. })) {
        Some(t) => {
            uses.uses_memcpy = true;
            let size = c_sizeof(t, ctx, uses)?;
            let _ = writeln!(out, "{pad}memmove({lhs}, {rhs}, {size});");
        }
        None => {
            let _ = writeln!(out, "{pad}{lhs} = {rhs};");
        }
    }
    Ok(())
}

/// `while`; a condition that needs setup statements re-runs them at the loop head.
// @sace-calls flush
// @sace-calls emit_c_stmt
pub fn emit_c_while(
    out: &mut String,
    cond: &Expr,
    body: &[Stmt],
    indent: usize,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let mut setup = CSetup::default();
    let c = emit_c_expr(cond, Some(&TypeExpr::named("Bool")), ctx, st, uses, &mut setup)?;
    if setup.stmts.is_empty() {
        let _ = writeln!(out, "{pad}while ({}) {{", strip_outer_parens(&c));
    } else {
        let _ = writeln!(out, "{pad}for (;;) {{");
        setup.flush(out, &format!("{pad}    "));
        let _ = writeln!(out, "{pad}    if (!({})) {{ break; }}", strip_outer_parens(&c));
    }
    let id = st.loops.next;
    st.loops.next += 1;
    st.loops.stack.push((id, st.loops.switch_depth, false));
    let saved = (st.locals.clone(), st.record_ptrs.clone(), st.scalar_ptrs.clone());
    for s in body {
        emit_c_stmt(out, s, indent + 4, ctx, st, uses)?;
    }
    (st.locals, st.record_ptrs, st.scalar_ptrs) = saved;
    let used = st.loops.stack.pop().is_some_and(|(_, _, used)| used);
    let _ = writeln!(out, "{pad}}}");
    if used {
        let _ = writeln!(out, "{pad}sal_brk{id}:;");
    }
    Ok(())
}

/// `continue` always targets the innermost loop; `break` from inside a `switch` uses `goto`.
pub fn emit_c_jump(out: &mut String, is_break: bool, pad: &str, st: &mut CFnState<'_>) -> Result<(), EmitError> {
    let depth = st.loops.switch_depth;
    let Some((id, entry_depth, used)) = st.loops.stack.last_mut() else {
        return Err(unsupported(TARGET, "`break` / `continue` outside a loop"));
    };
    if !is_break {
        let _ = writeln!(out, "{pad}continue;");
    } else if depth > *entry_depth {
        *used = true;
        let _ = writeln!(out, "{pad}goto sal_brk{id};");
    } else {
        let _ = writeln!(out, "{pad}break;");
    }
    Ok(())
}
