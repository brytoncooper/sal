//! Left-to-right operand sequencing and wildcard discard helpers for C11 emission.
//!
//! C11 leaves the evaluation order of function arguments, binary operands (other than
//! `&&`/`||`), and aggregate initializer lists unspecified. `CSetup` hoists earlier
//! operands into ordered temporary declarations whenever a multi-operand construct
//! contains calls, `edit` mutations, or trapping checked operations, while keeping
//! short-circuit `&&` / `||` branches 100% lazy.

use super::c_expr::{CFnState, TARGET, c_decl, emit_c_expr};
use super::c_ops::c_ident;
use super::c_runtime::CUses;
use super::super::{EmitContext, EmitError, resolve_ctor_field, unsupported};
use sal_core::ast::{CallArg, Expr, Field, TypeExpr, UnaryOp};
use std::fmt::Write as _;

#[derive(Default)]
pub struct CSetup {
    pub stmts: String,
    pub effects: usize,
}

pub struct COperand<'a> {
    pub ty: Option<&'a TypeExpr>,
    pub pos: usize,
    pub had_effect: bool,
    pub is_literal: bool,
    pub is_edit: bool,
}

pub fn is_pure_c_literal(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => true,
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
            matches!(inner.as_ref(), Expr::IntLit(..) | Expr::FloatLit(..))
        }
        Expr::UnitWrap { expr: inner, .. } => is_pure_c_literal(inner),
        _ => false,
    }
}

fn fresh_tmp(st: &mut CFnState<'_>) -> String {
    loop {
        let name = format!("sal_t{}", st.tmp_counter);
        st.tmp_counter += 1;
        if !st.locals.contains_key(&name) {
            return name;
        }
    }
}

impl CSetup {
    pub fn effect(&mut self, value: String) -> String {
        self.effects += 1;
        value
    }

    /// Binds `value` to a fresh `const c_ty` temporary after the setup so far.
    // @sace-calls fresh_tmp
    pub fn bind(&mut self, c_ty: &str, value: String, st: &mut CFnState<'_>) -> String {
        let tmp = fresh_tmp(st);
        let _ = writeln!(self.stmts, "const {c_ty} {tmp} = {value};");
        tmp
    }

    pub fn flush(&mut self, out: &mut String, pad: &str) {
        for line in self.stmts.lines() {
            let _ = writeln!(out, "{pad}{line}");
        }
        self.stmts.clear();
    }

    pub fn wrap_short_circuit(
        &mut self,
        is_and: bool,
        lhs: &str,
        rhs: &str,
        rhs_start: usize,
        st: &mut CFnState<'_>,
    ) -> String {
        let rhs_setup = self.stmts.split_off(rhs_start);
        let tmp = fresh_tmp(st);
        let _ = writeln!(self.stmts, "bool {tmp} = {lhs};");
        let guard = if is_and { tmp.clone() } else { format!("!{tmp}") };
        let _ = writeln!(self.stmts, "if ({guard}) {{");
        for line in rhs_setup.lines() {
            let _ = writeln!(self.stmts, "    {line}");
        }
        let _ = writeln!(self.stmts, "    {tmp} = {rhs};\n}}");
        tmp
    }

    fn hoist_at(
        &mut self,
        value: &mut String,
        ty: Option<&TypeExpr>,
        pos: usize,
        ctx: &EmitContext,
        st: &mut CFnState<'_>,
        uses: &mut CUses,
    ) -> Result<(), EmitError> {
        let ty = ty.ok_or_else(|| unsupported(TARGET, "untyped expression temp"))?;
        if matches!(ctx.resolve_base(ty), TypeExpr::Named(n) if n == "Unit") {
            return Ok(());
        }
        let tmp = fresh_tmp(st);
        let decl = c_decl(ty, &tmp, ctx, uses)?;
        let line = if matches!(ctx.resolve_base(ty), TypeExpr::Array { .. }) {
            uses.uses_memcpy = true;
            format!("{decl}; memcpy({tmp}, {value}, sizeof({tmp}));\n")
        } else {
            format!("{decl} = {value};\n")
        };
        self.stmts.insert_str(pos, &line);
        *value = tmp;
        Ok(())
    }

    pub fn sequence_operands(
        &mut self,
        values: &mut [String],
        ops: &[COperand<'_>],
        ctx: &EmitContext,
        st: &mut CFnState<'_>,
        uses: &mut CUses,
    ) -> Result<Vec<bool>, EmitError> {
        let mut hoisted = vec![false; ops.len()];
        if ops.len() < 2 {
            return Ok(hoisted);
        }
        let end = self.stmts.len();
        let Some(last) = ops.last() else {
            return Ok(hoisted);
        };
        let mut later_effect = last.had_effect;
        let mut later_non_lit = !last.is_literal && !last.is_edit;
        for i in (0..ops.len() - 1).rev() {
            let op = &ops[i];
            let needs_hoist = !op.is_edit
                && ((op.pos < end && !op.is_literal)
                    || (op.had_effect && later_non_lit)
                    || (!op.is_literal && later_effect));
            if needs_hoist {
                self.hoist_at(&mut values[i], op.ty, op.pos, ctx, st, uses)?;
                hoisted[i] = true;
            }
            later_effect |= op.had_effect;
            later_non_lit |= !op.is_literal && !op.is_edit;
        }
        Ok(hoisted)
    }
}

/// A record / variant constructor with an `Array` field. C cannot initialise an array member
/// from an array value, so this builds a zeroed temporary and stores each field in argument
/// order (`memcpy` for arrays); the result is a plain struct value, legal everywhere (`take`
/// arguments, `return`, nesting). `None` when no field is an array: a compound literal works.
/// `target` is `(C type, member prefix, tag)`, e.g. `("Shape", ".data.Box", Some(tag))`.
// @sace-calls fresh_tmp
pub fn emit_c_array_ctor(
    (c_ty, prefix, tag): (&str, &str, Option<&str>),
    args: &[CallArg],
    fields: &[Field],
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
    setup: &mut CSetup,
) -> Option<Result<String, EmitError>> {
    let is_array = |f: &Field| matches!(ctx.resolve_base(&f.ty), TypeExpr::Array { .. });
    if !fields.iter().any(is_array) {
        return None;
    }
    let mut run = || -> Result<String, EmitError> {
        uses.uses_memcpy = true;
        let tmp = fresh_tmp(st);
        let _ = writeln!(setup.stmts, "{c_ty} {tmp};\nmemset(&{tmp}, 0, sizeof({tmp}));");
        if let Some(tag) = tag {
            let _ = writeln!(setup.stmts, "{tmp}.tag = {tag};");
        }
        for (idx, arg) in args.iter().enumerate() {
            let field = resolve_ctor_field(arg, idx, fields)
                .ok_or_else(|| unsupported(TARGET, format!("unknown field in `{c_ty}` constructor")))?;
            let value = emit_c_expr(&arg.expr, Some(&field.ty), ctx, st, uses, setup)?;
            let member = format!("{tmp}{prefix}.{}", c_ident(&field.name));
            if is_array(field) {
                let _ = writeln!(setup.stmts, "memcpy({member}, {value}, sizeof({member}));");
            } else {
                let _ = writeln!(setup.stmts, "{member} = {value};");
            }
        }
        Ok(tmp)
    };
    Some(run())
}

pub fn emit_c_discard(
    out: &mut String,
    ty: Option<&TypeExpr>,
    value: &Expr,
    pad: &str,
    ctx: &EmitContext,
    st: &mut CFnState<'_>,
    uses: &mut CUses,
) -> Result<(), EmitError> {
    if let Some(t) = ty {
        let _ = c_decl(t, "sal_discard", ctx, uses)?;
    }
    let mut setup = CSetup::default();
    let rhs = emit_c_expr(value, ty, ctx, st, uses, &mut setup)?;
    setup.flush(out, pad);
    let inferred = ty.cloned().or_else(|| ctx.infer_expr_type(value, &st.locals));
    let is_unit = inferred
        .as_ref()
        .is_some_and(|t| matches!(ctx.resolve_base(t), TypeExpr::Named(n) if n == "Unit"));
    if is_unit {
        if !matches!(value, Expr::Var(v, _) if v == "Unit") {
            let _ = writeln!(out, "{pad}{rhs};");
        }
    } else {
        let _ = writeln!(out, "{pad}(void)({rhs});");
    }
    Ok(())
}
