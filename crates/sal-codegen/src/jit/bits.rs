//! Integer-only bitwise operators, checked shifts and `rotateLeft` / `rotateRight`, `assert` /
//! `assertEq`, and the Phase 1.1.1 intrinsic call dispatch for Cranelift JIT and AOT lowering.
//!
//! Every value lives in its exact Cranelift width (`i8`..`i64`), so `ishl` / `sshr` / `ushr`
//! and `rotl` / `rotr` already have exact two's-complement semantics once the count is known
//! to satisfy `0 <= count < bit_width` (checked with one unsigned compare).

use super::checked::TrapSink;
use super::lower::FnLowerer;
use super::{ClifScalar, JitError};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, CallArg, Expr};
use sal_core::numeric::IntWidth;

/// Trap code of a failed `assert` / `assertEq` (AOT); the JIT reports it as a runtime trap.
const ASSERT_TRAP: TrapCode = match TrapCode::user(1) {
    Some(code) => code,
    None => TrapCode::INTEGER_OVERFLOW,
};

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// Branches to the backend trap path (AOT hardware trap, JIT sticky error + return) if `cond`.
    pub fn trap_if(&mut self, cond: Value, code: TrapCode) -> Result<(), JitError> {
        let (fn_name, ret_clif_ty) = (self.fn_name, self.ret_clif_ty());
        let mut trap = TrapSink { mode: self.env.mode, fn_name, ret_clif_ty, module: self.jit_module, builtins: self.builtins };
        trap.emit_trap_if(self.builder, cond, code)
            .map_err(|message| JitError::Lower { function: fn_name.to_string(), message })
    }

    /// True if `callee` names a builtin intrinsic rather than a user function.
    pub fn is_intrinsic(&self, callee: &str) -> bool {
        !self.env.func_ids.contains_key(callee)
    }

    /// Lowers `rotateLeft`, `rotateRight`, `arrayGet`, `arraySet`, `arrayLength`, `assert`
    /// and `assertEq`; `Ok(None)` when `callee` is none of them.
    // @sace-calls is_intrinsic
    // @sace-calls lower_rotate
    // @sace-calls lower_assert
    // @sace-calls lower_array_get
    // @sace-calls lower_array_set
    // @sace-calls lower_array_length
    // @sace-calls lower_p112_intrinsic
    pub fn lower_intrinsic_call(
        &mut self,
        callee: &str,
        args: &[CallArg],
        hint: Option<ClifScalar>,
    ) -> Result<Option<(Value, ClifScalar)>, JitError> {
        if !self.is_intrinsic(callee) {
            return Ok(None);
        }
        let lowered = match callee {
            "rotateLeft" | "rotateRight" => self.lower_rotate(callee == "rotateLeft", args, hint)?,
            "arrayGet" => self.lower_array_get(args)?,
            "arraySet" => self.lower_array_set(args)?,
            "arrayLength" => self.lower_array_length(args)?,
            "assert" | "assertEq" => self.lower_assert(callee, args)?,
            _ => return self.lower_p112_intrinsic(callee, args),
        };
        Ok(Some(lowered))
    }

    /// Evaluates both integer operands left to right; an untyped literal takes its sibling's type.
    fn lower_int_operands(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<ClifScalar>,
    ) -> Result<(Value, IntWidth, Value, IntWidth), JitError> {
        let hint = hint.filter(|h| matches!(h, ClifScalar::Int(_)));
        let (l, lt, r, rt) = if hint.is_none() && lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
            let (r, rt) = self.lower_scalar_expr(rhs)?;
            let (l, lt) = self.lower_scalar_expr_hint(lhs, Some(rt))?;
            (l, lt, r, rt)
        } else {
            let (l, lt) = self.lower_scalar_expr_hint(lhs, hint)?;
            let (r, rt) = self.lower_scalar_expr_hint(rhs, Some(lt))?;
            (l, lt, r, rt)
        };
        match (lt, rt) {
            (ClifScalar::Int(lw), ClifScalar::Int(rw)) => Ok((l, lw, r, rw)),
            _ => self.err(format!("bitwise operators require integer operands, got {lt:?} and {rt:?}")),
        }
    }

    /// Traps when a shift / rotate count is `< 0` or `>= bit_width` of the shifted value:
    /// reading the count as unsigned at its own width catches both cases in one compare.
    // @sace-calls trap_if
    fn trap_count_out_of_range(&mut self, count: Value, value_width: IntWidth) -> Result<(), JitError> {
        let bits = i64::from(value_width.bit_width());
        let oob = self.builder.ins().icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, count, bits);
        self.trap_if(oob, TrapCode::INTEGER_OVERFLOW)
    }

    /// `&`, `|`, `^`, `<<` and `>>` (arithmetic for signed, logical for unsigned widths).
    // @sace-calls lower_int_operands
    // @sace-calls trap_count_out_of_range
    pub fn lower_bitwise_op(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<ClifScalar>,
    ) -> Result<(Value, ClifScalar), JitError> {
        let (l, lw, r, rw) = self.lower_int_operands(lhs, rhs, hint)?;
        let val = match op {
            BinOp::Shl | BinOp::Shr => {
                self.trap_count_out_of_range(r, lw)?;
                match op {
                    BinOp::Shl => self.builder.ins().ishl(l, r),
                    _ if lw.is_signed() => self.builder.ins().sshr(l, r),
                    _ => self.builder.ins().ushr(l, r),
                }
            }
            _ if lw != rw => return self.err(format!("bitwise `{op}` operand widths differ: {lw:?} vs {rw:?}")),
            BinOp::BitAnd => self.builder.ins().band(l, r),
            BinOp::BitOr => self.builder.ins().bor(l, r),
            BinOp::BitXor => self.builder.ins().bxor(l, r),
            _ => return self.err(format!("`{op}` is not a bitwise operator")),
        };
        Ok((val, ClifScalar::Int(lw)))
    }

    /// `~x`: bitwise complement in the operand's exact width.
    pub fn lower_bit_not(&mut self, expr: &Expr, hint: Option<ClifScalar>) -> Result<(Value, ClifScalar), JitError> {
        let hint = hint.filter(|h| matches!(h, ClifScalar::Int(_)));
        let (val, scalar) = self.lower_scalar_expr_hint(expr, hint)?;
        if !matches!(scalar, ClifScalar::Int(_)) {
            return self.err(format!("`~` requires an integer operand, got {scalar:?}"));
        }
        Ok((self.builder.ins().bnot(val), scalar))
    }

    /// `rotateLeft(v, n)` / `rotateRight(v, n)`: checked count, then an exact-width rotate
    /// (`rotl` / `rotr` on `i8` / `i16` rotate within 8 / 16 bits). An untyped value literal
    /// takes the expected integer type (`let x: UInt8 = rotateLeft(1, 3)`).
    // @sace-calls trap_count_out_of_range
    fn lower_rotate(&mut self, left: bool, args: &[CallArg], hint: Option<ClifScalar>) -> Result<(Value, ClifScalar), JitError> {
        let [value, count] = args else {
            return self.err(format!("rotate expects 2 argument(s), got {}", args.len()));
        };
        let hint = hint.filter(|h| matches!(h, ClifScalar::Int(_)));
        let (v, vs) = self.lower_scalar_expr_hint(&value.expr, hint)?;
        let (c, cs) = self.lower_scalar_expr_hint(&count.expr, Some(vs))?;
        let (ClifScalar::Int(width), ClifScalar::Int(_)) = (vs, cs) else {
            return self.err(format!("rotate requires integer operands, got {vs:?} and {cs:?}"));
        };
        self.trap_count_out_of_range(c, width)?;
        let rotated = if left { self.builder.ins().rotl(v, c) } else { self.builder.ins().rotr(v, c) };
        Ok((rotated, vs))
    }

    /// `assert(cond)` traps when `cond` is false; `assertEq(a, b)` evaluates `a` then `b`
    /// exactly once and traps when they differ (structurally for aggregates).
    // @sace-calls trap_if
    // @sace-calls lower_assert_eq_value
    fn lower_assert(&mut self, callee: &str, args: &[CallArg]) -> Result<(Value, ClifScalar), JitError> {
        let ok = match args {
            [cond] if callee == "assert" => self.lower_scalar_expr(&cond.expr)?.0,
            [a, b] if callee == "assertEq" => self.lower_assert_eq_value(&a.expr, &b.expr)?,
            _ => return self.err(format!("`{callee}` called with {} argument(s)", args.len())),
        };
        let failed = self.builder.ins().icmp_imm_s(IntCC::Equal, ok, 0);
        self.trap_if(failed, ASSERT_TRAP)?;
        Ok((self.builder.ins().iconst(types::I64, 0), ClifScalar::Handle))
    }
}
