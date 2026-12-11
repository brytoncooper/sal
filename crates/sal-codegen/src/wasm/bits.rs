//! Integer bitwise operators, checked shifts and `rotateLeft` / `rotateRight`, `assert` /
//! `assertEq`, and the Phase 1.1.1 intrinsic call dispatch for WebAssembly 1.0.
//!
//! Narrow integers live canonically in `i32` (sign-extended for signed, zero-extended for
//! unsigned widths): `&`, `|`, `^` and right shifts preserve that form, while `<<`, `~` and the
//! 8/16-bit rotates re-canonicalise with [`emit_narrow_mask`]. Shift / rotate counts trap when
//! `< 0` or `>= bit_width` with one unsigned compare of the count at its own width.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::lower::WasmEmitter;
use super::numeric::{WasmScalar, emit_narrow_mask, wasm_val_type};
use super::WasmError;
use sal_core::ast::{BinOp, CallArg, Expr};
use sal_core::numeric::IntWidth;

const fn int_val_type(w: IntWidth) -> ValType {
    wasm_val_type(WasmScalar::Int(w))
}

impl WasmEmitter<'_> {
    /// True if `callee` names a builtin intrinsic rather than a user or extern function.
    pub fn is_wasm_intrinsic(&self, callee: &str) -> bool {
        !self.env.fns.contains_key(callee) && !self.env.extern_fns.contains_key(callee)
    }

    /// Lowers `rotateLeft`, `rotateRight`, `arrayGet`, `arraySet`, `arrayLength`, `assert` and
    /// `assertEq` (the `Unit` ones push `i64 0`); `Ok(None)` when `callee` is none of them.
    // @sace-calls is_wasm_intrinsic
    // @sace-calls emit_rotate
    // @sace-calls emit_assert
    // @sace-calls emit_array_get
    // @sace-calls emit_array_set
    // @sace-calls emit_array_length
    // @sace-calls emit_view_scalar
    pub fn emit_intrinsic_call(
        &mut self,
        callee: &str,
        args: &[CallArg],
        hint: Option<WasmScalar>,
    ) -> Result<Option<WasmScalar>, WasmError> {
        if !self.is_wasm_intrinsic(callee) {
            return Ok(None);
        }
        let scalar = match callee {
            "rotateLeft" | "rotateRight" => self.emit_rotate(callee == "rotateLeft", args, hint)?,
            "arrayGet" => self.emit_array_get(args)?,
            "arraySet" => self.emit_array_set(args)?,
            "arrayLength" => self.emit_array_length(args)?,
            "assert" | "assertEq" => self.emit_assert(callee, args)?,
            _ => return self.emit_view_scalar(callee, args),
        };
        Ok(Some(scalar))
    }

    /// Pushes both integer operands left to right; an untyped literal takes its sibling's type.
    fn emit_int_operands(&mut self, lhs: &Expr, rhs: &Expr, hint: Option<WasmScalar>) -> Result<(IntWidth, IntWidth), WasmError> {
        let hint = hint.filter(|h| matches!(h, WasmScalar::Int(_)));
        let lhs_hint = if hint.is_none() && lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
            self.infer_scalar_of(rhs)
        } else {
            hint
        };
        let lt = self.emit_expr_hint(lhs, lhs_hint)?;
        let rt = self.emit_expr_hint(rhs, Some(lt))?;
        match (lt, rt) {
            (WasmScalar::Int(lw), WasmScalar::Int(rw)) => Ok((lw, rw)),
            _ => self.fail(format!("bitwise operators require integer operands, got {lt:?} and {rt:?}")),
        }
    }

    /// Pops a shift / rotate count, traps unless `0 <= count < bit_width(value_width)`, and
    /// returns a local holding the count in the shifted value's representation.
    fn store_checked_count(&mut self, count_width: IntWidth, value_width: IntWidth) -> Result<u32, WasmError> {
        let (cvty, vvty) = (int_val_type(count_width), int_val_type(value_width));
        let count = self.fresh_local(cvty);
        self.code.local_set(count);
        self.code.local_get(count);
        let bits = value_width.bit_width();
        if cvty == ValType::I64 {
            self.code.i64_const(i64::from(bits));
            self.code.op(0x5A);
        } else {
            self.code.i32_const(i32::try_from(bits).unwrap_or(i32::MAX));
            self.code.op(0x4F);
        }
        trap_if_top(&mut self.code);
        if cvty == vvty {
            return Ok(count);
        }
        self.code.local_get(count);
        self.code.op(if vvty == ValType::I64 { 0xAD } else { 0xA7 });
        let converted = self.fresh_local(vvty);
        self.code.local_set(converted);
        Ok(converted)
    }

    /// `&`, `|`, `^`, `<<` and `>>` (arithmetic for signed, logical for unsigned widths).
    // @sace-calls emit_int_operands
    // @sace-calls store_checked_count
    pub fn emit_bitwise_op(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, hint: Option<WasmScalar>) -> Result<WasmScalar, WasmError> {
        let (lw, rw) = self.emit_int_operands(lhs, rhs, hint)?;
        let wide = int_val_type(lw) == ValType::I64;
        let pick = |narrow: u8, wide_op: u8| if wide { wide_op } else { narrow };
        let opcode = match op {
            BinOp::Shl | BinOp::Shr => {
                let count = self.store_checked_count(rw, lw)?;
                self.code.local_get(count);
                match op {
                    BinOp::Shl => pick(0x74, 0x86),
                    _ if lw.is_signed() => pick(0x75, 0x87),
                    _ => pick(0x76, 0x88),
                }
            }
            _ if lw != rw => return self.fail(format!("bitwise `{op}` operand widths differ: {lw:?} vs {rw:?}")),
            BinOp::BitAnd => pick(0x71, 0x83),
            BinOp::BitOr => pick(0x72, 0x84),
            BinOp::BitXor => pick(0x73, 0x85),
            _ => return self.fail(format!("`{op}` is not a bitwise operator")),
        };
        self.code.op(opcode);
        if matches!(op, BinOp::Shl) {
            emit_narrow_mask(&mut self.code, lw);
        }
        Ok(WasmScalar::Int(lw))
    }

    /// `~x`: bitwise complement in the operand's exact width.
    pub fn emit_bit_not(&mut self, expr: &Expr, hint: Option<WasmScalar>) -> Result<WasmScalar, WasmError> {
        let scalar = self.emit_expr_hint(expr, hint.filter(|h| matches!(h, WasmScalar::Int(_))))?;
        let WasmScalar::Int(width) = scalar else {
            return self.fail(format!("`~` requires an integer operand, got {scalar:?}"));
        };
        if int_val_type(width) == ValType::I64 {
            self.code.i64_const(-1);
            self.code.op(0x85);
        } else {
            self.code.i32_const(-1);
            self.code.op(0x73);
            emit_narrow_mask(&mut self.code, width);
        }
        Ok(scalar)
    }

    /// `rotateLeft(v, n)` / `rotateRight(v, n)`: checked count, then a native 32/64-bit rotate
    /// or, for 8/16-bit widths, `(m << n) | (m >> (bits - n))` on the masked value. An untyped
    /// value literal takes the expected integer type (`let x: UInt8 = rotateLeft(1, 3)`).
    // @sace-calls store_checked_count
    fn emit_rotate(&mut self, left: bool, args: &[CallArg], hint: Option<WasmScalar>) -> Result<WasmScalar, WasmError> {
        let [value, count] = args else {
            return self.fail(format!("rotate expects 2 argument(s), got {}", args.len()));
        };
        let vs = self.emit_expr_hint(&value.expr, hint.filter(|h| matches!(h, WasmScalar::Int(_))))?;
        let WasmScalar::Int(width) = vs else {
            return self.fail(format!("rotate requires an integer value, got {vs:?}"));
        };
        let v = self.fresh_local(int_val_type(width));
        self.code.local_set(v);
        let cs = self.emit_expr_hint(&count.expr, Some(vs))?;
        let WasmScalar::Int(cw) = cs else {
            return self.fail(format!("rotate requires an integer count, got {cs:?}"));
        };
        let n = self.store_checked_count(cw, width)?;
        let bits = width.bit_width();
        if 32 <= bits {
            self.code.local_get(v);
            self.code.local_get(n);
            let wide = bits == 64;
            self.code.op(match (left, wide) {
                (true, false) => 0x77,
                (false, false) => 0x78,
                (true, true) => 0x89,
                (false, true) => 0x8A,
            });
            return Ok(vs);
        }
        self.code.local_get(v);
        self.code.i32_const((1_i32 << bits) - 1);
        self.code.op(0x71);
        self.code.local_set(v);
        let (first, second) = if left { (0x74, 0x76) } else { (0x76, 0x74) };
        self.code.local_get(v);
        self.code.local_get(n);
        self.code.op(first);
        self.code.local_get(v);
        self.code.i32_const(i32::try_from(bits).unwrap_or(i32::MAX));
        self.code.local_get(n);
        self.code.op(0x6B);
        self.code.op(second);
        self.code.op(0x72);
        emit_narrow_mask(&mut self.code, width);
        Ok(vs)
    }

    /// `assert(cond)` traps when `cond` is false; `assertEq(a, b)` evaluates `a` then `b`
    /// exactly once and traps when they differ (structurally for aggregates).
    // @sace-calls emit_assert_eq_i32
    fn emit_assert(&mut self, callee: &str, args: &[CallArg]) -> Result<WasmScalar, WasmError> {
        match args {
            [cond] if callee == "assert" => {
                let ok = self.emit_expr(&cond.expr)?;
                self.code.op(if wasm_val_type(ok) == ValType::I32 { 0x45 } else { 0x50 });
            }
            [a, b] if callee == "assertEq" => {
                self.emit_assert_eq_i32(&a.expr, &b.expr)?;
                self.code.op(0x45);
            }
            _ => return self.fail(format!("`{callee}` called with {} argument(s)", args.len())),
        }
        trap_if_top(&mut self.code);
        self.code.i64_const(0);
        Ok(WasmScalar::Int(IntWidth::Int64))
    }
}
