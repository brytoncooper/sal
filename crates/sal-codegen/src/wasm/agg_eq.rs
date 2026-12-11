//! Structural `assertEq` for WebAssembly 1.0.
//!
//! Both operands are evaluated exactly once, left to right (aggregates into fresh frame
//! slots). Records compare field by field, fixed-size arrays element by element, and choices
//! by tag and then by the payload fields of the active variant only, so inactive payload bytes
//! are never read. `Decimal` slots compare by value through `sal_rt_dec_eq`.

use super::decimal::emit_dec_binop;
use super::encode::ValType;
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, wasm_val_type};
use super::{AggKind, WasmError, WasmType};
use sal_core::ast::{BinOp, Expr};

impl WasmEmitter<'_> {
    /// Pushes `assertEq(a, b)` as an `i32` `0` / `1`.
    // @sace-calls emit_agg_eq
    pub fn emit_assert_eq_i32(&mut self, a: &Expr, b: &Expr) -> Result<(), WasmError> {
        let agg = match self.infer_expr_type(a).or_else(|| self.infer_expr_type(b)) {
            Some(WasmType::Agg(kind)) => Some(kind),
            _ => None,
        };
        if let Some(kind) = agg {
            let size = self.env.agg_byte_len(&kind)?;
            let lhs = MemLoc::Frame(self.reserve_frame(size)?);
            self.emit_agg_into(a, &kind, &lhs)?;
            let rhs = MemLoc::Frame(self.reserve_frame(size)?);
            self.emit_agg_into(b, &kind, &rhs)?;
            return self.emit_agg_eq(&lhs, &rhs, &WasmType::Agg(kind));
        }
        let eq = Expr::Binary { op: BinOp::Eq, lhs: Box::new(a.clone()), rhs: Box::new(b.clone()), span: a.span() };
        if wasm_val_type(self.emit_expr(&eq)?) == ValType::I64 {
            self.code.i64_const(0);
            self.code.op(0x52);
        }
        Ok(())
    }

    /// Pushes the `i32` conjunction of `emit_agg_eq` over `(offset, type)` parts.
    // @sace-calls emit_agg_eq
    fn emit_parts_eq(&mut self, a: &MemLoc, b: &MemLoc, parts: &[(u32, WasmType)]) -> Result<(), WasmError> {
        self.code.i32_const(1);
        for (off, ty) in parts {
            self.emit_agg_eq(&a.add_offset(*off), &b.add_offset(*off), ty)?;
            self.code.op(0x71);
        }
        Ok(())
    }

    /// Pushes `i32` structural equality of the values of type `ty` at `a` and `b`.
    // @sace-calls emit_scalar_slot_eq
    // @sace-calls emit_choice_eq
    // @sace-calls emit_parts_eq
    fn emit_agg_eq(&mut self, a: &MemLoc, b: &MemLoc, ty: &WasmType) -> Result<(), WasmError> {
        let parts: Vec<(u32, WasmType)> = match ty {
            WasmType::Scalar(scalar) => return self.emit_scalar_slot_eq(a, b, *scalar),
            WasmType::Agg(AggKind::Choice(choice_name)) => return self.emit_choice_eq(a, b, choice_name),
            WasmType::Agg(AggKind::Array(elem, len)) => {
                let stride = self.env.elem_stride(elem)?;
                let mut parts = Vec::new();
                for idx in 0..*len {
                    let Some(off) = idx.checked_mul(stride) else {
                        return self.fail("`assertEq` array element offset overflow");
                    };
                    parts.push((off, (**elem).clone()));
                }
                parts
            }
            WasmType::Agg(AggKind::Record(rec_name)) => match self.env.shapes.get(rec_name) {
                Some(shape) => shape.order.iter().map(|(_, slot)| (slot.offset, slot.ty.clone())).collect(),
                None => return self.fail(format!("unknown record `{rec_name}` in `assertEq`")),
            },
        };
        self.emit_parts_eq(a, b, &parts)
    }

    /// Loads one scalar slot from `a` and `b` and pushes their `i32` equality.
    fn emit_scalar_slot_eq(&mut self, a: &MemLoc, b: &MemLoc, scalar: WasmScalar) -> Result<(), WasmError> {
        let vty = wasm_val_type(scalar);
        let off = self.push_loc_base(a, 0)?;
        self.code.load_val(vty, off);
        let off = self.push_loc_base(b, 0)?;
        self.code.load_val(vty, off);
        if scalar == WasmScalar::Decimal {
            emit_dec_binop(self, BinOp::Eq).map_err(|m| WasmError::Lower { function: self.fn_name.to_string(), message: m.to_string() })?;
            self.code.i64_const(0);
            self.code.op(0x52);
            return Ok(());
        }
        self.code.op(match vty {
            ValType::I32 => 0x46,
            ValType::I64 => 0x51,
            ValType::F32 => 0x5B,
            ValType::F64 => 0x61,
        });
        Ok(())
    }

    /// Equal tags, then (only for the active variant) equal payload fields.
    // @sace-calls emit_parts_eq
    fn emit_choice_eq(&mut self, a: &MemLoc, b: &MemLoc, choice_name: &str) -> Result<(), WasmError> {
        let Some(shape) = self.env.choices.get(choice_name) else {
            return self.fail(format!("unknown choice `{choice_name}` in `assertEq`"));
        };
        let variants: Vec<(i64, Vec<(u32, WasmType)>)> = shape
            .variants
            .iter()
            .filter(|v| !v.order.is_empty())
            .map(|v| (v.tag, v.order.iter().map(|(_, slot)| (slot.offset, slot.ty.clone())).collect()))
            .collect();
        let off = self.push_loc_base(a, 0)?;
        self.code.load_val(ValType::I64, off);
        let tag = self.fresh_local(ValType::I64);
        self.code.local_set(tag);
        self.code.local_get(tag);
        let off = self.push_loc_base(b, 0)?;
        self.code.load_val(ValType::I64, off);
        self.code.op(0x51);
        let result = self.fresh_local(ValType::I32);
        self.code.local_set(result);
        for (vtag, fields) in variants {
            self.code.local_get(result);
            self.code.local_get(tag);
            self.code.i64_const(vtag);
            self.code.op(0x51);
            self.code.op(0x71);
            self.code.if_void();
            self.emit_parts_eq(a, b, &fields)?;
            self.code.local_set(result);
            self.code.end();
        }
        self.code.local_get(result);
        Ok(())
    }
}
