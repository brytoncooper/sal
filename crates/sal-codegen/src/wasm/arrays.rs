//! Fixed-size `Array<T, N>` lowering to WebAssembly 1.0: `N` contiguous element slots (8 bytes
//! per scalar, the aggregate size otherwise) in the stack frame or behind `edit` / record
//! pointers, array literals, bounds-checked `arrayGet` / `arraySet` (one unsigned compare traps
//! negative and too-large indices of type `Int`, `Int32` or `UInt32`), `arrayLength`, and type
//! inference for array, bitwise and branch expressions.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, wasm_val_type};
use super::{AggKind, WasmEnv, WasmError, WasmType};
use crate::jit::checked::is_float_lit_expr;
use crate::jit::arrays::is_pure_place;
use sal_core::ast::{CallArg, Expr, Pattern, Stmt, UnaryOp};
use sal_core::numeric::IntWidth;

impl WasmEnv<'_> {
    /// Byte stride of one array element: 8 for scalars, the aggregate byte size otherwise.
    pub fn elem_stride(&self, elem: &WasmType) -> Result<u32, WasmError> {
        match elem {
            WasmType::Scalar(_) => Ok(8),
            WasmType::Agg(kind) => self.agg_byte_len(kind),
        }
    }
}

impl WasmEmitter<'_> {
    /// Types of array literals, intrinsic calls, bitwise operators and `if` / `match`
    /// expressions (from their first typed value branch); `None` for every other expression.
    // @sace-calls is_wasm_intrinsic
    // @sace-calls branch_tail_type
    // @sace-calls infer_view_type
    pub fn infer_compound_type(&self, expr: &Expr) -> Option<WasmType> {
        match expr {
            Expr::ArrayLit { elements, .. } => {
                let len = u32::try_from(elements.len()).ok()?;
                let elem = match self.infer_expr_type(elements.first()?) {
                    Some(agg @ WasmType::Agg(_)) => agg,
                    _ => WasmType::Scalar(elements.iter().find_map(|e| self.infer_scalar_of(e)).unwrap_or(
                        if elements.iter().any(is_float_lit_expr) { WasmScalar::F64 } else { WasmScalar::Int(IntWidth::Int64) },
                    )),
                };
                Some(WasmType::Agg(AggKind::Array(Box::new(elem), len)))
            }
            Expr::Call { callee, args, .. } if self.is_wasm_intrinsic(callee) => match callee.as_str() {
                "arrayGet" => match self.infer_expr_type(&args.first()?.expr)? {
                    WasmType::Agg(AggKind::Array(elem, _)) => Some(*elem),
                    _ => None,
                },
                "arrayLength" => Some(WasmType::Scalar(WasmScalar::Int(IntWidth::Int64))),
                "rotateLeft" | "rotateRight" => self.infer_expr_type(&args.first()?.expr),
                _ => self.infer_view_type(callee, args),
            },
            Expr::Binary { op, lhs, rhs, .. } if op.is_bitwise() => {
                self.infer_expr_type(lhs).or_else(|| self.infer_expr_type(rhs))
            }
            Expr::Unary { op: UnaryOp::BitNot, expr, .. } => self.infer_expr_type(expr),
            Expr::If { then_body, else_body, .. } => {
                self.branch_tail_type(then_body, &[]).or_else(|| self.branch_tail_type(else_body, &[]))
            }
            Expr::Match { scrutinee, arms, .. } => {
                let choice = match self.infer_expr_type(scrutinee) {
                    Some(WasmType::Agg(AggKind::Choice(choice_name))) => self.env.choices.get(&choice_name),
                    _ => None,
                };
                arms.iter().find_map(|arm| {
                    let payload: Vec<(&str, WasmType)> = match (&arm.pattern, choice) {
                        (Pattern::Variant { name, bindings }, Some(shape)) => shape
                            .variants
                            .iter()
                            .find(|v| v.name == *name)
                            .map(|v| bindings.iter().map(String::as_str).zip(v.order.iter().map(|(_, s)| s.ty.clone())).collect())
                            .unwrap_or_default(),
                        _ => Vec::new(),
                    };
                    self.branch_tail_type(&arm.body, &payload)
                })
            }
            _ => None,
        }
    }

    /// Type of a branch body's trailing value. A trailing variable resolves through the body's
    /// own `let`s (innermost first), then the arm's `payload` bindings, and only then the
    /// enclosing bindings, so shadowing locals and payload-bound aggregates are typed.
    // @sace-calls bound_type_in
    fn branch_tail_type(&self, body: &[Stmt], payload: &[(&str, WasmType)]) -> Option<WasmType> {
        let (Stmt::Expr { expr, .. }, init) = body.split_last()? else {
            return None;
        };
        match expr {
            Expr::Var(name, _) => match self.bound_type_in(init, name, payload) {
                Some(ty) => ty,
                None => self.infer_expr_type(expr),
            },
            _ => self.infer_expr_type(expr),
        }
    }

    /// `Some(type)` when `name` is bound by one of `stmts` (innermost first) or by `payload`;
    /// `None` when it names an enclosing binding.
    // @sace-calls bound_type_in
    fn bound_type_in(&self, stmts: &[Stmt], name: &str, payload: &[(&str, WasmType)]) -> Option<Option<WasmType>> {
        for (idx, stmt) in stmts.iter().enumerate().rev() {
            let Stmt::Let { name: bound, ty, value, .. } = stmt else {
                continue;
            };
            if bound != name {
                continue;
            }
            return Some(match (ty, value) {
                (Some(ty), _) => self.env.classify_type(ty).ok(),
                (None, Expr::Var(src, _)) => match self.bound_type_in(stmts.get(..idx).unwrap_or_default(), src, payload) {
                    Some(ty) => ty,
                    None => self.infer_expr_type(value),
                },
                (None, _) => self.infer_expr_type(value),
            });
        }
        payload.iter().find(|(bound, _)| *bound == name).map(|(_, ty)| Some(ty.clone()))
    }

    /// Writes array literals, aggregate `if` / `match` values and aggregate `arrayGet`
    /// elements into `dst`; `Ok(false)` leaves every other expression to the caller.
    // @sace-calls emit_array_lit
    // @sace-calls emit_array_elem_loc
    // @sace-calls emit_view_into
    pub fn emit_agg_compound(&mut self, expr: &Expr, expected: &AggKind, dst: &MemLoc) -> Result<bool, WasmError> {
        match expr {
            Expr::ArrayLit { elements, .. } => self.emit_array_lit(elements, expected, dst)?,
            Expr::If { .. } | Expr::Match { .. } => self.emit_branch_into(expr, expected, dst)?,
            Expr::Call { callee, args, .. } if callee == "arrayGet" && self.is_wasm_intrinsic(callee) => {
                let (elem, loc) = self.emit_array_elem_loc(args, true)?;
                if elem != WasmType::Agg(expected.clone()) {
                    return self.fail("`arrayGet` element type does not match the expected aggregate");
                }
                let size = self.env.agg_byte_len(expected)?;
                self.copy_bytes(&loc, dst, size)?;
            }
            Expr::Call { callee, args, .. } if self.is_wasm_intrinsic(callee) => return self.emit_view_into(callee, args, dst),
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn emit_array_lit(&mut self, elements: &[Expr], expected: &AggKind, dst: &MemLoc) -> Result<(), WasmError> {
        let AggKind::Array(elem, len) = expected else {
            return self.fail(format!("array literal used where `{expected:?}` is expected"));
        };
        if u32::try_from(elements.len()).ok() != Some(*len) {
            return self.fail(format!("array literal has {} element(s), expected {len}", elements.len()));
        }
        let stride = self.env.elem_stride(elem)?;
        for (idx, element) in (0..*len).zip(elements) {
            let slot = dst.add_offset(idx * stride);
            match elem.as_ref() {
                WasmType::Scalar(scalar) => {
                    let vty = wasm_val_type(*scalar);
                    let off = self.push_loc_base(&slot, 0)?;
                    let got = self.emit_expr_hint(element, Some(*scalar))?;
                    if wasm_val_type(got) != vty {
                        return self.fail(format!("array element type mismatch: expected {scalar:?}, got {got:?}"));
                    }
                    self.code.store_val(vty, off);
                }
                WasmType::Agg(kind) => self.emit_agg_into(element, kind, &slot)?,
            }
        }
        Ok(())
    }

    /// Place of an array operand: `edit` places only, or (`allow_temp`) any array value.
    fn array_place(&mut self, expr: &Expr, allow_temp: bool) -> Result<(WasmType, u32, MemLoc), WasmError> {
        let (ty, loc) = if allow_temp { self.resolve_rvalue_or_place(expr)? } else { self.resolve_lvalue_place(expr)? };
        match ty {
            WasmType::Agg(AggKind::Array(elem, len)) => Ok((*elem, len, loc)),
            _ => self.fail("expected a fixed-size array"),
        }
    }

    /// Evaluates an array index into a fresh `i64` local (sign- or zero-extending 32-bit ones).
    pub(super) fn emit_array_index(&mut self, expr: &Expr) -> Result<u32, WasmError> {
        let scalar = self.emit_expr_hint(expr, Some(WasmScalar::Int(IntWidth::Int64)))?;
        match scalar {
            WasmScalar::Int(w) if wasm_val_type(scalar) == ValType::I32 => self.code.op(if w.is_signed() { 0xAC } else { 0xAD }),
            WasmScalar::Int(_) => {}
            _ => return self.fail(format!("array index must be an integer, got {scalar:?}")),
        }
        let idx = self.fresh_local(ValType::I64);
        self.code.local_set(idx);
        Ok(idx)
    }

    /// Traps unless `0 <= idx < len` (unsigned compare), then returns the element place.
    fn checked_elem_loc(&mut self, base: &MemLoc, elem: &WasmType, len: u32, idx: u32) -> Result<MemLoc, WasmError> {
        let stride = i32::try_from(self.env.elem_stride(elem)?).unwrap_or(i32::MAX);
        self.code.local_get(idx);
        self.code.i64_const(i64::from(len));
        self.code.op(0x5A);
        trap_if_top(&mut self.code);
        self.push_mem_addr(base)?;
        self.code.local_get(idx);
        self.code.op(0xA7);
        self.code.i32_const(stride);
        self.code.op(0x6C);
        self.code.op(0x6A);
        let addr = self.fresh_local(ValType::I32);
        self.code.local_set(addr);
        Ok(MemLoc::PtrLocal { idx: addr, offset: 0 })
    }

    // @sace-calls array_place
    // @sace-calls emit_array_index
    // @sace-calls checked_elem_loc
    fn emit_array_elem_loc(&mut self, args: &[CallArg], allow_temp: bool) -> Result<(WasmType, MemLoc), WasmError> {
        let [arr, idx] = args else {
            return self.fail(format!("`arrayGet` expects 2 argument(s), got {}", args.len()));
        };
        let (elem, len, base) = self.array_place(&arr.expr, allow_temp)?;
        let idx = self.emit_array_index(&idx.expr)?;
        let loc = self.checked_elem_loc(&base, &elem, len, idx)?;
        Ok((elem, loc))
    }

    // @sace-calls emit_array_elem_loc
    pub fn emit_array_get(&mut self, args: &[CallArg]) -> Result<WasmScalar, WasmError> {
        let (elem, loc) = self.emit_array_elem_loc(args, true)?;
        let WasmType::Scalar(scalar) = elem else {
            return self.fail("aggregate `arrayGet` element used as a scalar");
        };
        let off = self.push_loc_base(&loc, 0)?;
        self.code.load_val(wasm_val_type(scalar), off);
        Ok(scalar)
    }

    /// `arraySet(edit xs, i, v)`: evaluates the place, index and value left to right, then
    /// bounds-checks and stores in place (through `edit` pointers and record fields too).
    // @sace-calls array_place
    // @sace-calls emit_array_index
    // @sace-calls checked_elem_loc
    pub fn emit_array_set(&mut self, args: &[CallArg]) -> Result<WasmScalar, WasmError> {
        let [arr, idx, value] = args else {
            return self.fail(format!("`arraySet` expects 3 argument(s), got {}", args.len()));
        };
        let (elem, len, base) = self.array_place(&arr.expr, false)?;
        let idx = self.emit_array_index(&idx.expr)?;
        match &elem {
            WasmType::Scalar(scalar) => {
                let vty = wasm_val_type(*scalar);
                let got = self.emit_expr_hint(&value.expr, Some(*scalar))?;
                if wasm_val_type(got) != vty {
                    return self.fail(format!("`arraySet` value expects {scalar:?}, got {got:?}"));
                }
                let tmp = self.fresh_local(vty);
                self.code.local_set(tmp);
                let loc = self.checked_elem_loc(&base, &elem, len, idx)?;
                let off = self.push_loc_base(&loc, 0)?;
                self.code.local_get(tmp);
                self.code.store_val(vty, off);
            }
            WasmType::Agg(kind) => {
                let size = self.env.agg_byte_len(kind)?;
                let tmp = MemLoc::Frame(self.reserve_frame(size)?);
                self.emit_agg_into(&value.expr, kind, &tmp)?;
                let loc = self.checked_elem_loc(&base, &elem, len, idx)?;
                self.copy_bytes(&tmp, &loc, size)?;
            }
        }
        self.code.i64_const(0);
        Ok(WasmScalar::Int(IntWidth::Int64))
    }

    /// `arrayLength(xs)`: the static `N`, after evaluating any operand that is not a plain
    /// local / field place (so its traps, effects and early exits still happen).
    // @sace-calls is_pure_place
    pub fn emit_array_length(&mut self, args: &[CallArg]) -> Result<WasmScalar, WasmError> {
        let [arr] = args else {
            return self.fail(format!("`arrayLength` expects 1 argument(s), got {}", args.len()));
        };
        let Some(WasmType::Agg(kind @ AggKind::Array(_, len))) = self.infer_expr_type(&arr.expr) else {
            return self.fail("`arrayLength` expects a fixed-size array");
        };
        if !is_pure_place(&arr.expr) {
            let tmp = MemLoc::Frame(self.reserve_frame(self.env.agg_byte_len(&kind)?)?);
            self.emit_agg_into(&arr.expr, &kind, &tmp)?;
        }
        self.code.i64_const(i64::from(len));
        Ok(WasmScalar::Int(IntWidth::Int64))
    }
}
