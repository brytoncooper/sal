//! Phase 1.1.2 lowering for WebAssembly 1.0: the structural hash helpers `sal_rt_hash_init` /
//! `sal_rt_hash_mix` inlined as `i64` arithmetic (bit-identical to `runtime::own`), and
//! zero-allocation array-backed `Slice<T>` views over scalar elements, laid out as the synthetic
//! records `__sal_slice_<scalar>` `{ base, start, len }` (`base` is the array's linear-memory
//! address). Features that need the SAL heap runtime (`Own` boxes, typed containers, `List`
//! backed slices and `StrSlice`) fail closed, because WebAssembly 1.0 builds do not link it.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, wasm_val_type};
use super::{AggKind, FieldSlot, MemoryShape, WasmEnv, WasmError, WasmType};
use sal_core::ast::{CallArg, Expr, TypeExpr};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const GOLDEN_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
const MIX_STEPS: [(i64, u64); 2] = [(30, 0xbf58_476d_1ce4_e5b9), (27, 0x94d0_49bb_1331_11eb)];

/// Byte offsets of the slice record fields.
const BASE: u32 = 0;

const START: u32 = 8;
const LEN: u32 = 16;

/// Element scalars an array-backed slice can view (`Decimal` elements are frame-scoped handles).
const SLICE_SCALARS: [WasmScalar; 11] = [
    WasmScalar::Int(IntWidth::Int8), WasmScalar::Int(IntWidth::Int16), WasmScalar::Int(IntWidth::Int32),
    WasmScalar::Int(IntWidth::Int64), WasmScalar::Int(IntWidth::UInt8), WasmScalar::Int(IntWidth::UInt16),
    WasmScalar::Int(IntWidth::UInt32), WasmScalar::Int(IntWidth::UInt64), WasmScalar::Bool, WasmScalar::F32,
    WasmScalar::F64,
];

/// Builtins backed by the SAL heap runtime, rejected by name prefix.
const HEAP_PREFIXES: &[&str] = &["own", "unbox", "list", "map", "set", "queue", "pool", "asStrSlice", "strSlice", "strSubSlice"];

/// The synthetic record name of a slice over `elem` scalars.
pub(super) fn slice_record(elem: WasmScalar) -> Option<String> {
    SLICE_SCALARS.contains(&elem).then(|| format!("__sal_slice_{elem:?}"))
}

/// The element scalar of synthetic slice record `name`.
fn slice_elem(name: &str) -> Option<WasmScalar> {
    SLICE_SCALARS.into_iter().find(|s| slice_record(*s).as_deref() == Some(name))
}

/// Layouts of every synthetic slice record.
pub(super) fn slice_shapes() -> impl Iterator<Item = (String, MemoryShape)> {
    let word = WasmType::Scalar(WasmScalar::Int(IntWidth::Int64));
    let order: Vec<(String, FieldSlot)> = [("base", BASE), ("start", START), ("len", LEN)]
        .into_iter()
        .map(|(name, offset)| (name.to_string(), FieldSlot { offset, ty: word.clone() }))
        .collect();
    let fields: BTreeMap<String, FieldSlot> = order.iter().cloned().collect();
    SLICE_SCALARS.into_iter().filter_map(slice_record).map(move |name| {
        (name, MemoryShape { fields: fields.clone(), order: order.clone(), byte_len: 24 })
    })
}

impl WasmEnv<'_> {
    /// Why `ty` is unsupported when it needs the SAL heap runtime (`Own`, containers, `StrSlice`,
    /// `List`-backed slices); empty otherwise.
    pub fn heap_note(&self, ty: &TypeExpr) -> &'static str {
        let heap = match self.peel_unit(ty) {
            TypeExpr::Generic { name, args } => name != "Slice" || args.iter().any(|a| self.scalar_kind(a).is_none()),
            TypeExpr::Named(n) => n == "StrSlice",
            TypeExpr::Array { .. } => false,
        };
        if heap { " (it needs the SAL heap runtime, which WebAssembly 1.0 builds do not link)" } else { "" }
    }
}

impl WasmEmitter<'_> {
    // @sace-calls xor_shift
    /// Inlines `sal_rt_hash_init()` / `sal_rt_hash_mix(acc, word)`; `Ok(None)` for other callees.
    pub fn emit_hash_builtin(&mut self, callee: &str, args: &[CallArg]) -> Result<Option<WasmScalar>, WasmError> {
        let word = WasmScalar::Int(IntWidth::UInt64);
        match (callee, args) {
            ("sal_rt_hash_init", []) => self.code.i64_const(FNV_OFFSET_BASIS.cast_signed()),
            ("sal_rt_hash_mix", [acc, value]) => {
                for (arg, hint) in [(acc, word), (value, WasmScalar::Int(IntWidth::Int64))] {
                    if wasm_val_type(self.emit_expr_hint(&arg.expr, Some(hint))?) != ValType::I64 {
                        return self.fail("`sal_rt_hash_mix` operands must be 64-bit words");
                    }
                }
                let folded = self.fresh_local(ValType::I64);
                self.code.local_set(folded);
                self.code.i64_const(FNV_PRIME.cast_signed());
                self.code.op(0x7E);
                self.code.local_get(folded);
                self.code.i64_const(GOLDEN_GAMMA.cast_signed());
                self.code.op(0x7C);
                self.code.op(0x85);
                for (shift, mul) in MIX_STEPS {
                    self.xor_shift(folded, shift);
                    self.code.i64_const(mul.cast_signed());
                    self.code.op(0x7E);
                }
                self.xor_shift(folded, 31);
            }
            ("sal_rt_hash_init" | "sal_rt_hash_mix", _) => return self.fail(format!("arity mismatch calling `{callee}`")),
            _ => return Ok(None),
        }
        Ok(Some(word))
    }

    /// `z ^ (z >> shift)` (logical) for the `i64` on top of the stack, using local `z`.
    fn xor_shift(&mut self, z: u32, shift: i64) {
        self.code.local_set(z);
        self.code.local_get(z);
        self.code.local_get(z);
        self.code.i64_const(shift);
        self.code.op(0x88);
        self.code.op(0x85);
    }

    /// `sliceLength` / `sliceGet` over array-backed slices, and the fail-closed rejection of
    /// heap-runtime builtins; `Ok(None)` for every other intrinsic.
    // @sace-calls slice_operand
    // @sace-calls emit_array_index
    pub fn emit_view_scalar(&mut self, callee: &str, args: &[CallArg]) -> Result<Option<WasmScalar>, WasmError> {
        match (callee, args) {
            ("sliceLength", [s]) => {
                let (_, loc) = self.slice_operand(&s.expr)?;
                let off = self.push_loc_base(&loc, LEN)?;
                self.code.load_val(ValType::I64, off);
                Ok(Some(WasmScalar::Int(IntWidth::Int64)))
            }
            ("sliceGet", [s, idx]) => {
                let (elem, loc) = self.slice_operand(&s.expr)?;
                let idx = self.emit_array_index(&idx.expr)?;
                self.code.local_get(idx);
                let off = self.push_loc_base(&loc, LEN)?;
                self.code.load_val(ValType::I64, off);
                self.code.op(0x5A);
                trap_if_top(&mut self.code);
                let off = self.push_loc_base(&loc, BASE)?;
                self.code.load_val(ValType::I64, off);
                let off = self.push_loc_base(&loc, START)?;
                self.code.load_val(ValType::I64, off);
                self.code.local_get(idx);
                self.code.op(0x7C);
                self.code.i64_const(8);
                self.code.op(0x7E);
                self.code.op(0x7C);
                self.code.op(0xA7);
                self.code.load_val(wasm_val_type(elem), 0);
                Ok(Some(elem))
            }
            _ if HEAP_PREFIXES.iter().any(|p| callee.starts_with(p)) => self.fail(format!(
                "`{callee}` needs the SAL heap runtime (`Own` boxes, containers, `List` slices, `StrSlice`), \
                 which WebAssembly 1.0 builds do not link"
            )),
            _ => Ok(None),
        }
    }

    /// Element scalar and place of a slice-typed operand.
    // @sace-calls slice_elem
    fn slice_operand(&mut self, expr: &Expr) -> Result<(WasmScalar, MemLoc), WasmError> {
        let (ty, loc) = self.resolve_rvalue_or_place(expr)?;
        match ty {
            WasmType::Agg(AggKind::Record(name)) if slice_elem(&name).is_some() => {
                slice_elem(&name).map_or_else(|| self.fail("unknown slice record"), |elem| Ok((elem, loc)))
            }
            _ => self.fail("expected an array-backed `Slice<T>` operand"),
        }
    }

    /// Writes `asSlice(array)` / `subSlice(slice, lo, hi)` into `dst`; `Ok(false)` for other calls.
    // @sace-calls emit_array_index
    // @sace-calls slice_operand
    // @sace-calls store_slice
    // @sace-calls slice_record
    pub fn emit_view_into(&mut self, callee: &str, args: &[CallArg], dst: &MemLoc) -> Result<bool, WasmError> {
        let (base, start, len) = (self.fresh_local(ValType::I64), self.fresh_local(ValType::I64), self.fresh_local(ValType::I64));
        match (callee, args) {
            ("asSlice", [array]) => {
                let (ty, loc) = self.resolve_rvalue_or_place(&array.expr)?;
                let WasmType::Agg(AggKind::Array(elem, count)) = ty else {
                    return self.fail("`asSlice` over a `List` needs the SAL heap runtime, which WebAssembly 1.0 builds do not link");
                };
                if !matches!(elem.as_ref(), WasmType::Scalar(s) if slice_record(*s).is_some()) {
                    return self.fail("`asSlice` supports arrays of non-`Decimal` scalars only in WebAssembly 1.0");
                }
                self.push_mem_addr(&loc)?;
                self.code.op(0xAD);
                self.code.local_set(base);
                self.code.i64_const(0);
                self.code.local_set(start);
                self.code.i64_const(i64::from(count));
                self.code.local_set(len);
            }
            ("subSlice", [s, lo, hi]) => {
                let (_, loc) = self.slice_operand(&s.expr)?;
                for (local, field) in [(base, BASE), (start, START), (len, LEN)] {
                    let off = self.push_loc_base(&loc, field)?;
                    self.code.load_val(ValType::I64, off);
                    self.code.local_set(local);
                }
                let (lo, hi) = (self.emit_array_index(&lo.expr)?, self.emit_array_index(&hi.expr)?);
                for (a, b, cmp) in [(lo, None, 0x53), (hi, Some(lo), 0x53), (len, Some(hi), 0x53)] {
                    self.code.local_get(a);
                    match b {
                        Some(b) => self.code.local_get(b),
                        None => self.code.i64_const(0),
                    }
                    self.code.op(cmp);
                    trap_if_top(&mut self.code);
                }
                self.code.local_get(start);
                self.code.local_get(lo);
                self.code.op(0x7C);
                self.code.local_set(start);
                self.code.local_get(hi);
                self.code.local_get(lo);
                self.code.op(0x7D);
                self.code.local_set(len);
            }
            _ => return Ok(false),
        }
        self.store_slice(dst, [base, start, len])?;
        Ok(true)
    }

    /// Stores the `[base, start, len]` locals into the slice record at `dst`.
    fn store_slice(&mut self, dst: &MemLoc, locals: [u32; 3]) -> Result<(), WasmError> {
        for (local, field) in locals.into_iter().zip([BASE, START, LEN]) {
            let off = self.push_loc_base(dst, field)?;
            self.code.local_get(local);
            self.code.store_val(ValType::I64, off);
        }
        Ok(())
    }

    /// Types of the slice intrinsics (`asSlice`, `subSlice`, `sliceLength`, `sliceGet`).
    // @sace-calls slice_elem
    // @sace-calls slice_record
    pub fn infer_view_type(&self, callee: &str, args: &[CallArg]) -> Option<WasmType> {
        let first = || self.infer_expr_type(&args.first()?.expr);
        match callee {
            "asSlice" => match first()? {
                WasmType::Agg(AggKind::Array(elem, _)) => match *elem {
                    WasmType::Scalar(s) => slice_record(s).map(|n| WasmType::Agg(AggKind::Record(n))),
                    WasmType::Agg(_) => None,
                },
                _ => None,
            },
            "subSlice" => first(),
            "sliceLength" => Some(WasmType::Scalar(WasmScalar::Int(IntWidth::Int64))),
            "sliceGet" => match first()? {
                WasmType::Agg(AggKind::Record(name)) => slice_elem(&name).map(WasmType::Scalar),
                _ => None,
            },
            _ => None,
        }
    }
}
