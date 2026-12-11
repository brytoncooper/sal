//! Zero-copy, non-escaping `Slice<T>` and `StrSlice` views as a synthetic 4-word record
//! `{ base, start, len, kind }`: `kind` 0 views a fixed-size array in memory (`base` is its
//! address), 1 a `List<T>` handle and 2 a `String` handle. Every element access is bounds
//! checked against the view (trapping on `i < 0 || i >= len`), sub-views on
//! `start < 0 || stop < start || stop > len`; no operation allocates.

use super::lower::{FnLowerer, RecordFieldLayout, RecordLayout};
use super::src_types::slice_elem;
use super::{ClifScalar, JitError, JitType, clif_type_of, jit_type_of};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MemFlagsData, TrapCode, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{CallArg, Expr, TypeExpr};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// Name of the synthetic record laying out every `Slice<T>` / `StrSlice` value.
pub(crate) const SLICE_RECORD: &str = "__sal_slice";

const BASE: i32 = 0;
const START: i32 = 8;
const LEN: i32 = 16;
const KIND: i32 = 24;
const KIND_ARRAY: i64 = 0;
const KIND_LIST: i64 = 1;
const KIND_STRING: i64 = 2;

/// The 32-byte layout of [`SLICE_RECORD`].
pub(crate) fn slice_layout() -> RecordLayout {
    let word = |offset| RecordFieldLayout { offset, kind: JitType::Scalar(ClifScalar::Int(IntWidth::Int64)) };
    let field_offsets: BTreeMap<String, RecordFieldLayout> =
        [("base", BASE), ("start", START), ("len", LEN), ("kind", KIND)].into_iter().map(|(n, o)| (n.to_string(), word(o))).collect();
    RecordLayout { field_offsets, size_bytes: 32 }
}

/// True for the view-producing builtins (whose value is a [`SLICE_RECORD`]).
pub(crate) fn is_view_ctor(callee: &str) -> bool {
    matches!(callee, "asSlice" | "subSlice" | "asStrSlice" | "strSubSlice")
}

/// True for `Slice<T>` / `StrSlice`.
pub(crate) fn is_view_type(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(n) if n == "StrSlice") || slice_elem(ty).is_some()
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    fn store_word(&mut self, val: Value, dst: Value, off: i32) {
        self.builder.ins().store(MemFlagsData::trusted(), val, dst, off);
    }

    fn load_word(&mut self, src: Value, off: i32) -> Value {
        self.builder.ins().load(types::I64, MemFlagsData::trusted(), src, off)
    }

    /// An `Int` / `Int32` / `UInt32` operand widened to `i64`.
    fn view_index(&mut self, expr: &Expr) -> Result<Value, JitError> {
        let (val, scalar) = self.lower_scalar_expr_hint(expr, Some(ClifScalar::Int(IntWidth::Int64)))?;
        match scalar {
            ClifScalar::Int(_) => Ok(super::numeric::widen_int_to_i64(self.builder, val, scalar)),
            other => self.err(format!("slice index must be an integer, got {other:?}")),
        }
    }

    /// Address of a view value (a local view in place, any other view in a temporary).
    // @sace-calls own_temp_agg
    fn view_addr(&mut self, expr: &Expr) -> Result<Value, JitError> {
        self.own_temp_agg(expr, &JitType::Record(SLICE_RECORD.to_string()))
    }

    /// Writes the view built by `asSlice` / `subSlice` / `asStrSlice` / `strSubSlice` to `dst`.
    // @sace-calls array_base
    // @sace-calls infer_type
    // @sace-calls load_word
    // @sace-calls rt_plain
    // @sace-calls store_word
    // @sace-calls view_addr
    // @sace-calls view_index
    pub(crate) fn lower_view_into(&mut self, callee: &str, args: &[CallArg], dst: Value) -> Result<(), JitError> {
        let Some(first) = args.first() else { return self.err(format!("`{callee}` needs an argument")) };
        let (base, start, len, kind) = match callee {
            "asSlice" => match self.infer_type(&first.expr).map(|t| self.base_type(&t)) {
                Some(TypeExpr::Array { size, .. }) => {
                    let (addr, _) = self.array_base(&first.expr, true)?;
                    let addr = if self.env.ptr_ty == types::I64 { addr } else { self.builder.ins().uextend(types::I64, addr) };
                    let len = self.builder.ins().iconst(types::I64, i64::try_from(size).unwrap_or(i64::MAX));
                    (addr, None, len, KIND_ARRAY)
                }
                Some(TypeExpr::Generic { name, .. }) if name == "List" => {
                    let (h, _) = self.lower_scalar_expr(&first.expr)?;
                    let len = self.rt_plain("sal_rt_list_len", &[h])?;
                    (h, None, len, KIND_LIST)
                }
                other => return self.err(format!("`asSlice` of unsupported `{}`", other.map_or_else(|| "?".to_string(), |t| t.to_string()))),
            },
            "asStrSlice" => {
                let (h, _) = self.lower_scalar_expr(&first.expr)?;
                let len = self.rt_plain("sal_rt_str_len", &[h])?;
                (h, None, len, KIND_STRING)
            }
            _ => {
                let [_, lo, hi] = args else { return self.err(format!("`{callee}` expects 3 arguments")) };
                let src = self.view_addr(&first.expr)?;
                let (lo, hi) = (self.view_index(&lo.expr)?, self.view_index(&hi.expr)?);
                let len = self.load_word(src, LEN);
                let neg = self.builder.ins().icmp_imm_s(IntCC::SignedLessThan, lo, 0);
                let back = self.builder.ins().icmp(IntCC::SignedLessThan, hi, lo);
                let over = self.builder.ins().icmp(IntCC::SignedGreaterThan, hi, len);
                let bad = self.builder.ins().bor(neg, back);
                let bad = self.builder.ins().bor(bad, over);
                self.trap_if(bad, TrapCode::HEAP_OUT_OF_BOUNDS)?;
                let (base, start, kind) = (self.load_word(src, BASE), self.load_word(src, START), self.load_word(src, KIND));
                let start = self.builder.ins().iadd(start, lo);
                let len = self.builder.ins().isub(hi, lo);
                for (val, off) in [(base, BASE), (start, START), (len, LEN), (kind, KIND)] {
                    self.store_word(val, dst, off);
                }
                return Ok(());
            }
        };
        let start = start.unwrap_or_else(|| self.builder.ins().iconst(types::I64, 0));
        let kind = self.builder.ins().iconst(types::I64, kind);
        for (val, off) in [(base, BASE), (start, START), (len, LEN), (kind, KIND)] {
            self.store_word(val, dst, off);
        }
        Ok(())
    }

    /// Bounds-checks `index` against view `src`, returning `(base, absolute index)`.
    // @sace-calls load_word
    // @sace-calls view_index
    fn view_element(&mut self, src: Value, index: &Expr) -> Result<(Value, Value), JitError> {
        let i = self.view_index(index)?;
        let len = self.load_word(src, LEN);
        let oob = self.builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, len);
        self.trap_if(oob, TrapCode::HEAP_OUT_OF_BOUNDS)?;
        let start = self.load_word(src, START);
        Ok((self.load_word(src, BASE), self.builder.ins().iadd(start, i)))
    }

    /// `sliceLength`, `strSliceLength`, `sliceGet`, `strSliceByteAt` and `strSliceEquals`.
    // @sace-calls infer_type
    // @sace-calls load_word
    // @sace-calls lower_slice_get
    // @sace-calls lower_str_view_eq
    // @sace-calls rt_checked
    // @sace-calls view_addr
    // @sace-calls view_element
    pub(crate) fn lower_view_scalar(&mut self, callee: &str, args: &[CallArg]) -> Result<(Value, ClifScalar), JitError> {
        let int = ClifScalar::Int(IntWidth::Int64);
        match (callee, args) {
            ("sliceLength" | "strSliceLength", [s]) => {
                let src = self.view_addr(&s.expr)?;
                Ok((self.load_word(src, LEN), int))
            }
            ("strSliceByteAt", [s, i]) => {
                let src = self.view_addr(&s.expr)?;
                let (base, at) = self.view_element(src, &i.expr)?;
                Ok((self.rt_checked("sal_rt_str_byte_at", &[base, at])?, int))
            }
            ("sliceGet", [s, i]) => {
                let Some(elem) = self.infer_type(&s.expr).and_then(|t| slice_elem(&self.base_type(&t)).cloned()) else {
                    return self.err("`sliceGet` of a value that is not a `Slice<T>`");
                };
                let src = self.view_addr(&s.expr)?;
                let (base, at) = self.view_element(src, &i.expr)?;
                self.lower_slice_get(src, base, at, &elem)
            }
            ("strSliceEquals", [a, b]) => {
                let (a, b) = (self.view_addr(&a.expr)?, self.view_addr(&b.expr)?);
                Ok((self.lower_str_view_eq(a, b)?, ClifScalar::Bool))
            }
            _ => self.err(format!("`{callee}`: unexpected arguments")),
        }
    }

    /// Element `at` of a view over an array in memory (`kind` 0) or a `List<T>` handle.
    // @sace-calls load_word
    // @sace-calls rt_checked
    // @sace-calls word_to_scalar
    fn lower_slice_get(&mut self, src: Value, base: Value, at: Value, elem: &TypeExpr) -> Result<(Value, ClifScalar), JitError> {
        let kind = jit_type_of(elem, self.env.units, self.env.records, self.env.choices);
        let JitType::Scalar(scalar) = kind else {
            return self.err(format!("`sliceGet` of aggregate elements `{elem}` is not supported natively yet"));
        };
        let (array, list, merge) = (self.builder.create_block(), self.builder.create_block(), self.builder.create_block());
        let out = self.builder.append_block_param(merge, clif_type_of(scalar));
        let tag = self.load_word(src, KIND);
        let is_list = self.builder.ins().icmp_imm_s(IntCC::Equal, tag, KIND_LIST);
        self.builder.ins().brif(is_list, list, &[], array, &[]);
        self.builder.switch_to_block(array);
        self.builder.seal_block(array);
        let stride = i64::from(self.agg_size(&kind));
        let mut off = self.builder.ins().imul_imm_s(at, stride);
        let mut ptr = base;
        if self.env.ptr_ty != types::I64 {
            off = self.builder.ins().ireduce(self.env.ptr_ty, off);
            ptr = self.builder.ins().ireduce(self.env.ptr_ty, base);
        }
        let addr = self.builder.ins().iadd(ptr, off);
        let val = self.builder.ins().load(clif_type_of(scalar), MemFlagsData::trusted(), addr, 0);
        self.builder.ins().jump(merge, &[BlockArg::Value(val)]);
        self.builder.switch_to_block(list);
        self.builder.seal_block(list);
        let word = self.rt_checked("sal_rt_list_get", &[base, at])?;
        let val = self.word_to_scalar(word, scalar);
        self.builder.ins().jump(merge, &[BlockArg::Value(val)]);
        self.builder.switch_to_block(merge);
        self.builder.seal_block(merge);
        Ok((out, scalar))
    }

    /// Byte-wise equality of two string views (lengths first, then every byte).
    // @sace-calls load_word
    // @sace-calls rt_checked
    pub(crate) fn lower_str_view_eq(&mut self, a: Value, b: Value) -> Result<Value, JitError> {
        let (la, lb) = (self.load_word(a, LEN), self.load_word(b, LEN));
        let (ha, hb, sa, sb) = (self.load_word(a, BASE), self.load_word(b, BASE), self.load_word(a, START), self.load_word(b, START));
        let (header, body, step, done) =
            (self.builder.create_block(), self.builder.create_block(), self.builder.create_block(), self.builder.create_block());
        let i = self.builder.append_block_param(header, types::I64);
        let result = self.builder.append_block_param(done, types::I64);
        let (zero, one) = (self.builder.ins().iconst(types::I64, 0), self.builder.ins().iconst(types::I64, 1));
        let same_len = self.builder.ins().icmp(IntCC::Equal, la, lb);
        self.builder.ins().brif(same_len, header, &[BlockArg::Value(zero)], done, &[BlockArg::Value(zero)]);
        self.builder.switch_to_block(header);
        let more = self.builder.ins().icmp(IntCC::SignedLessThan, i, la);
        self.builder.ins().brif(more, body, &[], done, &[BlockArg::Value(one)]);
        self.builder.switch_to_block(body);
        self.builder.seal_block(body);
        let (ia, ib) = (self.builder.ins().iadd(sa, i), self.builder.ins().iadd(sb, i));
        let x = self.rt_checked("sal_rt_str_byte_at", &[ha, ia])?;
        let y = self.rt_checked("sal_rt_str_byte_at", &[hb, ib])?;
        let eq = self.builder.ins().icmp(IntCC::Equal, x, y);
        let zero = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().brif(eq, step, &[], done, &[BlockArg::Value(zero)]);
        self.builder.switch_to_block(step);
        self.builder.seal_block(step);
        let next = self.builder.ins().iadd_imm_s(i, 1);
        self.builder.ins().jump(header, &[BlockArg::Value(next)]);
        self.builder.seal_block(header);
        self.builder.switch_to_block(done);
        self.builder.seal_block(done);
        Ok(result)
    }

    /// Element-wise equality of two `Slice<elem>` views over arrays or lists (lengths first);
    /// their base pointers and start offsets are never compared.
    // @sace-calls emit_scalar_eq
    // @sace-calls load_word
    // @sace-calls lower_slice_get
    pub(crate) fn lower_slice_eq(&mut self, a: Value, b: Value, elem: &TypeExpr) -> Result<Value, JitError> {
        let JitType::Scalar(scalar) = jit_type_of(elem, self.env.units, self.env.records, self.env.choices) else {
            return self.err(format!("`assertEq` on slices of aggregate elements `{elem}` is not supported natively yet"));
        };
        let (la, lb) = (self.load_word(a, LEN), self.load_word(b, LEN));
        let (header, body, step, done) =
            (self.builder.create_block(), self.builder.create_block(), self.builder.create_block(), self.builder.create_block());
        let i = self.builder.append_block_param(header, types::I64);
        let result = self.builder.append_block_param(done, types::I64);
        let (zero, one) = (self.builder.ins().iconst(types::I64, 0), self.builder.ins().iconst(types::I64, 1));
        let same_len = self.builder.ins().icmp(IntCC::Equal, la, lb);
        self.builder.ins().brif(same_len, header, &[BlockArg::Value(zero)], done, &[BlockArg::Value(zero)]);
        self.builder.switch_to_block(header);
        let more = self.builder.ins().icmp(IntCC::SignedLessThan, i, la);
        self.builder.ins().brif(more, body, &[], done, &[BlockArg::Value(one)]);
        self.builder.switch_to_block(body);
        self.builder.seal_block(body);
        let mut vals = Vec::with_capacity(2);
        for view in [a, b] {
            let (base, start) = (self.load_word(view, BASE), self.load_word(view, START));
            let at = self.builder.ins().iadd(start, i);
            vals.push(self.lower_slice_get(view, base, at, elem)?.0);
        }
        let &[x, y] = vals.as_slice() else {
            return self.err("`assertEq` slice operands");
        };
        let eq = self.emit_scalar_eq(x, y, scalar)?;
        let zero = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().brif(eq, step, &[], done, &[BlockArg::Value(zero)]);
        self.builder.switch_to_block(step);
        self.builder.seal_block(step);
        let next = self.builder.ins().iadd_imm_s(i, 1);
        self.builder.ins().jump(header, &[BlockArg::Value(next)]);
        self.builder.seal_block(header);
        self.builder.switch_to_block(done);
        self.builder.seal_block(done);
        Ok(result)
    }
}
