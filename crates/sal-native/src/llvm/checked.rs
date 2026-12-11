//! Checked arithmetic, comparisons, short-circuit logic, and checked casts in LLVM IR.
//!
//! Integer `add`/`sub`/`mul` use `llvm.{s,u}{add,sub,mul}.with.overflow.iN`; division guards
//! `b == 0` and `MIN / -1`; narrowing and float-to-int casts guard range, NaN, and infinity.
//! Every failure branches to the shared `@.sal.trap(code)` stub.

use super::expr::{float_const, int_const};
use super::func::FnEmitter;
use super::{LlvmError, llvm_ty};
use crate::jit::checked_cast::{float_to_int_bounds_f32, float_to_int_bounds_f64};
use sal_mir::mir::{MirExpr, MirType, TRAP_CAST, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use cranelift_codegen::ir::condcodes::FloatCC;
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;

fn int_ty(w: IntWidth) -> &'static str {
    llvm_ty(&MirType::Int(w))
}

fn icmp_pred(op: BinOp, signed: bool) -> Option<&'static str> {
    Some(match (op, signed) {
        (BinOp::Eq, _) => "eq",
        (BinOp::Ne, _) => "ne",
        (BinOp::Lt, true) => "slt",
        (BinOp::Lt, false) => "ult",
        (BinOp::Le, true) => "sle",
        (BinOp::Le, false) => "ule",
        (BinOp::Gt, true) => "sgt",
        (BinOp::Gt, false) => "ugt",
        (BinOp::Ge, true) => "sge",
        (BinOp::Ge, false) => "uge",
        _ => return None,
    })
}

impl FnEmitter<'_> {
    fn bool_of(&mut self, cmp: &str) -> String {
        let c = self.assign(cmp);
        self.assign(&format!("zext i1 {c} to i64"))
    }

    pub fn unary(&mut self, op: UnaryOp, operand: &MirExpr) -> Result<String, LlvmError> {
        let v = self.scalar(operand)?;
        let ty = llvm_ty(&operand.ty);
        match (op, &operand.ty) {
            (UnaryOp::Not, _) => Ok(self.bool_of(&format!("icmp eq {ty} {v}, 0"))),
            (UnaryOp::BitNot, MirType::Int(_)) => Ok(self.assign(&format!("xor {ty} {v}, -1"))),
            (UnaryOp::Neg, MirType::Decimal) => {
                let r = self.rt_call("i64", "sal_rt_dec_neg", &[("i64", v)]);
                self.check_rt_error();
                Ok(r)
            }
            (UnaryOp::Neg, MirType::Float32 | MirType::Float64) => Ok(self.assign(&format!("fneg {ty} {v}"))),
            (UnaryOp::Neg, MirType::Int(w)) if w.is_signed() => {
                let min = int_const(w.min_val(), &operand.ty);
                let c = self.assign(&format!("icmp eq {ty} {v}, {min}"));
                self.trap_if(&c, TRAP_OVERFLOW);
                Ok(self.assign(&format!("sub {ty} 0, {v}")))
            }
            (_, other) => self.err(format!("cannot negate {other:?}")),
        }
    }

    // @sace-calls decimal_binop
    // @sace-calls int_binop
    // @sace-calls logical
    // @sace-calls bitwise
    pub fn binary(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, LlvmError> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.logical(op, lhs, rhs);
        }
        if op.is_bitwise() {
            return self.bitwise(op, lhs, rhs);
        }
        let l = self.scalar(lhs)?;
        let r = self.scalar(rhs)?;
        match &lhs.ty {
            MirType::Decimal => self.decimal_binop(op, l, r),
            MirType::Float32 | MirType::Float64 => {
                let ty = llvm_ty(&lhs.ty);
                let instr = match op {
                    BinOp::Add => "fadd",
                    BinOp::Sub => "fsub",
                    BinOp::Mul => "fmul",
                    BinOp::Div => "fdiv",
                    BinOp::Eq => return Ok(self.bool_of(&format!("fcmp oeq {ty} {l}, {r}"))),
                    BinOp::Ne => return Ok(self.bool_of(&format!("fcmp une {ty} {l}, {r}"))),
                    BinOp::Lt => return Ok(self.bool_of(&format!("fcmp olt {ty} {l}, {r}"))),
                    BinOp::Le => return Ok(self.bool_of(&format!("fcmp ole {ty} {l}, {r}"))),
                    BinOp::Gt => return Ok(self.bool_of(&format!("fcmp ogt {ty} {l}, {r}"))),
                    BinOp::Ge => return Ok(self.bool_of(&format!("fcmp oge {ty} {l}, {r}"))),
                    _ => return self.err(format!("operator `{op}` is unsupported on Float")),
                };
                Ok(self.assign(&format!("{instr} {ty} {l}, {r}")))
            }
            MirType::Int(w) => self.int_binop(op, *w, &l, &r),
            _ => self.int_binop(op, IntWidth::Int64, &l, &r),
        }
    }

    fn int_binop(&mut self, op: BinOp, w: IntWidth, l: &str, r: &str) -> Result<String, LlvmError> {
        let ty = int_ty(w);
        let signed = w.is_signed();
        if let Some(pred) = icmp_pred(op, signed) {
            return Ok(self.bool_of(&format!("icmp {pred} {ty} {l}, {r}")));
        }
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let base = match op {
                    BinOp::Add => "add",
                    BinOp::Sub => "sub",
                    _ => "mul",
                };
                let intrinsic = format!("llvm.{}{base}.with.overflow.{ty}", if signed { 's' } else { 'u' });
                let pair = format!("{{ {ty}, i1 }}");
                self.st.declare(&intrinsic, &pair, &format!("{ty}, {ty}"));
                let res = self.assign(&format!("call {pair} @\"{intrinsic}\"({ty} {l}, {ty} {r})"));
                let value = self.assign(&format!("extractvalue {pair} {res}, 0"));
                let overflow = self.assign(&format!("extractvalue {pair} {res}, 1"));
                self.trap_if(&overflow, TRAP_OVERFLOW);
                Ok(value)
            }
            BinOp::Div | BinOp::Rem => {
                let zero = self.assign(&format!("icmp eq {ty} {r}, 0"));
                self.trap_if(&zero, TRAP_DIV_ZERO);
                if signed {
                    let min = int_const(w.min_val(), &MirType::Int(w));
                    let is_min = self.assign(&format!("icmp eq {ty} {l}, {min}"));
                    let is_m1 = self.assign(&format!("icmp eq {ty} {r}, -1"));
                    let both = self.assign(&format!("and i1 {is_min}, {is_m1}"));
                    self.trap_if(&both, TRAP_DIV_ZERO);
                }
                let instr = match (op, signed) {
                    (BinOp::Div, true) => "sdiv",
                    (BinOp::Div, false) => "udiv",
                    (_, true) => "srem",
                    (_, false) => "urem",
                };
                Ok(self.assign(&format!("{instr} {ty} {l}, {r}")))
            }
            _ => self.err(format!("unsupported integer operator `{op}`")),
        }
    }

    fn decimal_binop(&mut self, op: BinOp, l: String, r: String) -> Result<String, LlvmError> {
        let args = [("i64", l), ("i64", r)];
        let symbol = match op {
            BinOp::Add => "sal_rt_dec_add",
            BinOp::Sub => "sal_rt_dec_sub",
            BinOp::Mul => "sal_rt_dec_mul",
            BinOp::Eq => return Ok(self.rt_call("i64", "sal_rt_dec_eq", &args)),
            BinOp::Lt => return Ok(self.rt_call("i64", "sal_rt_dec_lt", &args)),
            BinOp::Ne => {
                let eq = self.rt_call("i64", "sal_rt_dec_eq", &args);
                return Ok(self.bool_of(&format!("icmp eq i64 {eq}, 0")));
            }
            BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let cmp = self.rt_call("i64", "sal_rt_dec_cmp", &args);
                let test = match op {
                    BinOp::Le => format!("icmp sle i64 {cmp}, 0"),
                    BinOp::Gt => format!("icmp eq i64 {cmp}, 1"),
                    _ => format!("icmp sge i64 {cmp}, 0"),
                };
                return Ok(self.bool_of(&test));
            }
            _ => return self.err(format!("operator `{op}` is unsupported on Decimal")),
        };
        let out = self.rt_call("i64", symbol, &args);
        self.check_rt_error();
        Ok(out)
    }

    fn logical(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, LlvmError> {
        let l = self.scalar(lhs)?;
        let lb = self.assign(&format!("icmp ne i64 {l}, 0"));
        let from = self.cur.clone();
        let (rhs_l, merge) = (self.label("rhs"), self.label("logic"));
        let short = if op == BinOp::And {
            self.emit(&format!("br i1 {lb}, label %{rhs_l}, label %{merge}"));
            "0"
        } else {
            self.emit(&format!("br i1 {lb}, label %{merge}, label %{rhs_l}"));
            "1"
        };
        self.start_block(&rhs_l);
        let r = self.scalar(rhs)?;
        let rb = self.bool_of(&format!("icmp ne i64 {r}, 0"));
        let rhs_end = self.cur.clone();
        self.emit(&format!("br label %{merge}"));
        self.start_block(&merge);
        Ok(self.assign(&format!("phi i64 [ {short}, %{from} ], [ {rb}, %{rhs_end} ]")))
    }

    // @sace-calls float_to_int
    // @sace-calls int_cast
    /// Checked conversion of `v` from `src` to `dst`.
    pub fn cast(&mut self, v: &str, src: &MirType, dst: &MirType) -> Result<String, LlvmError> {
        let (st, dt) = (llvm_ty(src), llvm_ty(dst));
        Ok(match (src, dst) {
            _ if src == dst => v.to_string(),
            (MirType::Int(sw), MirType::Int(dw)) => self.int_cast(v, *sw, *dw),
            (MirType::Int(sw), MirType::Float32 | MirType::Float64) => {
                let instr = if sw.is_signed() { "sitofp" } else { "uitofp" };
                self.assign(&format!("{instr} {st} {v} to {dt}"))
            }
            (MirType::Float32 | MirType::Float64, MirType::Int(dw)) => self.float_to_int(v, src, *dw),
            (MirType::Float32, MirType::Float64) => self.assign(&format!("fpext float {v} to double")),
            (MirType::Float64, MirType::Float32) => self.assign(&format!("fptrunc double {v} to float")),
            (MirType::Bool, MirType::Int(_)) => self.narrow_i64(v, dst),
            (MirType::Int(_), MirType::Bool) => self.bool_of(&format!("icmp ne {st} {v}, 0")),
            (MirType::Int(sw), MirType::Decimal) => {
                let wide = self.widen_i64(v, src);
                let sym = if *sw == IntWidth::UInt64 { "sal_rt_dec_from_u64" } else { "sal_rt_dec_from_int" };
                let h = self.rt_call("i64", sym, &[("i64", wide)]);
                self.check_rt_error();
                h
            }
            (MirType::Decimal, MirType::Int(dw)) => {
                let (sym, from) =
                    if dw.is_signed() { ("sal_rt_dec_to_int", IntWidth::Int64) } else { ("sal_rt_dec_to_u64", IntWidth::UInt64) };
                let raw = self.rt_call("i64", sym, &[("i64", v.to_string())]);
                self.check_rt_error();
                self.int_cast(&raw, from, *dw)
            }
            (MirType::Float32 | MirType::Float64, MirType::Decimal) => {
                let wide = if *src == MirType::Float32 { self.assign(&format!("fpext float {v} to double")) } else { v.to_string() };
                let h = self.rt_call("i64", "sal_rt_dec_from_f64", &[("double", wide)]);
                self.check_rt_error();
                h
            }
            (MirType::Decimal, MirType::Float32 | MirType::Float64) => {
                let d = self.rt_call("double", "sal_rt_dec_to_f64", &[("i64", v.to_string())]);
                if *dst == MirType::Float32 { self.assign(&format!("fptrunc double {d} to float")) } else { d }
            }
            _ if src.same_layout(dst) => v.to_string(),
            _ => return self.err(format!("unsupported cast from {src:?} to {dst:?}")),
        })
    }

    fn int_cast(&mut self, v: &str, sw: IntWidth, dw: IntWidth) -> String {
        let (st, dt) = (int_ty(sw), int_ty(dw));
        if sw == dw || (sw.bit_width() == dw.bit_width() && IntWidth::can_widen(sw, dw)) {
            return v.to_string();
        }
        if IntWidth::can_widen(sw, dw) {
            let ext = if sw.is_signed() { "sext" } else { "zext" };
            return self.assign(&format!("{ext} {st} {v} to {dt}"));
        }
        let v64 = self.widen_i64(v, &MirType::Int(sw));
        let max = int_const(dw.max_val(), &MirType::Int(IntWidth::Int64));
        let bad = match (sw.is_signed(), dw.is_signed()) {
            (true, true) => {
                let min = int_const(dw.min_val(), &MirType::Int(IntWidth::Int64));
                let lo = self.assign(&format!("icmp slt i64 {v64}, {min}"));
                let hi = self.assign(&format!("icmp sgt i64 {v64}, {max}"));
                self.assign(&format!("or i1 {lo}, {hi}"))
            }
            (false, _) => self.assign(&format!("icmp ugt i64 {v64}, {max}")),
            (true, false) => {
                let neg = self.assign(&format!("icmp slt i64 {v64}, 0"));
                if dw.max_val() < sw.max_val() {
                    let hi = self.assign(&format!("icmp sgt i64 {v64}, {max}"));
                    self.assign(&format!("or i1 {neg}, {hi}"))
                } else {
                    neg
                }
            }
        };
        self.trap_if(&bad, TRAP_CAST);
        if dw.bit_width() < 64 { self.assign(&format!("trunc i64 {v64} to {dt}")) } else { v64 }
    }

    fn float_to_int(&mut self, v: &str, src: &MirType, dw: IntWidth) -> String {
        let (cc, lo, hi) = if *src == MirType::Float32 {
            let (cc, lo, hi) = float_to_int_bounds_f32(dw);
            (cc, f64::from(lo), f64::from(hi))
        } else {
            float_to_int_bounds_f64(dw)
        };
        let ft = llvm_ty(src);
        let pred = if cc == FloatCC::GreaterThan { "ogt" } else { "oge" };
        let lo_ok = self.assign(&format!("fcmp {pred} {ft} {v}, {}", float_const(lo)));
        let hi_ok = self.assign(&format!("fcmp olt {ft} {v}, {}", float_const(hi)));
        let ok = self.assign(&format!("and i1 {lo_ok}, {hi_ok}"));
        let bad = self.assign(&format!("xor i1 {ok}, true"));
        self.trap_if(&bad, TRAP_CAST);
        let instr = if dw.is_signed() { "fptosi" } else { "fptoui" };
        self.assign(&format!("{instr} {ft} {v} to {}", int_ty(dw)))
    }
}
