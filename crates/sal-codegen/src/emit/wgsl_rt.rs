//! WGSL runtime helpers: checked 32-bit integer arithmetic (division-free 16-bit split
//! `sal_mul_*`, `sal_rem_i32` as `a - (a / b) * b`), fast-math-safe `sal_div_f32`, checked
//! casts, shift / rotate counts, and array index checks. A failed check sets `sal_fault`,
//! which the host reports as a trap.

use crate::mir::MirType;
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WgslScalar {
    I32,
    U32,
    F32,
}

/// The WGSL 32-bit scalar of `ty` (`None` for `Bool`, aggregates and other widths).
pub(super) const fn wgsl_scalar(ty: &MirType) -> Option<WgslScalar> {
    match ty {
        MirType::Int(IntWidth::Int32) => Some(WgslScalar::I32),
        MirType::Int(IntWidth::UInt32) => Some(WgslScalar::U32),
        MirType::Float32 => Some(WgslScalar::F32),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum WgslHelper {
    AddI32,
    SubI32,
    MulI32,
    DivI32,
    RemI32,
    NegI32,
    AddU32,
    SubU32,
    MulU32,
    DivU32,
    RemU32,
    DivF32,
    I32ToU32,
    U32ToI32,
    F32ToI32,
    F32ToU32,
    CountI32,
    CountU32,
    IndexI32,
    IndexU32,
    RotlI32,
    RotrI32,
    RotlU32,
    RotrU32,
}

pub(super) const fn wgsl_helper_name(h: WgslHelper) -> &'static str {
    match h {
        WgslHelper::AddI32 => "sal_add_i32",
        WgslHelper::SubI32 => "sal_sub_i32",
        WgslHelper::MulI32 => "sal_mul_i32",
        WgslHelper::DivI32 => "sal_div_i32",
        WgslHelper::RemI32 => "sal_rem_i32",
        WgslHelper::NegI32 => "sal_neg_i32",
        WgslHelper::AddU32 => "sal_add_u32",
        WgslHelper::SubU32 => "sal_sub_u32",
        WgslHelper::MulU32 => "sal_mul_u32",
        WgslHelper::DivU32 => "sal_div_u32",
        WgslHelper::RemU32 => "sal_rem_u32",
        WgslHelper::DivF32 => "sal_div_f32",
        WgslHelper::I32ToU32 => "sal_i32_to_u32",
        WgslHelper::U32ToI32 => "sal_u32_to_i32",
        WgslHelper::F32ToI32 => "sal_f32_to_i32",
        WgslHelper::F32ToU32 => "sal_f32_to_u32",
        WgslHelper::CountI32 => "sal_count_i32",
        WgslHelper::CountU32 => "sal_count_u32",
        WgslHelper::IndexI32 => "sal_index_i32",
        WgslHelper::IndexU32 => "sal_index_u32",
        WgslHelper::RotlI32 => "sal_rotl_i32",
        WgslHelper::RotrI32 => "sal_rotr_i32",
        WgslHelper::RotlU32 => "sal_rotl_u32",
        WgslHelper::RotrU32 => "sal_rotr_u32",
    }
}

/// `true` for every helper that may set `sal_fault` (all but `sal_div_f32` and the rotates).
pub(super) const fn wgsl_helper_faults(h: WgslHelper) -> bool {
    !matches!(h, WgslHelper::DivF32 | WgslHelper::RotlI32 | WgslHelper::RotrI32 | WgslHelper::RotlU32 | WgslHelper::RotrU32)
}

/// Checked helper for arithmetic `op` on `scalar` (`None`: a plain WGSL operator).
pub(super) const fn wgsl_bin_helper(scalar: WgslScalar, op: BinOp) -> Option<WgslHelper> {
    match (scalar, op) {
        (WgslScalar::I32, BinOp::Add) => Some(WgslHelper::AddI32),
        (WgslScalar::I32, BinOp::Sub) => Some(WgslHelper::SubI32),
        (WgslScalar::I32, BinOp::Mul) => Some(WgslHelper::MulI32),
        (WgslScalar::I32, BinOp::Div) => Some(WgslHelper::DivI32),
        (WgslScalar::I32, BinOp::Rem) => Some(WgslHelper::RemI32),
        (WgslScalar::U32, BinOp::Add) => Some(WgslHelper::AddU32),
        (WgslScalar::U32, BinOp::Sub) => Some(WgslHelper::SubU32),
        (WgslScalar::U32, BinOp::Mul) => Some(WgslHelper::MulU32),
        (WgslScalar::U32, BinOp::Div) => Some(WgslHelper::DivU32),
        (WgslScalar::U32, BinOp::Rem) => Some(WgslHelper::RemU32),
        (WgslScalar::F32, BinOp::Div) => Some(WgslHelper::DivF32),
        _ => None,
    }
}

/// Checked conversion helper between two 32-bit scalars (`None`: a plain `T(x)` conversion).
pub(super) const fn wgsl_cast_helper(src: WgslScalar, dst: WgslScalar) -> Option<WgslHelper> {
    match (src, dst) {
        (WgslScalar::I32, WgslScalar::U32) => Some(WgslHelper::I32ToU32),
        (WgslScalar::U32, WgslScalar::I32) => Some(WgslHelper::U32ToI32),
        (WgslScalar::F32, WgslScalar::I32) => Some(WgslHelper::F32ToI32),
        (WgslScalar::F32, WgslScalar::U32) => Some(WgslHelper::F32ToU32),
        _ => None,
    }
}

const fn wgsl_i32_helper_body(helper: WgslHelper) -> Option<&'static str> {
    match helper {
        WgslHelper::AddI32 => Some("\
fn sal_add_i32(a: i32, b: i32) -> i32 {
    let ua: u32 = bitcast<u32>(a);
    let ub: u32 = bitcast<u32>(b);
    let ur: u32 = ua + ub;
    if ((((ur ^ ua) & (ur ^ ub)) & 0x80000000u) != 0u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(ur);
}\n\n"),
        WgslHelper::SubI32 => Some("\
fn sal_sub_i32(a: i32, b: i32) -> i32 {
    let ua: u32 = bitcast<u32>(a);
    let ub: u32 = bitcast<u32>(b);
    let ur: u32 = ua - ub;
    if ((((ua ^ ub) & (ua ^ ur)) & 0x80000000u) != 0u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(ur);
}\n\n"),
        WgslHelper::MulI32 => Some("\
fn sal_mul_i32(a: i32, b: i32) -> i32 {
    if (a == 0i || b == 0i) { return 0i; }
    let neg: bool = (a < 0i) != (b < 0i);
    let ua: u32 = select(bitcast<u32>(a), 0u - bitcast<u32>(a), a < 0i);
    let ub: u32 = select(bitcast<u32>(b), 0u - bitcast<u32>(b), b < 0i);
    let a_hi: u32 = ua >> 16u;
    let a_lo: u32 = ua & 0xffffu;
    let b_hi: u32 = ub >> 16u;
    let b_lo: u32 = ub & 0xffffu;
    if (a_hi != 0u && b_hi != 0u) { sal_fault = 1u; return 0i; }
    let mid: u32 = a_hi * b_lo + a_lo * b_hi;
    if ((mid >> 16u) != 0u) { sal_fault = 1u; return 0i; }
    let lo: u32 = a_lo * b_lo;
    let prod: u32 = lo + (mid << 16u);
    if (prod < lo) { sal_fault = 1u; return 0i; }
    if (neg) {
        if (prod > 2147483648u) { sal_fault = 1u; return 0i; }
        return bitcast<i32>(0u - prod);
    }
    if (prod > 2147483647u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(prod);
}\n\n"),
        WgslHelper::DivI32 => Some("\
fn sal_div_i32(a: i32, b: i32) -> i32 {
    if (b == 0i || (bitcast<u32>(a) == 0x80000000u && b == -1i)) { sal_fault = 1u; return 0i; }
    return a / b;
}\n\n"),
        WgslHelper::RemI32 => Some("\
fn sal_rem_i32(a: i32, b: i32) -> i32 {
    if (b == 0i || (bitcast<u32>(a) == 0x80000000u && b == -1i)) { sal_fault = 1u; return 0i; }
    let q: i32 = a / b;
    return a - q * b;
}\n\n"),
        WgslHelper::NegI32 => Some("\
fn sal_neg_i32(a: i32) -> i32 {
    let ua: u32 = bitcast<u32>(a);
    if (ua == 0x80000000u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(0u - ua);
}\n\n"),
        _ => None,
    }
}

const fn wgsl_other_helper_body(helper: WgslHelper) -> &'static str {
    match helper {
        WgslHelper::AddU32 => "\
fn sal_add_u32(a: u32, b: u32) -> u32 {
    if (a > 4294967295u - b) { sal_fault = 1u; return 0u; }
    return a + b;
}\n\n",
        WgslHelper::SubU32 => "\
fn sal_sub_u32(a: u32, b: u32) -> u32 {
    if (a < b) { sal_fault = 1u; return 0u; }
    return a - b;
}\n\n",
        WgslHelper::MulU32 => "\
fn sal_mul_u32(a: u32, b: u32) -> u32 {
    let a_hi: u32 = a >> 16u;
    let a_lo: u32 = a & 0xffffu;
    let b_hi: u32 = b >> 16u;
    let b_lo: u32 = b & 0xffffu;
    if (a_hi != 0u && b_hi != 0u) { sal_fault = 1u; return 0u; }
    let mid: u32 = a_hi * b_lo + a_lo * b_hi;
    if ((mid >> 16u) != 0u) { sal_fault = 1u; return 0u; }
    let lo: u32 = a_lo * b_lo;
    let prod: u32 = lo + (mid << 16u);
    if (prod < lo) { sal_fault = 1u; return 0u; }
    return prod;
}\n\n",
        WgslHelper::DivU32 => "\
fn sal_div_u32(a: u32, b: u32) -> u32 {
    if (b == 0u) { sal_fault = 1u; return 0u; }
    return a / b;
}\n\n",
        WgslHelper::RemU32 => "\
fn sal_rem_u32(a: u32, b: u32) -> u32 {
    if (b == 0u) { sal_fault = 1u; return 0u; }
    return a % b;
}\n\n",
        WgslHelper::DivF32 => "\
fn sal_div_f32(a: f32, b: f32) -> f32 {
    if (b == 0.0) {
        if (a == 0.0 || (bitcast<u32>(a) & 0x7fffffffu) > 0x7f800000u) { return bitcast<f32>(0x7fc00000u); }
        return select(bitcast<f32>(0x7f800000u), bitcast<f32>(0xff800000u), ((bitcast<u32>(a) ^ bitcast<u32>(b)) & 0x80000000u) != 0u);
    }
    return a / b;
}\n\n",
        WgslHelper::I32ToU32 => "\
fn sal_i32_to_u32(a: i32) -> u32 {
    if (a < 0) { sal_fault = 1u; return 0u; }
    return u32(a);
}\n\n",
        WgslHelper::U32ToI32 => "\
fn sal_u32_to_i32(a: u32) -> i32 {
    if (a > 2147483647u) { sal_fault = 1u; return 0; }
    return i32(a);
}\n\n",
        WgslHelper::F32ToI32 => "\
fn sal_f32_to_i32(x: f32) -> i32 {
    let bits: u32 = bitcast<u32>(x);
    if ((bits & 0x7f800000u) == 0x7f800000u || x < -2147483648.0 || x >= 2147483648.0) { sal_fault = 1u; return 0; }
    return i32(x);
}\n\n",
        WgslHelper::F32ToU32 => "\
fn sal_f32_to_u32(x: f32) -> u32 {
    let bits: u32 = bitcast<u32>(x);
    if ((bits & 0x7f800000u) == 0x7f800000u || x <= -1.0 || x >= 4294967296.0) { sal_fault = 1u; return 0u; }
    return u32(trunc(x));
}\n\n",
        _ => "",
    }
}

/// WGSL source of the shift / rotate count, index and rotate helpers. Counts are checked
/// first, so the rotates see `0 <= n < 32`.
const fn wgsl_bit_helper_body(helper: WgslHelper) -> &'static str {
    match helper {
        WgslHelper::CountI32 => "\
fn sal_count_i32(n: i32) -> u32 {
    if (n < 0i || n >= 32i) { sal_fault = 1u; return 0u; }
    return u32(n);
}\n\n",
        WgslHelper::CountU32 => "\
fn sal_count_u32(n: u32) -> u32 {
    if (n >= 32u) { sal_fault = 1u; return 0u; }
    return n;
}\n\n",
        WgslHelper::IndexI32 => "\
fn sal_index_i32(i: i32, n: u32) -> u32 {
    if (i < 0i || u32(i) >= n) { sal_fault = 1u; return 0u; }
    return u32(i);
}\n\n",
        WgslHelper::IndexU32 => "\
fn sal_index_u32(i: u32, n: u32) -> u32 {
    if (i >= n) { sal_fault = 1u; return 0u; }
    return i;
}\n\n",
        WgslHelper::RotlI32 => "\
fn sal_rotl_i32(a: i32, n: u32) -> i32 {
    let u: u32 = bitcast<u32>(a);
    return bitcast<i32>((u << n) | (u >> ((32u - n) % 32u)));
}\n\n",
        WgslHelper::RotrI32 => "\
fn sal_rotr_i32(a: i32, n: u32) -> i32 {
    let u: u32 = bitcast<u32>(a);
    return bitcast<i32>((u >> n) | (u << ((32u - n) % 32u)));
}\n\n",
        WgslHelper::RotlU32 => "\
fn sal_rotl_u32(a: u32, n: u32) -> u32 {
    return (a << n) | (a >> ((32u - n) % 32u));
}\n\n",
        WgslHelper::RotrU32 => "\
fn sal_rotr_u32(a: u32, n: u32) -> u32 {
    return (a >> n) | (a << ((32u - n) % 32u));
}\n\n",
        _ => "",
    }
}

/// Writes `var<private> sal_fault` (when `needs_fault` or any checked helper is used) and
/// every helper in `used`. `sal_div_f32` alone never faults.
// @sace-calls wgsl_i32_helper_body
// @sace-calls wgsl_other_helper_body
// @sace-calls wgsl_bit_helper_body
pub(super) fn emit_wgsl_helpers(out: &mut String, used: &BTreeSet<WgslHelper>, needs_fault: bool) {
    if needs_fault || used.iter().any(|&h| h != WgslHelper::DivF32) {
        out.push_str("var<private> sal_fault: u32 = 0u;\n\n");
    }
    for &helper in used {
        let body = match wgsl_i32_helper_body(helper) {
            Some(b) => b,
            None if wgsl_bit_helper_body(helper).is_empty() => wgsl_other_helper_body(helper),
            None => wgsl_bit_helper_body(helper),
        };
        out.push_str(body);
    }
}
