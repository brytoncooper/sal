use super::super::EmitContext;
use sal_core::ast::{BinOp, TypeExpr};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WgslScalar {
    I32,
    U32,
    F32,
}

pub const fn wgsl_scalar_name(s: WgslScalar) -> &'static str {
    match s {
        WgslScalar::I32 => "i32",
        WgslScalar::U32 => "u32",
        WgslScalar::F32 => "f32",
    }
}

pub fn wgsl_scalar_sal_type(s: WgslScalar) -> TypeExpr {
    match s {
        WgslScalar::I32 => TypeExpr::named("Int32"),
        WgslScalar::U32 => TypeExpr::named("UInt32"),
        WgslScalar::F32 => TypeExpr::named("Float32"),
    }
}

pub fn wgsl_scalar_of_name(name: &str) -> Option<WgslScalar> {
    match name {
        "Float32" => Some(WgslScalar::F32),
        "Int32" => Some(WgslScalar::I32),
        "UInt32" => Some(WgslScalar::U32),
        _ => None,
    }
}

pub fn wgsl_scalar_of(ty: Option<&TypeExpr>, ctx: &EmitContext) -> Option<WgslScalar> {
    match ctx.resolve_base(ty?) {
        TypeExpr::Named(n) => wgsl_scalar_of_name(n),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum WgslHelper {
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
    /// Phase 1.1.1 shift / rotate / index / assert helpers.
    P111(super::wgsl_p111::WgslP111),
}

// @sace-calls wgsl_p111_name
pub const fn wgsl_helper_name(h: WgslHelper) -> &'static str {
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
        WgslHelper::P111(h) => super::wgsl_p111::wgsl_p111_name(h),
    }
}

pub const fn wgsl_bin_helper(scalar: WgslScalar, op: BinOp) -> Option<WgslHelper> {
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

pub(super) fn wgsl_cast_expr(
    src: WgslScalar,
    dst: WgslScalar,
    inner: &str,
    helpers: &mut BTreeSet<WgslHelper>,
    setup: &mut super::WgslSetup,
) -> String {
    let helper = match (src, dst) {
        (WgslScalar::I32, WgslScalar::U32) => Some(WgslHelper::I32ToU32),
        (WgslScalar::U32, WgslScalar::I32) => Some(WgslHelper::U32ToI32),
        (WgslScalar::F32, WgslScalar::I32) => Some(WgslHelper::F32ToI32),
        (WgslScalar::F32, WgslScalar::U32) => Some(WgslHelper::F32ToU32),
        _ => None,
    };
    if let Some(h) = helper {
        helpers.insert(h);
        setup.call(format!("{}({inner})", wgsl_helper_name(h)))
    } else {
        format!("{}({inner})", wgsl_scalar_name(dst))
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

// @sace-calls wgsl_p111_body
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
        return select(bitcast<f32>(0x7f800000u), bitcast<f32>(0xff800000u), a < 0.0);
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
        WgslHelper::P111(h) => super::wgsl_p111::wgsl_p111_body(h),
        _ => "",
    }
}

// @sace-calls wgsl_i32_helper_body
// @sace-calls wgsl_other_helper_body
pub fn emit_wgsl_helpers(out: &mut String, used: &BTreeSet<WgslHelper>, needs_fault: bool) {
    let emit_fault = needs_fault || used.iter().any(|&h| h != WgslHelper::DivF32);
    if !emit_fault && used.is_empty() {
        return;
    }
    if emit_fault {
        out.push_str("var<private> sal_fault: u32 = 0u;\n\n");
    }
    for &helper in used {
        let body = if let Some(b) = wgsl_i32_helper_body(helper) {
            b
        } else {
            wgsl_other_helper_body(helper)
        };
        out.push_str(body);
    }
}
