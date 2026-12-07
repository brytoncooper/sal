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
    I32ToU32,
    U32ToI32,
    F32ToI32,
    F32ToU32,
}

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
        WgslHelper::I32ToU32 => "sal_i32_to_u32",
        WgslHelper::U32ToI32 => "sal_u32_to_i32",
        WgslHelper::F32ToI32 => "sal_f32_to_i32",
        WgslHelper::F32ToU32 => "sal_f32_to_u32",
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

pub fn emit_wgsl_helpers(out: &mut String, used: &BTreeSet<WgslHelper>) {
    if used.is_empty() {
        return;
    }
    out.push_str("var<private> sal_fault: u32 = 0u;\n\n");
    for &helper in used {
        out.push_str(match helper {
            WgslHelper::AddI32 => "\
fn sal_add_i32(a: i32, b: i32) -> i32 {
    if ((b > 0 && a > 2147483647 - b) || (b < 0 && a < -2147483648 - b)) { sal_fault = 1u; return 0; }
    return a + b;
}\n\n",
            WgslHelper::SubI32 => "\
fn sal_sub_i32(a: i32, b: i32) -> i32 {
    if ((b < 0 && a > 2147483647 + b) || (b > 0 && a < -2147483648 + b)) { sal_fault = 1u; return 0; }
    return a - b;
}\n\n",
            WgslHelper::MulI32 => "\
fn sal_mul_i32(a: i32, b: i32) -> i32 {
    if ((a == -2147483648 && b == -1) || (b == -2147483648 && a == -1)) { sal_fault = 1u; return 0; }
    let p: i32 = a * b;
    if (b != 0 && p / b != a) { sal_fault = 1u; return 0; }
    return p;
}\n\n",
            WgslHelper::DivI32 => "\
fn sal_div_i32(a: i32, b: i32) -> i32 {
    if (b == 0 || (a == -2147483648 && b == -1)) { sal_fault = 1u; return 0; }
    return a / b;
}\n\n",
            WgslHelper::RemI32 => "\
fn sal_rem_i32(a: i32, b: i32) -> i32 {
    if (b == 0 || (a == -2147483648 && b == -1)) { sal_fault = 1u; return 0; }
    return a % b;
}\n\n",
            WgslHelper::NegI32 => "\
fn sal_neg_i32(a: i32) -> i32 {
    if (a == -2147483648) { sal_fault = 1u; return 0; }
    return -a;
}\n\n",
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
    if (b != 0u && a > 4294967295u / b) { sal_fault = 1u; return 0u; }
    return a * b;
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
        });
    }
}
