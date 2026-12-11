//! Rust runtime preamble: the `sal_trap` sink, checked-arithmetic / cast / shift / index
//! helpers registered on first use, and the exact `Decimal128` (`SalDecimal`) implementation.

use crate::mir::{TRAP_ASSERT, TRAP_BOUNDS, TRAP_CAST, TRAP_CONTRACT, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Which runtime helpers the emitted module references.
#[derive(Default)]
pub struct RsUses {
    pub arith_widths: BTreeSet<IntWidth>,
    pub uses_narrow: bool,
    pub float_to_int: BTreeSet<(bool, IntWidth)>,
    pub uses_decimal: bool,
    pub uses_trap: bool,
    /// Shift / rotate / index / view helpers, emitted verbatim.
    pub helpers: BTreeSet<String>,
}

pub fn rs_int_info(w: IntWidth) -> (&'static str, bool) {
    match w {
        IntWidth::Int8 => ("i8", true),
        IntWidth::Int16 => ("i16", true),
        IntWidth::Int32 => ("i32", true),
        IntWidth::Int64 => ("i64", true),
        IntWidth::UInt8 => ("u8", false),
        IntWidth::UInt16 => ("u16", false),
        IntWidth::UInt32 => ("u32", false),
        IntWidth::UInt64 => ("u64", false),
    }
}

/// The `sal_trap` message of a `SAL-MIR` `TrapIf` code.
pub fn rs_trap_message(code: u8) -> &'static str {
    match code {
        TRAP_OVERFLOW => "sal: integer overflow",
        TRAP_DIV_ZERO => "sal: integer division error",
        TRAP_CAST => "sal: integer cast out of range",
        TRAP_CONTRACT => "SAL contract violation",
        TRAP_BOUNDS => "sal: array index out of bounds",
        TRAP_ASSERT => "sal: assertion failed",
        _ => "sal: trap",
    }
}

/// Registers `sal_{shl,shr,rotl,rotr}_{T}_{C}`: traps unless `0 <= n < T::BITS`.
pub fn rs_shift_helper(uses: &mut RsUses, op: &str, w: IntWidth, cw: IntWidth) -> String {
    let ((t, _), (ct, _)) = (rs_int_info(w), rs_int_info(cw));
    let name = format!("sal_{op}_{t}_{ct}");
    let method = match op {
        "shl" => "wrapping_shl",
        "shr" => "wrapping_shr",
        "rotl" => "rotate_left",
        _ => "rotate_right",
    };
    uses.uses_trap = true;
    uses.helpers.insert(format!(
        "fn {name}(a: {t}, n: {ct}) -> {t} {{ match <u32 as std::convert::TryFrom<{ct}>>::try_from(n) {{ Ok(c) if c < {t}::BITS => a.{method}(c), _ => sal_trap(\"sal: shift count out of range\") }} }}\n"
    ));
    name
}

/// Registers `sal_idx_{C}`: converts an index to `usize`, trapping unless `0 <= i < n`.
pub fn rs_index_helper(uses: &mut RsUses, cw: IntWidth) -> String {
    let (ct, _) = rs_int_info(cw);
    let name = format!("sal_idx_{ct}");
    uses.uses_trap = true;
    uses.helpers.insert(format!(
        "fn {name}(i: {ct}, n: usize) -> usize {{ match <usize as std::convert::TryFrom<{ct}>>::try_from(i) {{ Ok(v) if v < n => v, _ => sal_trap(\"sal: array index out of bounds\") }} }}\n"
    ));
    name
}

/// Registers the bounds-checked `sal_slice_sub` / `sal_slice_get` view helpers.
pub fn rs_use_views(uses: &mut RsUses) {
    uses.uses_trap = true;
    uses.helpers.insert(super::super::p112_views::RUST_VIEWS.to_string());
}

fn rs_needs_trap(uses: &RsUses) -> bool {
    !uses.arith_widths.is_empty()
        || uses.uses_narrow
        || !uses.float_to_int.is_empty()
        || uses.uses_decimal
        || uses.uses_trap
}

fn emit_rs_arith_width(out: &mut String, w: IntWidth) {
    let (t, signed) = rs_int_info(w);
    let _ = writeln!(
        out,
        "fn sal_add_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_add(b) {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}\n\
         fn sal_sub_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_sub(b) {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}\n\
         fn sal_mul_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_mul(b) {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}\n\
         fn sal_div_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_div(b) {{ Some(v) => v, None => sal_trap(\"sal: integer division error\") }} }}\n\
         fn sal_rem_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_rem(b) {{ Some(v) => v, None => sal_trap(\"sal: integer remainder error\") }} }}"
    );
    if signed {
        let _ = writeln!(
            out,
            "fn sal_neg_{t}(a: {t}) -> {t} {{ match a.checked_neg() {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}"
        );
    }
}

fn emit_rs_float_to_int(out: &mut String, is_f32: bool, dst: IntWidth) {
    let ft = if is_f32 { "f32" } else { "f64" };
    let (dt, _) = rs_int_info(dst);
    let cond = match (is_f32, dst) {
        (false, IntWidth::Int8) => "x > -129.0 && x < 128.0",
        (false, IntWidth::Int16) => "x > -32769.0 && x < 32768.0",
        (false, IntWidth::Int32) => "x > -2147483649.0 && x < 2147483648.0",
        (false, IntWidth::Int64) => "x >= -9223372036854775808.0 && x < 9223372036854775808.0",
        (false, IntWidth::UInt8) => "x > -1.0 && x < 256.0",
        (false, IntWidth::UInt16) => "x > -1.0 && x < 65536.0",
        (false, IntWidth::UInt32) => "x > -1.0 && x < 4294967296.0",
        (false, IntWidth::UInt64) => "x > -1.0 && x < 18446744073709551616.0",
        (true, IntWidth::Int8) => "x > -129.0_f32 && x < 128.0_f32",
        (true, IntWidth::Int16) => "x > -32769.0_f32 && x < 32768.0_f32",
        (true, IntWidth::Int32) => "x >= -2147483648.0_f32 && x < 2147483648.0_f32",
        (true, IntWidth::Int64) => "x >= -9223372036854775808.0_f32 && x < 9223372036854775808.0_f32",
        (true, IntWidth::UInt8) => "x > -1.0_f32 && x < 256.0_f32",
        (true, IntWidth::UInt16) => "x > -1.0_f32 && x < 65536.0_f32",
        (true, IntWidth::UInt32) => "x > -1.0_f32 && x < 4294967296.0_f32",
        (true, IntWidth::UInt64) => "x > -1.0_f32 && x < 18446744073709551616.0_f32",
    };
    let _ = writeln!(
        out,
        "fn sal_{ft}_to_{dt}(x: {ft}) -> {dt} {{ if !({cond}) {{ sal_trap(\"sal: float cast out of range\"); }} x as {dt} }}"
    );
}

const RS_DEC_U256: &str = r#"#[derive(Debug, Clone, Copy)]
pub struct SalDecimal { pub mantissa: i128, pub scale: u8 }

const SAL_DEC_MAX_COEFF: u128 = 9_999_999_999_999_999_999_999_999_999_999_999;
type SalU256 = [u64; 4];

fn sal_u256_from(v: u128) -> SalU256 { [v as u64, (v >> 64) as u64, 0, 0] }
fn sal_u256_cmp(a: SalU256, b: SalU256) -> std::cmp::Ordering {
    for i in (0..4).rev() {
        let ord = a[i].cmp(&b[i]);
        if ord != std::cmp::Ordering::Equal { return ord; }
    }
    std::cmp::Ordering::Equal
}
fn sal_u256_add(a: SalU256, b: SalU256) -> SalU256 {
    let mut r = [0u64; 4];
    let mut c = 0u128;
    for i in 0..4 {
        let s = u128::from(a[i]) + u128::from(b[i]) + c;
        r[i] = s as u64;
        c = s >> 64;
    }
    r
}
fn sal_u256_sub(a: SalU256, b: SalU256) -> SalU256 {
    let mut r = [0u64; 4];
    let mut br = 0u128;
    for i in 0..4 {
        let av = u128::from(a[i]);
        let bv = u128::from(b[i]) + br;
        if av >= bv { r[i] = (av - bv) as u64; br = 0; }
        else { r[i] = ((1u128 << 64) + av - bv) as u64; br = 1; }
    }
    r
}
fn sal_u256_mul_u64(a: SalU256, rhs: u64) -> SalU256 {
    let mut r = [0u64; 4];
    let mut c = 0u128;
    for i in 0..4 {
        let p = u128::from(a[i]) * u128::from(rhs) + c;
        r[i] = p as u64;
        c = p >> 64;
    }
    r
}
fn sal_u256_mul_u128(a: u128, b: u128) -> SalU256 {
    let (al, ah, bl, bh) = (a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64);
    let (p00, p01, p10, p11) = (
        u128::from(al) * u128::from(bl), u128::from(al) * u128::from(bh),
        u128::from(ah) * u128::from(bl), u128::from(ah) * u128::from(bh),
    );
    let m1 = (p00 >> 64) + u128::from(p01 as u64) + u128::from(p10 as u64);
    let m2 = (m1 >> 64) + (p01 >> 64) + (p10 >> 64) + u128::from(p11 as u64);
    [p00 as u64, m1 as u64, m2 as u64, ((m2 >> 64) + (p11 >> 64)) as u64]
}
fn sal_u256_mul_pow10(mut v: SalU256, mut exp: u32) -> SalU256 {
    while exp >= 18 { v = sal_u256_mul_u64(v, 1_000_000_000_000_000_000); exp -= 18; }
    if exp > 0 { v = sal_u256_mul_u64(v, 10u64.pow(exp)); }
    v
}
fn sal_u256_div_rem_10(v: SalU256) -> (SalU256, u64) {
    let mut r = [0u64; 4];
    let mut rem = 0u128;
    for i in (0..4).rev() {
        let cur = (rem << 64) | u128::from(v[i]);
        r[i] = (cur / 10) as u64;
        rem = cur % 10;
    }
    (r, rem as u64)
}
fn sal_dec_mk_wide(neg: bool, mut mag: SalU256, mut scale: u32) -> SalDecimal {
    if (mag[0] | mag[1] | mag[2] | mag[3]) == 0 { return SalDecimal { mantissa: 0, scale: 0 }; }
    while scale > 0 {
        let (q, rem) = sal_u256_div_rem_10(mag);
        if rem != 0 { break; }
        mag = q; scale -= 1;
    }
    if scale > 28 || mag[2] != 0 || mag[3] != 0 { sal_trap("sal: decimal overflow"); }
    let m = u128::from(mag[0]) | (u128::from(mag[1]) << 64);
    if m > SAL_DEC_MAX_COEFF { sal_trap("sal: decimal overflow"); }
    SalDecimal { mantissa: if neg { -(m as i128) } else { m as i128 }, scale: scale as u8 }
}
"#;

const RS_DEC_METHODS: &str = r#"impl SalDecimal {
    pub fn from_int(v: i64) -> Self { Self { mantissa: i128::from(v), scale: 0 } }
    pub fn from_u64(v: u64) -> Self { Self { mantissa: i128::from(v), scale: 0 } }
    pub fn from_scaled(m: i64, s: i64) -> Self {
        if !(0..=28).contains(&s) { sal_trap("sal: decimal scale overflow"); }
        Self { mantissa: i128::from(m), scale: s as u8 }
    }
    pub fn parse(s: &str) -> Self {
        let t = s.trim();
        if t.is_empty() { sal_trap("sal: invalid decimal"); }
        let (neg, rest) = if let Some(r) = t.strip_prefix('-') { (true, r) }
            else if let Some(r) = t.strip_prefix('+') { (false, r) } else { (false, t) };
        let (int_p, frac_p) = match rest.split_once('.') { Some((a, b)) => (a, b), None => (rest, "") };
        if int_p.is_empty() && frac_p.is_empty() { sal_trap("sal: invalid decimal"); }
        let mut mag: u128 = 0;
        let mut digits = 0u32;
        for b in int_p.bytes().chain(frac_p.bytes()) {
            if !b.is_ascii_digit() { sal_trap("sal: invalid decimal"); }
            let d = u128::from(b - b'0');
            if mag != 0 || d != 0 { digits += 1; }
            if digits > 34 { sal_trap("sal: decimal overflow"); }
            mag = mag * 10 + d;
            if mag > SAL_DEC_MAX_COEFF { sal_trap("sal: decimal overflow"); }
        }
        let sc = match <u8 as std::convert::TryFrom<usize>>::try_from(frac_p.len()) { Ok(v) if v <= 28 => v, _ => sal_trap("sal: decimal scale overflow") };
        Self { mantissa: if neg { -(mag as i128) } else { mag as i128 }, scale: sc }
    }
    pub fn from_f64(v: f64) -> Self {
        if !v.is_finite() { sal_trap("sal: non-finite float to decimal"); }
        let d = Self::parse(&v.to_string());
        sal_dec_mk_wide(d.mantissa < 0, sal_u256_from(d.mantissa.unsigned_abs()), u32::from(d.scale))
    }
    pub fn neg(self) -> Self { Self { mantissa: -self.mantissa, scale: self.scale } }
    pub fn add(self, rhs: Self) -> Self {
        let ts = self.scale.max(rhs.scale);
        let am = sal_u256_mul_pow10(sal_u256_from(self.mantissa.unsigned_abs()), u32::from(ts - self.scale));
        let bm = sal_u256_mul_pow10(sal_u256_from(rhs.mantissa.unsigned_abs()), u32::from(ts - rhs.scale));
        let (an, bn) = (self.mantissa < 0, rhs.mantissa < 0);
        if an == bn { return sal_dec_mk_wide(an, sal_u256_add(am, bm), u32::from(ts)); }
        match sal_u256_cmp(am, bm) {
            std::cmp::Ordering::Equal => Self { mantissa: 0, scale: 0 },
            std::cmp::Ordering::Greater => sal_dec_mk_wide(an, sal_u256_sub(am, bm), u32::from(ts)),
            std::cmp::Ordering::Less => sal_dec_mk_wide(bn, sal_u256_sub(bm, am), u32::from(ts)),
        }
    }
    pub fn sub(self, rhs: Self) -> Self { self.add(rhs.neg()) }
    pub fn mul(self, rhs: Self) -> Self {
        let m = sal_u256_mul_u128(self.mantissa.unsigned_abs(), rhs.mantissa.unsigned_abs());
        sal_dec_mk_wide((self.mantissa < 0) != (rhs.mantissa < 0), m, u32::from(self.scale) + u32::from(rhs.scale))
    }
    pub fn cmp_val(self, other: Self) -> std::cmp::Ordering {
        match (self.mantissa.cmp(&0), other.mantissa.cmp(&0)) {
            (std::cmp::Ordering::Equal, std::cmp::Ordering::Equal) => return std::cmp::Ordering::Equal,
            (std::cmp::Ordering::Less | std::cmp::Ordering::Equal, std::cmp::Ordering::Greater)
            | (std::cmp::Ordering::Less, std::cmp::Ordering::Equal) => return std::cmp::Ordering::Less,
            (std::cmp::Ordering::Greater | std::cmp::Ordering::Equal, std::cmp::Ordering::Less)
            | (std::cmp::Ordering::Greater, std::cmp::Ordering::Equal) => return std::cmp::Ordering::Greater,
            _ => {}
        }
        let lhs = sal_u256_mul_pow10(sal_u256_from(self.mantissa.unsigned_abs()), u32::from(other.scale));
        let rhs = sal_u256_mul_pow10(sal_u256_from(other.mantissa.unsigned_abs()), u32::from(self.scale));
        if self.mantissa > 0 { sal_u256_cmp(lhs, rhs) } else { sal_u256_cmp(rhs, lhs) }
    }
    pub fn mantissa_i64(self) -> i64 {
        match <i64 as std::convert::TryFrom<i128>>::try_from(self.mantissa) { Ok(v) => v, Err(_) => sal_trap("sal: decimal mantissa overflow") }
    }
    pub fn scale_i64(self) -> i64 { i64::from(self.scale) }
    fn trunc_i128(self) -> i128 {
        let mut v = self.mantissa;
        for _ in 0..self.scale { v /= 10; }
        v
    }
    pub fn to_i64(self) -> i64 {
        match <i64 as std::convert::TryFrom<i128>>::try_from(self.trunc_i128()) { Ok(v) => v, Err(_) => sal_trap("sal: decimal out of i64 range") }
    }
    pub fn to_u64(self) -> u64 {
        match <u64 as std::convert::TryFrom<i128>>::try_from(self.trunc_i128()) { Ok(v) => v, Err(_) => sal_trap("sal: decimal out of u64 range") }
    }
    pub fn to_f64(self) -> f64 {
        let mut v = self.mantissa as f64;
        for _ in 0..self.scale { v /= 10.0; }
        v
    }
}
impl PartialEq for SalDecimal { fn eq(&self, other: &Self) -> bool { self.cmp_val(*other) == std::cmp::Ordering::Equal } }
impl Eq for SalDecimal {}
impl PartialOrd for SalDecimal { fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) } }
impl Ord for SalDecimal { fn cmp(&self, other: &Self) -> std::cmp::Ordering { self.cmp_val(*other) } }
"#;

pub fn emit_rs_preamble(out: &mut String, uses: &RsUses) {
    out.push_str(
        "// Generated by SAL Stage 0 — lifetime-free Rust (MVS -> &T / &mut T / T)\n\
         #![forbid(unsafe_code)]\n\
         #![allow(non_snake_case, unused_parens, dead_code, unused_variables, unused_mut, unused_assignments, unreachable_code, unreachable_patterns, unused_comparisons, unconditional_recursion, non_camel_case_types)]\n\n",
    );
    if rs_needs_trap(uses) {
        out.push_str("fn sal_trap(msg: &'static str) -> ! { std::panic::panic_any(msg) }\n");
    }
    for &w in &uses.arith_widths {
        emit_rs_arith_width(out, w);
    }
    for helper in &uses.helpers {
        out.push_str(helper);
    }
    if uses.uses_narrow {
        out.push_str(
            "fn sal_narrow<S, D: std::convert::TryFrom<S>>(x: S) -> D { match D::try_from(x) { Ok(v) => v, Err(_) => sal_trap(\"sal: integer cast out of range\") } }\n",
        );
    }
    for &(is_f32, dst) in &uses.float_to_int {
        emit_rs_float_to_int(out, is_f32, dst);
    }
    if uses.uses_decimal {
        out.push_str(RS_DEC_U256);
        out.push_str(RS_DEC_METHODS);
    }
    if rs_needs_trap(uses) {
        out.push('\n');
    }
}
