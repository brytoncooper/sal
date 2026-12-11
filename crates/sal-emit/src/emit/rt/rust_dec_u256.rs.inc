#[derive(Debug, Clone, Copy)]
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
