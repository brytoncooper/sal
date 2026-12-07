//! Exact base-10 `Decimal128` arithmetic matching `SAL.Numeric.Decimal*`.

use super::ArithError;
use std::cmp::Ordering;
use std::fmt;

pub const DEC_MAX_DIGITS: u8 = 34;
pub const DEC_MAX_SCALE: u8 = 28;
pub const DEC_MAX_COEFF: i128 = 9_999_999_999_999_999_999_999_999_999_999_999;

/// Exact unsigned 256-bit intermediate (up to ~1.15e77) so Decimal128 intermediates
/// (up to 10^68 before trailing-zero normalization) never overflow or wrap.
type U256 = [u64; 4];

const fn u256_from_u128(v: u128) -> U256 {
    [v as u64, (v >> 64) as u64, 0, 0]
}

const fn u256_to_u128(v: U256) -> Option<u128> {
    if v[2] != 0 || v[3] != 0 {
        return None;
    }
    Some((v[0] as u128) | ((v[1] as u128) << 64))
}

const fn u256_is_zero(v: U256) -> bool {
    v[0] == 0 && v[1] == 0 && v[2] == 0 && v[3] == 0
}

fn u256_cmp(a: U256, b: U256) -> Ordering {
    for i in (0..4).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => {}
            ord => return ord,
        }
    }
    Ordering::Equal
}

fn u256_add(a: U256, b: U256) -> U256 {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let sum = u128::from(a[i]) + u128::from(b[i]) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
    }
    out
}

/// Requires `a >= b`.
fn u256_sub(a: U256, b: U256) -> U256 {
    let mut out = [0u64; 4];
    let mut borrow = 0u128;
    for i in 0..4 {
        let av = u128::from(a[i]);
        let bv = u128::from(b[i]) + borrow;
        if av >= bv {
            out[i] = (av - bv) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + av - bv) as u64;
            borrow = 1;
        }
    }
    out
}

fn u256_mul_u64(a: U256, rhs: u64) -> U256 {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    let r = u128::from(rhs);
    for i in 0..4 {
        let prod = u128::from(a[i]) * r + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
    }
    out
}

fn u256_mul_u128_pair(a: u128, b: u128) -> U256 {
    let (a_lo, a_hi) = (a as u64, (a >> 64) as u64);
    let (b_lo, b_hi) = (b as u64, (b >> 64) as u64);
    let p00 = u128::from(a_lo) * u128::from(b_lo);
    let p01 = u128::from(a_lo) * u128::from(b_hi);
    let p10 = u128::from(a_hi) * u128::from(b_lo);
    let p11 = u128::from(a_hi) * u128::from(b_hi);
    let limb0 = p00 as u64;
    let mid1 = (p00 >> 64) + u128::from(p01 as u64) + u128::from(p10 as u64);
    let limb1 = mid1 as u64;
    let mid2 = (mid1 >> 64) + (p01 >> 64) + (p10 >> 64) + u128::from(p11 as u64);
    [limb0, limb1, mid2 as u64, ((mid2 >> 64) + (p11 >> 64)) as u64]
}

fn u256_mul_pow10(mut v: U256, mut exp: u32) -> U256 {
    while exp >= 18 {
        v = u256_mul_u64(v, 1_000_000_000_000_000_000);
        exp -= 18;
    }
    if exp > 0 {
        v = u256_mul_u64(v, 10u64.pow(exp));
    }
    v
}

fn u256_div_rem_10(v: U256) -> (U256, u64) {
    let mut out = [0u64; 4];
    let mut rem = 0u128;
    for i in (0..4).rev() {
        let cur = (rem << 64) | u128::from(v[i]);
        out[i] = (cur / 10) as u64;
        rem = cur % 10;
    }
    (out, rem as u64)
}

fn add_signed_u256(a_neg: bool, a_mag: U256, b_neg: bool, b_mag: U256) -> (bool, U256) {
    if a_neg == b_neg {
        (a_neg, u256_add(a_mag, b_mag))
    } else {
        match u256_cmp(a_mag, b_mag) {
            Ordering::Equal => (false, [0; 4]),
            Ordering::Greater => (a_neg, u256_sub(a_mag, b_mag)),
            Ordering::Less => (b_neg, u256_sub(b_mag, a_mag)),
        }
    }
}

fn mk_checked_wide(neg: bool, mut mag: U256, mut scale: u32) -> Result<Decimal128, ArithError> {
    if u256_is_zero(mag) {
        return Ok(Decimal128 { mantissa: 0, scale: 0 });
    }
    while scale > 0 {
        let (q, r) = u256_div_rem_10(mag);
        if r != 0 {
            break;
        }
        mag = q;
        scale -= 1;
    }
    if scale > u32::from(DEC_MAX_SCALE) {
        return Err(ArithError::ScaleOverflow);
    }
    let Some(m_u128) = u256_to_u128(mag) else {
        return Err(ArithError::Overflow);
    };
    if m_u128 > DEC_MAX_COEFF as u128 {
        return Err(ArithError::Overflow);
    }
    let m_i128 = m_u128 as i128;
    let mantissa = if neg { -m_i128 } else { m_i128 };
    Ok(Decimal128 { mantissa, scale: scale as u8 })
}

/// Exact base-10 128-bit decimal (`mantissa * 10^-scale`), up to 34 digits and scale <= 28.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Decimal128 {
    mantissa: i128,
    scale: u8,
}

impl Decimal128 {
    #[must_use]
    pub const fn from_int(value: i64) -> Self {
        Self { mantissa: value as i128, scale: 0 }
    }

    /// Construct an exact `Decimal128` from an unsigned 64-bit integer (`u64::MAX < 10^20 < 10^34`).
    #[must_use]
    pub const fn from_u64(value: u64) -> Self {
        Self { mantissa: value as i128, scale: 0 }
    }

    pub fn from_scaled(mantissa: i128, scale: u8) -> Result<Self, ArithError> {
        if scale > DEC_MAX_SCALE {
            return Err(ArithError::ScaleOverflow);
        }
        if !(-DEC_MAX_COEFF..=DEC_MAX_COEFF).contains(&mantissa) {
            return Err(ArithError::Overflow);
        }
        Ok(Self { mantissa, scale })
    }

    pub fn from_f64(value: f64) -> Result<Self, ArithError> {
        if !value.is_finite() {
            return Err(ArithError::OutOfRange);
        }
        Self::parse_str(&value.to_string()).map(Self::normalize)
    }

    pub fn parse_str(s: &str) -> Result<Self, ArithError> {
        let trimmed = s.trim();
        if trimmed.is_empty() {
            return Err(ArithError::OutOfRange);
        }
        let (neg, rest) = trimmed.strip_prefix('-').map_or_else(
            || (false, trimmed.strip_prefix('+').unwrap_or(trimmed)),
            |r| (true, r),
        );
        let (int_raw, frac_raw) = match rest.split_once('.') {
            Some((i, f)) => {
                if f.contains('.') {
                    return Err(ArithError::OutOfRange);
                }
                (i, Some(f))
            }
            None => (rest, None),
        };
        let mut digit_count = 0usize;
        for b in int_raw.bytes().chain(frac_raw.unwrap_or("").bytes()) {
            if b == b'_' {
                continue;
            }
            if !b.is_ascii_digit() {
                return Err(ArithError::OutOfRange);
            }
            digit_count += 1;
        }
        if digit_count == 0 {
            return Err(ArithError::OutOfRange);
        }
        // Strip redundant trailing fractional zeros before scale/coefficient checks.
        let frac_trimmed = frac_raw.map_or("", |f| f.trim_end_matches(['0', '_']));
        let mut frac_digits = 0u32;
        let mut acc: u128 = 0;
        for (in_frac, part) in [(false, int_raw), (true, frac_trimmed)] {
            for b in part.bytes() {
                if b == b'_' {
                    continue;
                }
                if in_frac {
                    frac_digits = frac_digits.saturating_add(1);
                }
                acc = acc
                    .checked_mul(10)
                    .and_then(|v| v.checked_add(u128::from(b - b'0')))
                    .ok_or(ArithError::Overflow)?;
                if acc > DEC_MAX_COEFF as u128 {
                    return Err(ArithError::Overflow);
                }
            }
        }
        let scale = u8::try_from(frac_digits).map_err(|_| ArithError::ScaleOverflow)?;
        if scale > DEC_MAX_SCALE {
            return Err(ArithError::ScaleOverflow);
        }
        let mantissa = if neg { -(acc as i128) } else { acc as i128 };
        Self::from_scaled(mantissa, scale)
    }

    #[must_use]
    pub const fn mantissa(self) -> i128 {
        self.mantissa
    }

    #[must_use]
    pub const fn scale(self) -> u8 {
        self.scale
    }

    /// Strip trailing base-10 zeros and canonicalize zero to `(0, 0)`.
    #[must_use]
    pub const fn normalize(self) -> Self {
        if self.mantissa == 0 {
            return Self { mantissa: 0, scale: 0 };
        }
        let mut m = self.mantissa;
        let mut s = self.scale;
        while s > 0 && m % 10 == 0 {
            m /= 10;
            s -= 1;
        }
        Self { mantissa: m, scale: s }
    }

    #[must_use]
    pub const fn neg(self) -> Self {
        Self { mantissa: -self.mantissa, scale: self.scale }
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, ArithError> {
        let target_scale = self.scale.max(rhs.scale);
        let a_mag = u256_mul_pow10(u256_from_u128(self.mantissa.unsigned_abs()), u32::from(target_scale - self.scale));
        let b_mag = u256_mul_pow10(u256_from_u128(rhs.mantissa.unsigned_abs()), u32::from(target_scale - rhs.scale));
        let (neg, mag) = add_signed_u256(self.mantissa < 0, a_mag, rhs.mantissa < 0, b_mag);
        mk_checked_wide(neg, mag, u32::from(target_scale))
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, ArithError> {
        self.checked_add(rhs.neg())
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, ArithError> {
        let mag = u256_mul_u128_pair(self.mantissa.unsigned_abs(), rhs.mantissa.unsigned_abs());
        let neg = (self.mantissa < 0) != (rhs.mantissa < 0);
        let scale = u32::from(self.scale) + u32::from(rhs.scale);
        mk_checked_wide(neg, mag, scale)
    }

    #[must_use]
    pub fn cmp_val(self, other: Self) -> Ordering {
        match (self.mantissa.cmp(&0), other.mantissa.cmp(&0)) {
            (Ordering::Equal, Ordering::Equal) => return Ordering::Equal,
            (Ordering::Less | Ordering::Equal, Ordering::Greater)
            | (Ordering::Less, Ordering::Equal) => return Ordering::Less,
            (Ordering::Greater | Ordering::Equal, Ordering::Less)
            | (Ordering::Greater, Ordering::Equal) => return Ordering::Greater,
            _ => {}
        }
        let lhs = u256_mul_pow10(u256_from_u128(self.mantissa.unsigned_abs()), u32::from(other.scale));
        let rhs = u256_mul_pow10(u256_from_u128(other.mantissa.unsigned_abs()), u32::from(self.scale));
        if self.mantissa > 0 { u256_cmp(lhs, rhs) } else { u256_cmp(rhs, lhs) }
    }

    #[must_use]
    pub fn eq_val(self, other: Self) -> bool {
        self.cmp_val(other) == Ordering::Equal
    }

    const fn trunc_i128(self) -> i128 {
        let mut v = self.mantissa;
        let mut s = self.scale;
        while s > 0 {
            v /= 10;
            s -= 1;
        }
        v
    }

    /// Truncate toward zero into `i64` for explicit `Decimal as Int` casts.
    pub fn to_i64_trunc(self) -> Result<i64, ArithError> {
        self.to_i64_checked()
    }

    /// Truncate toward zero into `i64`, returning `Err(ArithError::OutOfRange)` outside `[i64::MIN, i64::MAX]`.
    pub fn to_i64_checked(self) -> Result<i64, ArithError> {
        i64::try_from(self.trunc_i128()).map_err(|_| ArithError::OutOfRange)
    }

    /// Truncate toward zero into `u64`, returning `Err(ArithError::OutOfRange)` outside `[0, u64::MAX]`.
    pub fn to_u64_checked(self) -> Result<u64, ArithError> {
        u64::try_from(self.trunc_i128()).map_err(|_| ArithError::OutOfRange)
    }

    /// Convert to `f64` for explicit `Decimal as Float` casts.
    #[must_use]
    pub fn to_f64(self) -> f64 {
        self.to_string().parse::<f64>().unwrap_or(0.0)
    }
}

impl fmt::Display for Decimal128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.mantissa < 0 {
            f.write_str("-")?;
        }
        let digits = self.mantissa.unsigned_abs().to_string();
        let scale = usize::from(self.scale);
        if scale == 0 {
            return f.write_str(&digits);
        }
        if digits.len() <= scale {
            f.write_str("0.")?;
            for _ in 0..(scale - digits.len()) {
                f.write_str("0")?;
            }
            f.write_str(&digits)
        } else {
            let split = digits.len() - scale;
            f.write_str(&digits[..split])?;
            f.write_str(".")?;
            f.write_str(&digits[split..])
        }
    }
}
