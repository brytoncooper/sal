//! Independent arbitrary-precision base-10^9 big-int decimal oracle for `Decimal128`.

use crate::rng::Rng;
use sal_core::numeric::{ArithError, DEC_MAX_COEFF, DEC_MAX_SCALE, Decimal128};
use std::cmp::Ordering;

const BASE: u64 = 1_000_000_000;

/// Arbitrary-precision decimal in base-10^9 limbs, completely independent of `sal-core::Decimal128`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BigDec {
    neg: bool,
    limbs: Vec<u32>,
    scale: u32,
}

fn trim_limbs(neg: &mut bool, limbs: &mut Vec<u32>, scale: &mut u32) {
    while limbs.last().copied() == Some(0) {
        let _ = limbs.pop();
    }
    if limbs.is_empty() {
        *neg = false;
        *scale = 0;
    }
}

fn mul_limbs_small(limbs: &mut Vec<u32>, factor: u64) {
    if limbs.is_empty() || factor == 1 {
        return;
    }
    if factor == 0 {
        limbs.clear();
        return;
    }
    let mut carry = 0u64;
    for limb in limbs.iter_mut() {
        let v = u64::from(*limb) * factor + carry;
        *limb = u32::try_from(v % BASE).unwrap_or(0);
        carry = v / BASE;
    }
    while carry > 0 {
        limbs.push(u32::try_from(carry % BASE).unwrap_or(0));
        carry /= BASE;
    }
}

fn scale_limbs_pow10(limbs: &mut Vec<u32>, mut exp: u32) {
    while exp >= 9 {
        mul_limbs_small(limbs, BASE);
        exp -= 9;
    }
    if exp > 0 {
        mul_limbs_small(limbs, 10u64.pow(exp));
    }
}

fn div_limbs_10(limbs: &[u32]) -> (Vec<u32>, u64) {
    let mut out = vec![0u32; limbs.len()];
    let mut rem = 0u64;
    for idx in (0..limbs.len()).rev() {
        let cur = rem * BASE + u64::from(limbs[idx]);
        out[idx] = u32::try_from(cur / 10).unwrap_or(0);
        rem = cur % 10;
    }
    while out.last().copied() == Some(0) {
        let _ = out.pop();
    }
    (out, rem)
}

fn normalize_dec(dec: &mut BigDec) {
    trim_limbs(&mut dec.neg, &mut dec.limbs, &mut dec.scale);
    while dec.scale > 0 && !dec.limbs.is_empty() {
        let (q, r) = div_limbs_10(&dec.limbs);
        if r != 0 {
            break;
        }
        dec.limbs = q;
        dec.scale -= 1;
    }
    trim_limbs(&mut dec.neg, &mut dec.limbs, &mut dec.scale);
}

fn cmp_limbs(a: &[u32], b: &[u32]) -> Ordering {
    match a.len().cmp(&b.len()) {
        Ordering::Equal => {
            for i in (0..a.len()).rev() {
                match a[i].cmp(&b[i]) {
                    Ordering::Equal => {}
                    ord => return ord,
                }
            }
            Ordering::Equal
        }
        ord => ord,
    }
}

fn add_limbs(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut carry = 0u64;
    for i in 0..n {
        let av = u64::from(a.get(i).copied().unwrap_or(0));
        let bv = u64::from(b.get(i).copied().unwrap_or(0));
        let sum = av + bv + carry;
        out.push(u32::try_from(sum % BASE).unwrap_or(0));
        carry = sum / BASE;
    }
    if carry > 0 {
        out.push(u32::try_from(carry).unwrap_or(0));
    }
    out
}

fn sub_limbs(hi: &[u32], lo: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(hi.len());
    let mut borrow = 0i64;
    for (i, &h_limb) in hi.iter().enumerate() {
        let hv = i64::from(h_limb);
        let lv = i64::from(lo.get(i).copied().unwrap_or(0)) + borrow;
        if hv >= lv {
            out.push(u32::try_from(hv - lv).unwrap_or(0));
            borrow = 0;
        } else {
            let base_i = i64::try_from(BASE).unwrap_or(1_000_000_000);
            out.push(u32::try_from(base_i + hv - lv).unwrap_or(0));
            borrow = 1;
        }
    }
    out
}

fn align_pair(a: &BigDec, b: &BigDec) -> (BigDec, BigDec) {
    let mut la = a.clone();
    let mut lb = b.clone();
    if la.scale < lb.scale {
        scale_limbs_pow10(&mut la.limbs, lb.scale - la.scale);
        la.scale = lb.scale;
    } else if lb.scale < la.scale {
        scale_limbs_pow10(&mut lb.limbs, la.scale - lb.scale);
        lb.scale = la.scale;
    }
    (la, lb)
}

impl BigDec {
    pub fn from_i128_scaled(mantissa: i128, scale: u32) -> Self {
        if mantissa == 0 {
            return Self { neg: false, limbs: Vec::new(), scale: 0 };
        }
        let neg = mantissa < 0;
        let mut mag = mantissa.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push(u32::try_from(mag % u128::from(BASE)).unwrap_or(0));
            mag /= u128::from(BASE);
        }
        let mut out = Self { neg, limbs, scale };
        trim_limbs(&mut out.neg, &mut out.limbs, &mut out.scale);
        out
    }

    pub fn neg(&self) -> Self {
        let mut out = self.clone();
        if !out.limbs.is_empty() {
            out.neg = !out.neg;
        }
        out
    }

    pub fn add(&self, other: &Self) -> Self {
        let (a, b) = align_pair(self, other);
        let (neg, limbs) = if a.neg == b.neg {
            (a.neg, add_limbs(&a.limbs, &b.limbs))
        } else {
            match cmp_limbs(&a.limbs, &b.limbs) {
                Ordering::Equal => return Self { neg: false, limbs: Vec::new(), scale: 0 },
                Ordering::Greater => (a.neg, sub_limbs(&a.limbs, &b.limbs)),
                Ordering::Less => (b.neg, sub_limbs(&b.limbs, &a.limbs)),
            }
        };
        let mut out = Self { neg, limbs, scale: a.scale };
        normalize_dec(&mut out);
        out
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.limbs.is_empty() || other.limbs.is_empty() {
            return Self { neg: false, limbs: Vec::new(), scale: 0 };
        }
        let mut acc = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &al) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &bl) in other.limbs.iter().enumerate() {
                let prod = u64::from(al) * u64::from(bl) + acc[i + j] + carry;
                acc[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            acc[i + other.limbs.len()] += carry;
        }
        let mut carry = 0u64;
        let mut limbs = Vec::with_capacity(acc.len());
        for v in acc {
            let total = v + carry;
            limbs.push(u32::try_from(total % BASE).unwrap_or(0));
            carry = total / BASE;
        }
        let mut out = Self { neg: self.neg != other.neg, limbs, scale: self.scale + other.scale };
        normalize_dec(&mut out);
        out
    }

    pub fn cmp_val(&self, other: &Self) -> Ordering {
        let (a, b) = align_pair(self, other);
        match (a.neg, b.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => cmp_limbs(&a.limbs, &b.limbs),
            (true, true) => cmp_limbs(&b.limbs, &a.limbs),
        }
    }

    pub fn to_checked_dec128(&self) -> Result<(i128, u8), ArithError> {
        let mut norm = self.clone();
        normalize_dec(&mut norm);
        if norm.limbs.is_empty() {
            return Ok((0, 0));
        }
        if norm.scale > u32::from(DEC_MAX_SCALE) {
            return Err(ArithError::ScaleOverflow);
        }
        let mut mag = 0u128;
        for &limb in norm.limbs.iter().rev() {
            mag = mag
                .checked_mul(u128::from(BASE))
                .and_then(|v| v.checked_add(u128::from(limb)))
                .ok_or(ArithError::Overflow)?;
        }
        let max_u = u128::try_from(DEC_MAX_COEFF).unwrap_or(0);
        if mag > max_u {
            return Err(ArithError::Overflow);
        }
        let signed = i128::try_from(mag).map_err(|_| ArithError::Overflow)?;
        let mantissa = if norm.neg { -signed } else { signed };
        let scale = u8::try_from(norm.scale).map_err(|_| ArithError::ScaleOverflow)?;
        Ok((mantissa, scale))
    }
}

fn pick_oracle_decimal(rng: &mut Rng) -> (Decimal128, BigDec) {
    let (m, s): (i128, u8) = match rng.range(6) {
        0 => (0, u8::try_from(rng.range(29)).unwrap_or(0)),
        1 => (
            if rng.next_bool() { DEC_MAX_COEFF } else { -DEC_MAX_COEFF },
            u8::try_from(rng.range(4)).unwrap_or(0),
        ),
        2 => (i128::from(rng.range_i64(-50, 50)), u8::try_from(24 + rng.range(5)).unwrap_or(28)),
        3 => (i128::from(rng.gen_edge_i64()), u8::try_from(rng.range(12)).unwrap_or(0)),
        _ => (i128::from(rng.range_i64(-999_999, 999_999)), u8::try_from(rng.range(9)).unwrap_or(0)),
    };
    let dec = Decimal128::from_scaled(m, s).unwrap_or_else(|_| Decimal128::from_int(0));
    let big = BigDec::from_i128_scaled(dec.mantissa(), u32::from(dec.scale()));
    (dec, big)
}

/// Cross-check `Decimal128` against the independent base-10^9 `BigDec` oracle on `count` pairs.
pub fn verify_decimal_oracle_batch(rng: &mut Rng, count: usize) -> Result<u64, (String, String)> {
    let mut ops = 0u64;
    for _ in 0..count {
        let (da, ba) = pick_oracle_decimal(rng);
        let (db, bb) = pick_oracle_decimal(rng);
        for (op, actual, expected) in [
            ("add", da.checked_add(db), ba.add(&bb).to_checked_dec128()),
            ("sub", da.checked_sub(db), ba.sub(&bb).to_checked_dec128()),
            ("mul", da.checked_mul(db), ba.mul(&bb).to_checked_dec128()),
        ] {
            let act = actual.map(|d| (d.mantissa(), d.scale()));
            if act != expected {
                return Err((
                    format!("decimal_oracle_{op}_mismatch"),
                    format!("a={da} b={db} actual={act:?} expected={expected:?}"),
                ));
            }
            ops += 1;
        }
        if da.cmp_val(db) != ba.cmp_val(&bb)
            || da.eq_val(db) != (ba.cmp_val(&bb) == Ordering::Equal)
        {
            return Err((
                "decimal_oracle_cmp_mismatch".to_string(),
                format!("a={da} b={db} dec_cmp={:?} big_cmp={:?}", da.cmp_val(db), ba.cmp_val(&bb)),
            ));
        }
        let rendered = da.to_string();
        if Decimal128::parse_str(&rendered) != Ok(da.normalize()) {
            return Err((
                "decimal_oracle_parse_roundtrip".to_string(),
                format!("da={da} norm={} rendered={rendered:?}", da.normalize()),
            ));
        }
        ops += 2;
    }
    Ok(ops)
}
