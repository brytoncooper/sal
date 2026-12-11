//! Deterministic, zero-GC handle tables for exact `Decimal128` and raw `Bytes`.

use super::{RuntimeState, alloc_handle, with_state};
use sal_core::numeric::Decimal128;
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::BTreeSet;

thread_local! {
    static LAST_ARITH_ERROR: Cell<bool> = const { Cell::new(false) };
    static THREAD_DEC_HANDLES: RefCell<Vec<i64>> = const { RefCell::new(Vec::new()) };
    static THREAD_DEC_KEEP: RefCell<BTreeSet<i64>> = const { RefCell::new(BTreeSet::new()) };
}

pub(crate) fn set_arith_error_flag() {
    LAST_ARITH_ERROR.with(|flag| flag.set(true));
}

fn insert_decimal(st: &mut RuntimeState, value: Decimal128) -> i64 {
    let Some(id) = alloc_handle(st) else {
        set_arith_error_flag();
        return 0;
    };
    st.decimals.insert(id, value);
    THREAD_DEC_HANDLES.with(|handles| handles.borrow_mut().push(id));
    id
}

/// Return the number of currently live `Decimal128` and `Bytes` handles.
#[must_use]
pub fn live_decimal_bytes_allocations() -> usize {
    with_state(|st| st.decimals.len().saturating_add(st.bytes.len()))
}

/// Return `1` if a sticky runtime arithmetic error occurred since last reset/take, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_has_arith_error() -> i64 {
    i64::from(LAST_ARITH_ERROR.with(Cell::get))
}

/// Set the sticky runtime arithmetic/trap error flag for the current thread (returns `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_arith_error() -> i64 {
    set_arith_error_flag();
    0
}

/// Return `1` if a sticky runtime arithmetic error occurred (and clear the flag), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_take_arith_error() -> i64 {
    i64::from(LAST_ARITH_ERROR.with(|flag| flag.replace(false)))
}

/// Allocate a `Decimal128` handle from a signed 64-bit integer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_int(val: i64) -> i64 {
    with_state(|st| insert_decimal(st, Decimal128::from_int(val)))
}

/// Allocate a `Decimal128` handle from an unsigned 64-bit integer passed in an `i64` register.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_u64(val: i64) -> i64 {
    with_state(|st| insert_decimal(st, Decimal128::from_u64(val.cast_unsigned())))
}

/// Allocate a `Decimal128` handle from `(mantissa, scale)` (`0` + sticky error on invalid/overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_scaled(mantissa: i64, scale: i64) -> i64 {
    with_state(|st| {
        let Ok(s) = u8::try_from(scale) else {
            set_arith_error_flag();
            return 0;
        };
        let Ok(dec) = Decimal128::from_scaled(i128::from(mantissa), s) else {
            set_arith_error_flag();
            return 0;
        };
        insert_decimal(st, dec)
    })
}

/// Allocate an exact base-10 `Decimal128` handle by parsing a UTF-8 decimal string.
///
/// Returns `0` (and sets sticky arithmetic error) on invalid length, null pointer,
/// non-UTF-8 input, or decimal overflow.
///
/// # Safety
/// If `len > 0`, `ptr` must point to at least `len` readable bytes for the duration of this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_dec_from_str(ptr: *const u8, len: i64) -> i64 {
    let parsed = usize::try_from(len)
        .ok()
        .filter(|&n| n > 0 && !ptr.is_null() && n <= isize::MAX as usize)
        .and_then(|n| {
            // SAFETY: Caller guarantees `ptr` is valid for `n` readable bytes; non-null and <= isize::MAX checked.
            let bytes = unsafe { std::slice::from_raw_parts(ptr, n) };
            std::str::from_utf8(bytes).ok()
        })
        .and_then(|text| Decimal128::parse_str(text).ok());
    with_state(|st| match parsed {
        Some(dec) => insert_decimal(st, dec),
        None => {
            set_arith_error_flag();
            0
        }
    })
}

/// Allocate a `Decimal128` handle converted from an `f64` (`0` + sticky error on NaN/Inf/overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_f64(val: f64) -> i64 {
    let parsed = Decimal128::from_f64(val).ok();
    with_state(|st| match parsed {
        Some(dec) => insert_decimal(st, dec),
        None => {
            set_arith_error_flag();
            0
        }
    })
}

/// Add two `Decimal128` handles (`0` + sticky error on invalid handle or overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_add(a: i64, b: i64) -> i64 {
    with_state(|st| {
        let res = st
            .decimals
            .get(&a)
            .zip(st.decimals.get(&b))
            .and_then(|(&da, &db)| da.checked_add(db).ok());
        match res {
            Some(v) => insert_decimal(st, v),
            None => {
                set_arith_error_flag();
                0
            }
        }
    })
}

/// Subtract two `Decimal128` handles (`0` + sticky error on invalid handle or overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_sub(a: i64, b: i64) -> i64 {
    with_state(|st| {
        let res = st
            .decimals
            .get(&a)
            .zip(st.decimals.get(&b))
            .and_then(|(&da, &db)| da.checked_sub(db).ok());
        match res {
            Some(v) => insert_decimal(st, v),
            None => {
                set_arith_error_flag();
                0
            }
        }
    })
}

/// Multiply two `Decimal128` handles (`0` + sticky error on invalid handle or overflow/scaleOverflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_mul(a: i64, b: i64) -> i64 {
    with_state(|st| {
        let res = st
            .decimals
            .get(&a)
            .zip(st.decimals.get(&b))
            .and_then(|(&da, &db)| da.checked_mul(db).ok());
        match res {
            Some(v) => insert_decimal(st, v),
            None => {
                set_arith_error_flag();
                0
            }
        }
    })
}

/// Negate a `Decimal128` handle (`0` + sticky error on invalid handle).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_neg(a: i64) -> i64 {
    with_state(|st| {
        let Some(&da) = st.decimals.get(&a) else {
            set_arith_error_flag();
            return 0;
        };
        insert_decimal(st, da.neg())
    })
}

/// Return `1` if two `Decimal128` handles represent equal rational values (`1.0 == 1.00`), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_eq(a: i64, b: i64) -> i64 {
    with_state(|st| match (st.decimals.get(&a), st.decimals.get(&b)) {
        (Some(&da), Some(&db)) => i64::from(da.eq_val(db)),
        _ => 0,
    })
}

/// Return `1` if `a < b` as exact decimals, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_lt(a: i64, b: i64) -> i64 {
    with_state(|st| match (st.decimals.get(&a), st.decimals.get(&b)) {
        (Some(&da), Some(&db)) => i64::from(da.cmp_val(db) == Ordering::Less),
        _ => 0,
    })
}

/// Compare two `Decimal128` handles: `-1` (Less), `0` (Equal), `1` (Greater), `-2` (invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_cmp(a: i64, b: i64) -> i64 {
    with_state(|st| match (st.decimals.get(&a), st.decimals.get(&b)) {
        (Some(&da), Some(&db)) => match da.cmp_val(db) {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        },
        _ => -2,
    })
}

/// Return the signed 64-bit mantissa of a `Decimal128` handle (`0` + sticky error if invalid or exceeds `i64`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_mantissa(handle: i64) -> i64 {
    with_state(|st| {
        let Some(val) = st
            .decimals
            .get(&handle)
            .and_then(|d| i64::try_from(d.mantissa()).ok())
        else {
            set_arith_error_flag();
            return 0;
        };
        val
    })
}

/// Return the base-10 scale (`0..=28`) of a `Decimal128` handle (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_scale(handle: i64) -> i64 {
    with_state(|st| st.decimals.get(&handle).map_or(0, |d| i64::from(d.scale())))
}

/// Truncate a `Decimal128` handle toward zero into `i64` (`0` + sticky error if invalid or out of range).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_to_int(handle: i64) -> i64 {
    with_state(|st| {
        let Some(val) = st
            .decimals
            .get(&handle)
            .and_then(|d| d.to_i64_checked().ok())
        else {
            set_arith_error_flag();
            return 0;
        };
        val
    })
}

/// Fold a `Decimal128` handle into structural hash accumulator `acc`, matching the reference
/// interpreter word for word: trailing decimal zeros are stripped from the full `i128`
/// mantissa (so `1.0`, `1.00` and `1` agree, zero hashes as `(0, 0)` and no mantissa ever
/// overflows), then `[mantissa_lo, mantissa_hi, scale]` are mixed with `sal_rt_hash_mix`.
/// An invalid handle hashes like zero and sets the sticky arithmetic error flag.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_hash(acc: i64, handle: i64) -> i64 {
    let parts = with_state(|st| st.decimals.get(&handle).map(|d| (d.mantissa(), d.scale())));
    let (mut mantissa, mut scale) = parts.unwrap_or_else(|| {
        set_arith_error_flag();
        (0, 0)
    });
    while scale > 0 && mantissa % 10 == 0 {
        mantissa /= 10;
        scale -= 1;
    }
    let bits = mantissa.cast_unsigned();
    let low = u64::try_from(bits & u128::from(u64::MAX)).unwrap_or(0).cast_signed();
    let high = u64::try_from(bits >> 64).unwrap_or(0).cast_signed();
    [low, high, i64::from(scale)].into_iter().fold(acc, |h, word| super::sal_rt_hash_mix(h, word))
}

/// Truncate a `Decimal128` handle toward zero into `u64` (returned as bit-identical `i64`;
/// sets sticky arithmetic error and returns `0` if invalid or outside `[0, u64::MAX]`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_to_u64(handle: i64) -> i64 {
    with_state(|st| {
        let Some(val) = st
            .decimals
            .get(&handle)
            .and_then(|d| d.to_u64_checked().ok())
        else {
            set_arith_error_flag();
            return 0;
        };
        val.cast_signed()
    })
}

/// Convert a `Decimal128` handle into `f64` (`0.0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_to_f64(handle: i64) -> f64 {
    with_state(|st| st.decimals.get(&handle).map_or(0.0, |d| d.to_f64()))
}

/// Free a `Decimal128` handle (`1` if removed, `0` if invalid or already dropped).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(st.decimals.remove(&handle).is_some()))
}

/// Return the current thread-local frame watermark for `Decimal128` cleanup.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_mark() -> i64 {
    THREAD_DEC_HANDLES.with(|handles| i64::try_from(handles.borrow().len()).unwrap_or(i64::MAX))
}

/// Mark a `Decimal128` handle to survive the immediately following `sal_rt_dec_release_from` on this thread.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_keep(handle: i64) -> i64 {
    if handle > 0 {
        THREAD_DEC_KEEP.with(|keep| {
            keep.borrow_mut().insert(handle);
        });
    }
    0
}

/// Free every `Decimal128` handle allocated on the current thread since `mark`, except `keep`
/// (`-1` for none) and any handles marked via `sal_rt_dec_keep`; returns count freed.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_release_from(mark: i64, keep: i64) -> i64 {
    let mut keep_set = THREAD_DEC_KEEP.with(|k| std::mem::take(&mut *k.borrow_mut()));
    if keep > 0 {
        keep_set.insert(keep);
    }
    let Ok(start) = usize::try_from(mark) else {
        return 0;
    };
    let drained: Vec<i64> = THREAD_DEC_HANDLES.with(|handles| {
        let mut vec = handles.borrow_mut();
        if start >= vec.len() {
            return Vec::new();
        }
        vec.drain(start..).collect()
    });
    let mut survived = Vec::new();
    let mut freed = 0_i64;
    with_state(|st| {
        for id in drained {
            if keep_set.remove(&id) {
                survived.push(id);
            } else if st.decimals.remove(&id).is_some() {
                freed = freed.saturating_add(1);
            }
        }
    });
    if !survived.is_empty() {
        THREAD_DEC_HANDLES.with(|handles| handles.borrow_mut().extend(survived));
    }
    freed
}

/// Allocate a new empty `Bytes` buffer handle (distinct from UTF-8 `String` handles).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_new() -> i64 {
    with_state(|st| {
        let Some(id) = alloc_handle(st) else {
            return 0;
        };
        st.bytes.insert(id, Vec::new());
        id
    })
}

/// Free a `Bytes` handle (`1` if removed, `0` if invalid or already dropped).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(st.bytes.remove(&handle).is_some()))
}

/// Return the byte length of a `Bytes` handle (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_len(handle: i64) -> i64 {
    with_state(|st| {
        st.bytes
            .get(&handle)
            .map_or(0, |buf| i64::try_from(buf.len()).unwrap_or(i64::MAX))
    })
}

/// Append a byte (`0..=255`) to a `Bytes` handle and return the new length (`-1` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_push(handle: i64, byte: i64) -> i64 {
    let Ok(b) = u8::try_from(byte) else {
        return -1;
    };
    with_state(|st| {
        let Some(buf) = st.bytes.get_mut(&handle) else {
            return -1;
        };
        buf.push(b);
        i64::try_from(buf.len()).unwrap_or(i64::MAX)
    })
}

/// Return the byte (`0..=255`) at `idx` in a `Bytes` handle, trapping (sticky error + `-1`) if out of bounds or invalid.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_get(handle: i64, idx: i64) -> i64 {
    let Ok(i) = usize::try_from(idx) else {
        set_arith_error_flag();
        return -1;
    };
    with_state(|st| {
        let Some(&b) = st.bytes.get(&handle).and_then(|buf| buf.get(i)) else {
            set_arith_error_flag();
            return -1;
        };
        i64::from(b)
    })
}

/// Overwrite byte at `idx` in a `Bytes` handle (`1` on success, `0` if invalid/out of bounds).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_set(handle: i64, idx: i64, byte: i64) -> i64 {
    let (Ok(i), Ok(b)) = (usize::try_from(idx), u8::try_from(byte)) else {
        return 0;
    };
    with_state(|st| {
        let Some(slot) = st.bytes.get_mut(&handle).and_then(|buf| buf.get_mut(i)) else {
            return 0;
        };
        *slot = b;
        1
    })
}
