//! Zero-GC, deterministic handle-based C-ABI runtime for Cranelift JIT and AOT SAL binaries.

mod collections;
mod cow;
mod decimal;
mod ordered;
mod own;
mod pool;

pub use collections::{
    sal_rt_list_clone, sal_rt_list_drop, sal_rt_list_get, sal_rt_list_len, sal_rt_list_new,
    sal_rt_list_push, sal_rt_list_rc, sal_rt_list_set, sal_rt_live_allocations, sal_rt_map_clone,
    sal_rt_map_drop, sal_rt_map_get, sal_rt_map_has, sal_rt_map_key_at, sal_rt_map_len,
    sal_rt_map_new, sal_rt_map_rc, sal_rt_map_remove, sal_rt_map_set, sal_rt_map_val_at,
};
pub use decimal::{
    live_decimal_bytes_allocations, sal_rt_bytes_drop, sal_rt_bytes_get, sal_rt_bytes_len,
    sal_rt_bytes_new, sal_rt_bytes_push, sal_rt_bytes_set, sal_rt_dec_add, sal_rt_dec_cmp,
    sal_rt_dec_drop, sal_rt_dec_eq, sal_rt_dec_from_f64, sal_rt_dec_hash, sal_rt_dec_from_int,
    sal_rt_dec_from_scaled, sal_rt_dec_from_str, sal_rt_dec_from_u64, sal_rt_dec_keep,
    sal_rt_dec_lt, sal_rt_dec_mantissa, sal_rt_dec_mark, sal_rt_dec_mul, sal_rt_dec_neg,
    sal_rt_dec_release_from, sal_rt_dec_scale, sal_rt_dec_sub, sal_rt_dec_to_f64,
    sal_rt_dec_to_int, sal_rt_dec_to_u64, sal_rt_has_arith_error, sal_rt_set_arith_error,
    sal_rt_take_arith_error,
};
pub use ordered::{
    sal_rt_queue_clone, sal_rt_queue_drop, sal_rt_queue_len, sal_rt_queue_new, sal_rt_queue_peek,
    sal_rt_queue_pop, sal_rt_queue_push, sal_rt_queue_rc, sal_rt_set_clone, sal_rt_set_contains,
    sal_rt_set_drop, sal_rt_set_get_at, sal_rt_set_insert, sal_rt_set_len, sal_rt_set_new,
    sal_rt_set_rc, sal_rt_set_remove,
};
pub use own::{
    sal_rt_hash_init, sal_rt_hash_mix, sal_rt_own_clone, sal_rt_own_drop, sal_rt_own_get_word,
    sal_rt_own_mark_child, sal_rt_own_new, sal_rt_own_set_word, sal_rt_own_take_child,
};
pub use pool::{
    sal_rt_pool_alloc, sal_rt_pool_capacity, sal_rt_pool_drop, sal_rt_pool_free, sal_rt_pool_get,
    sal_rt_pool_is_live, sal_rt_pool_len, sal_rt_pool_new, sal_rt_pool_new_bounded,
    sal_rt_pool_set,
};

use cow::{CowTable, cow_clear, cow_new};
use ordered::{OrderedMap, OrderedSet};
use own::OwnBox;
use pool::GenPool;
use sal_core::numeric::Decimal128;
use std::collections::{BTreeMap, VecDeque};
use std::io::Write;
use std::sync::{LazyLock, Mutex, PoisonError};

pub(crate) struct RuntimeState {
    pub(crate) next_handle: i64,
    pub(crate) strings: BTreeMap<i64, Vec<u8>>,
    pub(crate) lists: CowTable<Vec<i64>>,
    pub(crate) pools: BTreeMap<i64, GenPool>,
    pub(crate) maps: CowTable<OrderedMap>,
    pub(crate) sets: CowTable<OrderedSet>,
    pub(crate) queues: CowTable<VecDeque<i64>>,
    pub(crate) owns: BTreeMap<i64, OwnBox>,
    pub(crate) decimals: BTreeMap<i64, Decimal128>,
    pub(crate) bytes: BTreeMap<i64, Vec<u8>>,
}

static RUNTIME: LazyLock<Mutex<RuntimeState>> = LazyLock::new(|| {
    Mutex::new(RuntimeState {
        next_handle: 1,
        strings: BTreeMap::new(),
        lists: cow_new(),
        pools: BTreeMap::new(),
        maps: cow_new(),
        sets: cow_new(),
        queues: cow_new(),
        owns: BTreeMap::new(),
        decimals: BTreeMap::new(),
        bytes: BTreeMap::new(),
    })
});

pub(crate) fn with_state<R>(f: impl FnOnce(&mut RuntimeState) -> R) -> R {
    let mut guard = RUNTIME.lock().unwrap_or_else(PoisonError::into_inner);
    f(&mut guard)
}

pub(crate) fn alloc_handle(st: &mut RuntimeState) -> Option<i64> {
    let id = st.next_handle;
    let next = id.checked_add(1)?;
    st.next_handle = next;
    Some(id)
}

fn insert_string(st: &mut RuntimeState, bytes: Vec<u8>) -> i64 {
    let Some(id) = alloc_handle(st) else {
        return 0;
    };
    st.strings.insert(id, bytes);
    id
}

thread_local! {
    /// `TRAP_*` code of the first JIT trap since the last [`take_trap`] (`0`: none recorded).
    static LAST_TRAP_CODE: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}

/// Record a JIT trap: keep the first `TRAP_*` `code` and set the sticky error flag (returns `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_trap(code: i64) -> i64 {
    let code = u8::try_from(code).unwrap_or(sal_mir::mir::TRAP_OVERFLOW);
    LAST_TRAP_CODE.with(|last| {
        if last.get() == 0 {
            last.set(code);
        }
    });
    sal_rt_set_arith_error()
}

/// Take (and clear) the pending trap of this thread: `Some(TRAP_*)` if the sticky error flag
/// was set. A runtime builtin error without a recorded code reports `TRAP_OVERFLOW`, exactly
/// like the AOT backend's runtime-error trap.
pub fn take_trap() -> Option<u8> {
    let code = LAST_TRAP_CODE.with(|last| last.replace(0));
    (sal_rt_take_arith_error() != 0).then_some(if code == 0 { sal_mir::mir::TRAP_OVERFLOW } else { code })
}

// @sace-calls take_trap
/// Reset all handle tables and restart handle IDs at `1` for deterministic test isolation.
pub fn reset_runtime_state() {
    let _ = take_trap();
    let _ = sal_rt_dec_release_from(0, -1);
    with_state(|st| {
        st.next_handle = 1;
        st.strings.clear();
        cow_clear(&mut st.lists);
        st.pools.clear();
        cow_clear(&mut st.maps);
        cow_clear(&mut st.sets);
        cow_clear(&mut st.queues);
        st.owns.clear();
        st.decimals.clear();
        st.bytes.clear();
    });
}

/// Allocate a managed UTF-8/byte string handle from a raw pointer and byte length.
///
/// Returns a positive handle ID on success, or `0` on negative length or null non-empty pointer.
///
/// # Safety
/// If `len > 0`, `ptr` must point to at least `len` readable bytes for the duration of this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_str_from_utf8(ptr: *const u8, len: i64) -> i64 {
    let Ok(n) = usize::try_from(len) else {
        return 0;
    };
    if n == 0 {
        return with_state(|st| insert_string(st, Vec::new()));
    }
    if ptr.is_null() || n > isize::MAX as usize {
        return 0;
    }
    // SAFETY: Caller guarantees `ptr` is valid for `n` readable bytes; non-null and <= isize::MAX checked.
    let bytes = unsafe { std::slice::from_raw_parts(ptr, n).to_vec() };
    with_state(|st| insert_string(st, bytes))
}

/// Return the byte length of a string handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_len(handle: i64) -> i64 {
    with_state(|st| {
        st.strings
            .get(&handle)
            .map_or(0, |bytes| i64::try_from(bytes.len()).unwrap_or(i64::MAX))
    })
}

/// Return byte `0..=255` at `idx` in a string handle, trapping (sticky error + `-1`) if `handle` or `idx` is invalid.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_byte_at(handle: i64, idx: i64) -> i64 {
    let Ok(i) = usize::try_from(idx) else {
        decimal::set_arith_error_flag();
        return -1;
    };
    with_state(|st| {
        let Some(&byte) = st.strings.get(&handle).and_then(|bytes| bytes.get(i)) else {
            decimal::set_arith_error_flag();
            return -1;
        };
        i64::from(byte)
    })
}

/// Slice UTF-8 bytes `[start, end)` from a string handle, returning a new handle.
///
/// Traps (sets sticky runtime error and returns `0` without allocating a handle)
/// when `handle` is invalid, `start < 0`, `end < 0`, `start > end`, `end > len`,
/// either endpoint falls inside a multi-byte UTF-8 codepoint, or the source
/// handle is not valid UTF-8.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_slice(handle: i64, start: i64, end: i64) -> i64 {
    with_state(|st| {
        let Some(bytes) = st.strings.get(&handle) else {
            decimal::set_arith_error_flag();
            return 0;
        };
        let len = bytes.len();
        let valid = usize::try_from(start)
            .ok()
            .zip(usize::try_from(end).ok())
            .filter(|&(s, e)| s <= e && e <= len)
            .and_then(|(s, e)| {
                std::str::from_utf8(bytes)
                    .ok()
                    .and_then(|text| text.get(s..e))
                    .map(|sub| sub.as_bytes().to_vec())
            });
        if let Some(sliced) = valid {
            return insert_string(st, sliced);
        }
        decimal::set_arith_error_flag();
        0
    })
}

/// Concatenate two string handles into a newly allocated string handle (`0` if either is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_concat(a: i64, b: i64) -> i64 {
    with_state(|st| {
        let (Some(ba), Some(bb)) = (st.strings.get(&a), st.strings.get(&b)) else {
            return 0;
        };
        let mut combined = Vec::with_capacity(ba.len().saturating_add(bb.len()));
        combined.extend_from_slice(ba);
        combined.extend_from_slice(bb);
        insert_string(st, combined)
    })
}

/// Compare two string handles for byte equality (`1` if equal, `0` if unequal or invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_eq(a: i64, b: i64) -> i64 {
    with_state(|st| {
        let equal = match (st.strings.get(&a), st.strings.get(&b)) {
            (Some(ba), Some(bb)) => ba == bb,
            _ => false,
        };
        i64::from(equal)
    })
}

/// Print an `i64` followed by a newline to stdout, returning `0` on success or `-1` on I/O error.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_io_print_i64(val: i64) -> i64 {
    if writeln!(std::io::stdout(), "{val}").is_ok() {
        0
    } else {
        -1
    }
}

/// Print a managed string handle followed by a newline to stdout (`0` on success, `-1` on error).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_io_print_str(handle: i64) -> i64 {
    let bytes = with_state(|st| st.strings.get(&handle).cloned());
    let Some(bytes) = bytes else {
        return -1;
    };
    let text = String::from_utf8_lossy(&bytes);
    if writeln!(std::io::stdout(), "{text}").is_ok() {
        0
    } else {
        -1
    }
}

/// Return `(symbol_name, fn_ptr)` entries for registering all `sal_rt_*` functions in `JITBuilder`.
pub fn runtime_symbols() -> Vec<(&'static str, *const u8)> {
    vec![
        ("sal_rt_str_from_utf8", sal_rt_str_from_utf8 as *const u8),
        ("sal_rt_str_len", sal_rt_str_len as *const u8),
        ("sal_rt_str_byte_at", sal_rt_str_byte_at as *const u8),
        ("sal_rt_str_slice", sal_rt_str_slice as *const u8),
        ("sal_rt_str_concat", sal_rt_str_concat as *const u8),
        ("sal_rt_str_eq", sal_rt_str_eq as *const u8),
        ("sal_rt_list_new", sal_rt_list_new as *const u8),
        ("sal_rt_list_clone", sal_rt_list_clone as *const u8),
        ("sal_rt_list_drop", sal_rt_list_drop as *const u8),
        ("sal_rt_list_rc", sal_rt_list_rc as *const u8),
        ("sal_rt_list_push", sal_rt_list_push as *const u8),
        ("sal_rt_list_len", sal_rt_list_len as *const u8),
        ("sal_rt_list_get", sal_rt_list_get as *const u8),
        ("sal_rt_list_set", sal_rt_list_set as *const u8),
        ("sal_rt_pool_new", sal_rt_pool_new as *const u8),
        ("sal_rt_pool_new_bounded", sal_rt_pool_new_bounded as *const u8),
        ("sal_rt_pool_drop", sal_rt_pool_drop as *const u8),
        ("sal_rt_pool_alloc", sal_rt_pool_alloc as *const u8),
        ("sal_rt_pool_get", sal_rt_pool_get as *const u8),
        ("sal_rt_pool_set", sal_rt_pool_set as *const u8),
        ("sal_rt_pool_free", sal_rt_pool_free as *const u8),
        ("sal_rt_pool_is_live", sal_rt_pool_is_live as *const u8),
        ("sal_rt_pool_len", sal_rt_pool_len as *const u8),
        ("sal_rt_pool_capacity", sal_rt_pool_capacity as *const u8),
        ("sal_rt_map_new", sal_rt_map_new as *const u8),
        ("sal_rt_map_clone", sal_rt_map_clone as *const u8),
        ("sal_rt_map_drop", sal_rt_map_drop as *const u8),
        ("sal_rt_map_rc", sal_rt_map_rc as *const u8),
        ("sal_rt_map_set", sal_rt_map_set as *const u8),
        ("sal_rt_map_get", sal_rt_map_get as *const u8),
        ("sal_rt_map_has", sal_rt_map_has as *const u8),
        ("sal_rt_map_len", sal_rt_map_len as *const u8),
        ("sal_rt_map_remove", sal_rt_map_remove as *const u8),
        ("sal_rt_map_key_at", sal_rt_map_key_at as *const u8),
        ("sal_rt_map_val_at", sal_rt_map_val_at as *const u8),
        ("sal_rt_set_new", sal_rt_set_new as *const u8),
        ("sal_rt_set_clone", sal_rt_set_clone as *const u8),
        ("sal_rt_set_drop", sal_rt_set_drop as *const u8),
        ("sal_rt_set_rc", sal_rt_set_rc as *const u8),
        ("sal_rt_set_insert", sal_rt_set_insert as *const u8),
        ("sal_rt_set_contains", sal_rt_set_contains as *const u8),
        ("sal_rt_set_remove", sal_rt_set_remove as *const u8),
        ("sal_rt_set_len", sal_rt_set_len as *const u8),
        ("sal_rt_set_get_at", sal_rt_set_get_at as *const u8),
        ("sal_rt_queue_new", sal_rt_queue_new as *const u8),
        ("sal_rt_queue_clone", sal_rt_queue_clone as *const u8),
        ("sal_rt_queue_drop", sal_rt_queue_drop as *const u8),
        ("sal_rt_queue_rc", sal_rt_queue_rc as *const u8),
        ("sal_rt_queue_push", sal_rt_queue_push as *const u8),
        ("sal_rt_queue_pop", sal_rt_queue_pop as *const u8),
        ("sal_rt_queue_peek", sal_rt_queue_peek as *const u8),
        ("sal_rt_queue_len", sal_rt_queue_len as *const u8),
        ("sal_rt_own_new", sal_rt_own_new as *const u8),
        ("sal_rt_own_mark_child", sal_rt_own_mark_child as *const u8),
        ("sal_rt_own_get_word", sal_rt_own_get_word as *const u8),
        ("sal_rt_own_set_word", sal_rt_own_set_word as *const u8),
        ("sal_rt_own_take_child", sal_rt_own_take_child as *const u8),
        ("sal_rt_own_clone", sal_rt_own_clone as *const u8),
        ("sal_rt_own_drop", sal_rt_own_drop as *const u8),
        ("sal_rt_hash_init", sal_rt_hash_init as *const u8),
        ("sal_rt_hash_mix", sal_rt_hash_mix as *const u8),
        ("sal_rt_live_allocations", sal_rt_live_allocations as *const u8),
        ("sal_rt_io_print_i64", sal_rt_io_print_i64 as *const u8),
        ("sal_rt_io_print_str", sal_rt_io_print_str as *const u8),
        ("sal_rt_has_arith_error", sal_rt_has_arith_error as *const u8),
        ("sal_rt_set_arith_error", sal_rt_set_arith_error as *const u8),
        ("sal_rt_set_trap", sal_rt_set_trap as *const u8),
        ("sal_rt_take_arith_error", sal_rt_take_arith_error as *const u8),
        ("sal_rt_dec_from_int", sal_rt_dec_from_int as *const u8),
        ("sal_rt_dec_from_u64", sal_rt_dec_from_u64 as *const u8),
        ("sal_rt_dec_from_scaled", sal_rt_dec_from_scaled as *const u8),
        ("sal_rt_dec_from_str", sal_rt_dec_from_str as *const u8),
        ("sal_rt_dec_from_f64", sal_rt_dec_from_f64 as *const u8),
        ("sal_rt_dec_add", sal_rt_dec_add as *const u8),
        ("sal_rt_dec_sub", sal_rt_dec_sub as *const u8),
        ("sal_rt_dec_mul", sal_rt_dec_mul as *const u8),
        ("sal_rt_dec_neg", sal_rt_dec_neg as *const u8),
        ("sal_rt_dec_eq", sal_rt_dec_eq as *const u8),
        ("sal_rt_dec_lt", sal_rt_dec_lt as *const u8),
        ("sal_rt_dec_cmp", sal_rt_dec_cmp as *const u8),
        ("sal_rt_dec_hash", sal_rt_dec_hash as *const u8),
        ("sal_rt_dec_mantissa", sal_rt_dec_mantissa as *const u8),
        ("sal_rt_dec_scale", sal_rt_dec_scale as *const u8),
        ("sal_rt_dec_to_int", sal_rt_dec_to_int as *const u8),
        ("sal_rt_dec_to_u64", sal_rt_dec_to_u64 as *const u8),
        ("sal_rt_dec_to_f64", sal_rt_dec_to_f64 as *const u8),
        ("sal_rt_dec_drop", sal_rt_dec_drop as *const u8),
        ("sal_rt_dec_mark", sal_rt_dec_mark as *const u8),
        ("sal_rt_dec_keep", sal_rt_dec_keep as *const u8),
        ("sal_rt_dec_release_from", sal_rt_dec_release_from as *const u8),
        ("sal_rt_bytes_new", sal_rt_bytes_new as *const u8),
        ("sal_rt_bytes_drop", sal_rt_bytes_drop as *const u8),
        ("sal_rt_bytes_len", sal_rt_bytes_len as *const u8),
        ("sal_rt_bytes_push", sal_rt_bytes_push as *const u8),
        ("sal_rt_bytes_get", sal_rt_bytes_get as *const u8),
        ("sal_rt_bytes_set", sal_rt_bytes_set as *const u8),
    ]
}
