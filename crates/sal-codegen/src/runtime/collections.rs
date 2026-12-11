//! Deterministic handle-based Copy-on-Write `List` and insertion-ordered `Map` C-ABI runtime
//! operations plus live allocation accounting.

use super::cow::{
    cow_alloc, cow_clone_handle, cow_drop_handle, cow_get, cow_get_mut_isolated,
    cow_live_buffers, cow_ref_count,
};
use super::ordered::{OrderedMap, count_i64, trap_zero};
use super::with_state;

/// Allocate an empty `List<I64>` (`rc == 1`) and return its handle (`>= 1`, or `0` on exhaustion).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.lists, &mut st.next_handle, Vec::new()))
}

/// Create an O(1) zero-copy CoW alias of a `List<I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_handle(&mut st.lists, handle, &mut st.next_handle))
}

/// Drop a `List<I64>` handle, decrementing `rc` and freeing its buffer at `rc == 0` (`1` or `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(cow_drop_handle(&mut st.lists, handle)))
}

/// Return the current reference count of a `List<I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_rc(handle: i64) -> i64 {
    with_state(|st| i64::try_from(cow_ref_count(&st.lists, handle)).unwrap_or(i64::MAX))
}

/// Append `val` to a `List<I64>` (in-place if `rc == 1`, CoW split if `rc > 1`), returning new length.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_push(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        let Some(list) = cow_get_mut_isolated(&mut st.lists, handle) else {
            return 0;
        };
        list.push(val);
        i64::try_from(list.len()).unwrap_or(i64::MAX)
    })
}

/// Return the number of elements in a `List<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_len(handle: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.lists, handle)
            .map_or(0, |items| i64::try_from(items.len()).unwrap_or(i64::MAX))
    })
}

/// Read element at `idx` in a `List<I64>`, trapping (sticky error + `0`) on invalid handle or out-of-bounds index.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_get(handle: i64, idx: i64) -> i64 {
    let Ok(i) = usize::try_from(idx) else {
        super::decimal::set_arith_error_flag();
        return 0;
    };
    with_state(|st| {
        let Some(&val) = cow_get(&st.lists, handle).and_then(|items| items.get(i)) else {
            super::decimal::set_arith_error_flag();
            return 0;
        };
        val
    })
}

/// Write `val` at `idx` in a `List<I64>` (in-place if `rc == 1`, CoW split if `rc > 1`).
///
/// Out-of-bounds writes fail atomically (`0`) without splitting a shared buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_set(handle: i64, idx: i64, val: i64) -> i64 {
    let Ok(i) = usize::try_from(idx) else {
        return 0;
    };
    with_state(|st| {
        if cow_get(&st.lists, handle).is_none_or(|items| i >= items.len()) {
            return 0;
        }
        let Some(slot) =
            cow_get_mut_isolated(&mut st.lists, handle).and_then(|items| items.get_mut(i))
        else {
            return 0;
        };
        *slot = val;
        1
    })
}

/// Allocate an empty deterministic insertion-ordered `Map<I64, I64>` (`rc == 1`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.maps, &mut st.next_handle, OrderedMap::default()))
}

/// Create an O(1) zero-copy CoW alias of a `Map<I64, I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_handle(&mut st.maps, handle, &mut st.next_handle))
}

/// Drop a `Map<I64, I64>` handle, decrementing `rc` and freeing its buffer at `rc == 0` (`1` or `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(cow_drop_handle(&mut st.maps, handle)))
}

/// Return the current reference count of a `Map<I64, I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_rc(handle: i64) -> i64 {
    with_state(|st| i64::try_from(cow_ref_count(&st.maps, handle)).unwrap_or(i64::MAX))
}

/// Insert or overwrite `key -> val` in `Map<I64, I64>` (in-place if `rc == 1`, CoW split if `rc > 1`).
///
/// Overwriting an existing key keeps its original insertion position.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_set(handle: i64, key: i64, val: i64) -> i64 {
    with_state(|st| {
        let Some(map) = cow_get_mut_isolated(&mut st.maps, handle) else {
            return 0;
        };
        map.insert(key, val);
        1
    })
}

/// Look up `key` in `Map<I64, I64>`, trapping (sticky error + `0`) if absent or invalid.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_get(handle: i64, key: i64) -> i64 {
    with_state(|st| {
        let Some(val) = cow_get(&st.maps, handle).and_then(|map| map.get(key)) else {
            super::decimal::set_arith_error_flag();
            return 0;
        };
        val
    })
}

/// Return `1` if `key` is present in `Map<I64, I64>`, otherwise `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_has(handle: i64, key: i64) -> i64 {
    with_state(|st| i64::from(cow_get(&st.maps, handle).is_some_and(|map| map.contains_key(key))))
}

/// Return the number of entries in `Map<I64, I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_len(handle: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.maps, handle)
            .map_or(0, |map| i64::try_from(map.len()).unwrap_or(i64::MAX))
    })
}

/// Remove `key` from `Map<I64, I64>` preserving the insertion order of the remaining entries.
///
/// Returns `1` if removed, `0` if absent or invalid; absent keys never split a shared buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_remove(handle: i64, key: i64) -> i64 {
    with_state(|st| {
        if !cow_get(&st.maps, handle).is_some_and(|map| map.contains_key(key)) {
            return 0;
        }
        cow_get_mut_isolated(&mut st.maps, handle).map_or(0, |map| i64::from(map.remove(key)))
    })
}

/// Return the key at insertion-order position `idx`, trapping (sticky error + `0`) on invalid
/// handle or out-of-bounds index.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_key_at(handle: i64, idx: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.maps, handle)
            .and_then(|map| map.entry_at(idx))
            .map_or_else(trap_zero, |(key, _)| key)
    })
}

/// Return the value at insertion-order position `idx`, trapping (sticky error + `0`) on invalid
/// handle or out-of-bounds index.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_val_at(handle: i64, idx: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.maps, handle)
            .and_then(|map| map.entry_at(idx))
            .map_or_else(trap_zero, |(_, val)| val)
    })
}

/// Return total live backing allocations
/// (`list_bufs + map_bufs + set_bufs + queue_bufs + pools + decimals + bytes + owns`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_live_allocations() -> i64 {
    with_state(|st| {
        let total = cow_live_buffers(&st.lists)
            .saturating_add(cow_live_buffers(&st.maps))
            .saturating_add(cow_live_buffers(&st.sets))
            .saturating_add(cow_live_buffers(&st.queues))
            .saturating_add(st.pools.len())
            .saturating_add(st.decimals.len())
            .saturating_add(st.bytes.len())
            .saturating_add(st.owns.len());
        count_i64(total)
    })
}
