//! Deterministic insertion-ordered `Map`/`Set` storage plus CoW `Set<I64>` and FIFO `Queue<I64>`
//! C-ABI runtime operations.

use super::cow::{
    cow_alloc, cow_clone_handle, cow_drop_handle, cow_get, cow_get_mut_isolated, cow_ref_count,
};
use super::decimal::set_arith_error_flag;
use super::with_state;
use std::collections::{BTreeMap, VecDeque};

/// Insertion-ordered `i64`-keyed table: `entries` keep first-insertion order, `index` maps
/// each key to its position in `entries` for deterministic `O(log n)` lookup.
#[derive(Clone)]
pub struct Ordered<V> {
    entries: Vec<(i64, V)>,
    index: BTreeMap<i64, usize>,
}

/// Insertion-ordered `Map<I64, I64>`.
pub type OrderedMap = Ordered<i64>;

/// Insertion-ordered `Set<I64>`.
pub type OrderedSet = Ordered<()>;

impl<V> Default for Ordered<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            index: BTreeMap::new(),
        }
    }
}

impl<V: Copy> Ordered<V> {
    pub fn get(&self, key: i64) -> Option<V> {
        let &pos = self.index.get(&key)?;
        self.entries.get(pos).map(|&(_, val)| val)
    }

    pub fn contains_key(&self, key: i64) -> bool {
        self.index.contains_key(&key)
    }

    /// Insert `key -> val`; an existing key is updated in place keeping its original position.
    /// Returns `true` iff `key` was newly inserted.
    pub fn insert(&mut self, key: i64, val: V) -> bool {
        if let Some(slot) = self
            .index
            .get(&key)
            .and_then(|&pos| self.entries.get_mut(pos))
        {
            slot.1 = val;
            return false;
        }
        self.index.insert(key, self.entries.len());
        self.entries.push((key, val));
        true
    }

    /// Remove `key`, shifting later entries down so the relative order of survivors is exact.
    pub fn remove(&mut self, key: i64) -> bool {
        let Some(pos) = self.index.remove(&key) else {
            return false;
        };
        if pos < self.entries.len() {
            self.entries.remove(pos);
        }
        for (later, _) in self.entries.iter().skip(pos) {
            if let Some(slot) = self.index.get_mut(later) {
                *slot = slot.saturating_sub(1);
            }
        }
        true
    }

    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn entry_at(&self, idx: i64) -> Option<(i64, V)> {
        let i = usize::try_from(idx).ok()?;
        self.entries.get(i).copied()
    }
}

/// Saturating `usize -> i64` conversion for lengths and reference counts.
pub fn count_i64(n: usize) -> i64 {
    i64::try_from(n).unwrap_or(i64::MAX)
}

/// Set the sticky runtime trap flag and return the `0` trap sentinel.
pub fn trap_zero() -> i64 {
    set_arith_error_flag();
    0
}

/// Allocate an empty insertion-ordered `Set<I64>` (`rc == 1`), returning its handle (`0` on exhaustion).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.sets, &mut st.next_handle, OrderedSet::default()))
}

/// Create an O(1) zero-copy CoW alias of a `Set<I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_handle(&mut st.sets, handle, &mut st.next_handle))
}

/// Drop a `Set<I64>` handle, freeing its buffer at `rc == 0` (`1` if dropped, `0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(cow_drop_handle(&mut st.sets, handle)))
}

/// Return the reference count of a `Set<I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_rc(handle: i64) -> i64 {
    with_state(|st| count_i64(cow_ref_count(&st.sets, handle)))
}

/// Insert `val` into a `Set<I64>` (`1` if newly inserted, `0` if present or invalid handle).
///
/// Already-present values never split a shared (`rc > 1`) buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_insert(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        if cow_get(&st.sets, handle).is_none_or(|set| set.contains_key(val)) {
            return 0;
        }
        cow_get_mut_isolated(&mut st.sets, handle)
            .map_or(0, |set| i64::from(set.insert(val, ())))
    })
}

/// Return `1` if `val` is in a `Set<I64>`, otherwise `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_contains(handle: i64, val: i64) -> i64 {
    with_state(|st| i64::from(cow_get(&st.sets, handle).is_some_and(|set| set.contains_key(val))))
}

/// Remove `val` from a `Set<I64>` preserving the order of the rest (`1` if removed, else `0`).
///
/// Absent values never split a shared (`rc > 1`) buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_remove(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        if !cow_get(&st.sets, handle).is_some_and(|set| set.contains_key(val)) {
            return 0;
        }
        cow_get_mut_isolated(&mut st.sets, handle).map_or(0, |set| i64::from(set.remove(val)))
    })
}

/// Return the number of elements in a `Set<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_len(handle: i64) -> i64 {
    with_state(|st| cow_get(&st.sets, handle).map_or(0, |set| count_i64(set.len())))
}

/// Return the element at insertion-order position `idx`, trapping (sticky error + `0`) on
/// invalid handle or out-of-bounds index.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_get_at(handle: i64, idx: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.sets, handle)
            .and_then(|set| set.entry_at(idx))
            .map_or_else(trap_zero, |(val, ())| val)
    })
}

/// Allocate an empty FIFO `Queue<I64>` (`rc == 1`), returning its handle (`0` on exhaustion).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.queues, &mut st.next_handle, VecDeque::new()))
}

/// Create an O(1) zero-copy CoW alias of a `Queue<I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_handle(&mut st.queues, handle, &mut st.next_handle))
}

/// Drop a `Queue<I64>` handle, freeing its buffer at `rc == 0` (`1` if dropped, `0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(cow_drop_handle(&mut st.queues, handle)))
}

/// Return the reference count of a `Queue<I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_rc(handle: i64) -> i64 {
    with_state(|st| count_i64(cow_ref_count(&st.queues, handle)))
}

/// Enqueue `val` at the back of a `Queue<I64>` (CoW-isolated), returning the new length
/// (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_push(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        let Some(queue) = cow_get_mut_isolated(&mut st.queues, handle) else {
            return 0;
        };
        queue.push_back(val);
        count_i64(queue.len())
    })
}

/// Dequeue the front of a `Queue<I64>` (CoW-isolated), trapping (sticky error + `0`) when the
/// queue is empty or `handle` is invalid. Traps never split a shared buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_pop(handle: i64) -> i64 {
    with_state(|st| {
        if cow_get(&st.queues, handle).is_none_or(VecDeque::is_empty) {
            return trap_zero();
        }
        cow_get_mut_isolated(&mut st.queues, handle)
            .and_then(VecDeque::pop_front)
            .unwrap_or_else(trap_zero)
    })
}

/// Read the front of a `Queue<I64>` without removing it, trapping (sticky error + `0`) when the
/// queue is empty or `handle` is invalid.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_peek(handle: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.queues, handle)
            .and_then(|queue| queue.front().copied())
            .unwrap_or_else(trap_zero)
    })
}

/// Return the number of queued elements (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_len(handle: i64) -> i64 {
    with_state(|st| cow_get(&st.queues, handle).map_or(0, |queue| count_i64(queue.len())))
}
