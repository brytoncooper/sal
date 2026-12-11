//! Deterministic reference-counted Copy-on-Write (`rc == 1` in-place, `rc > 1` clone)
//! buffer table matching `SAL.MvsMemory.IsolateSpec`.

use std::collections::BTreeMap;

pub struct RcBuf<T> {
    rc: usize,
    data: T,
}

/// Handle-indirect table of reference-counted buffers with deterministic CoW isolation
/// and immediate zero-GC reclamation when `rc` reaches `0`.
pub struct CowTable<T> {
    next_buf_id: i64,
    handles: BTreeMap<i64, i64>,
    bufs: BTreeMap<i64, RcBuf<T>>,
}

pub const fn cow_new<T>() -> CowTable<T> {
    CowTable {
        next_buf_id: 1,
        handles: BTreeMap::new(),
        bufs: BTreeMap::new(),
    }
}

pub fn cow_clear<T>(table: &mut CowTable<T>) {
    table.next_buf_id = 1;
    table.handles.clear();
    table.bufs.clear();
}

fn alloc_buf_id<T>(table: &mut CowTable<T>) -> Option<i64> {
    let id = table.next_buf_id;
    let next = id.checked_add(1)?;
    table.next_buf_id = next;
    Some(id)
}

pub fn cow_insert<T>(table: &mut CowTable<T>, handle: i64, data: T) -> bool {
    let Some(buf_id) = alloc_buf_id(table) else {
        return false;
    };
    table.bufs.insert(buf_id, RcBuf { rc: 1, data });
    table.handles.insert(handle, buf_id);
    true
}

/// Allocate a fresh handle bound to a new `rc == 1` buffer holding `data` (`0` on exhaustion).
pub fn cow_alloc<T>(table: &mut CowTable<T>, next_handle: &mut i64, data: T) -> i64 {
    let handle = *next_handle;
    let Some(next) = handle.checked_add(1) else {
        return 0;
    };
    *next_handle = next;
    if cow_insert(table, handle, data) {
        handle
    } else {
        0
    }
}

/// O(1) zero-copy alias: point a newly allocated handle at the same backing buffer and increment `rc`.
pub fn cow_clone_handle<T>(
    table: &mut CowTable<T>,
    src_handle: i64,
    next_handle: &mut i64,
) -> i64 {
    let Some(&buf_id) = table.handles.get(&src_handle) else {
        return 0;
    };
    let Some(next_rc) = table
        .bufs
        .get(&buf_id)
        .and_then(|buf| buf.rc.checked_add(1))
    else {
        return 0;
    };
    let new_handle = *next_handle;
    let Some(next_id) = new_handle.checked_add(1) else {
        return 0;
    };
    *next_handle = next_id;
    if let Some(buf) = table.bufs.get_mut(&buf_id) {
        buf.rc = next_rc;
    }
    table.handles.insert(new_handle, buf_id);
    new_handle
}

/// Remove `handle`, decrement `rc`, and immediately free the backing buffer at `rc == 0`.
pub fn cow_drop_handle<T>(table: &mut CowTable<T>, handle: i64) -> bool {
    let Some(buf_id) = table.handles.remove(&handle) else {
        return false;
    };
    let should_free = table.bufs.get_mut(&buf_id).is_some_and(|buf| {
        buf.rc = buf.rc.saturating_sub(1);
        buf.rc == 0
    });
    if should_free {
        table.bufs.remove(&buf_id);
    }
    true
}

pub fn cow_ref_count<T>(table: &CowTable<T>, handle: i64) -> usize {
    table
        .handles
        .get(&handle)
        .and_then(|buf_id| table.bufs.get(buf_id))
        .map_or(0, |buf| buf.rc)
}

pub fn cow_get<T>(table: &CowTable<T>, handle: i64) -> Option<&T> {
    let buf_id = table.handles.get(&handle)?;
    table.bufs.get(buf_id).map(|buf| &buf.data)
}

pub fn cow_live_buffers<T>(table: &CowTable<T>) -> usize {
    table.bufs.len()
}

/// Obtain mutable access with true CoW semantics:
/// - `rc == 1`: mutates in place (zero allocation, same `buf_id`).
/// - `rc > 1`: allocates `new_buf_id` first, clones into a fresh `rc == 1` buffer,
///   then decrements shared `rc` and repoints `handle`.
pub fn cow_get_mut_isolated<T: Clone>(
    table: &mut CowTable<T>,
    handle: i64,
) -> Option<&mut T> {
    let buf_id = *table.handles.get(&handle)?;
    let shared = table.bufs.get(&buf_id)?.rc > 1;
    if !shared {
        return table.bufs.get_mut(&buf_id).map(|buf| &mut buf.data);
    }
    let new_buf_id = alloc_buf_id(table)?;
    let cloned_data = table.bufs.get(&buf_id)?.data.clone();
    let old_buf = table.bufs.get_mut(&buf_id)?;
    old_buf.rc = old_buf.rc.saturating_sub(1);
    table.bufs.insert(
        new_buf_id,
        RcBuf {
            rc: 1,
            data: cloned_data,
        },
    );
    table.handles.insert(handle, new_buf_id);
    table.bufs.get_mut(&new_buf_id).map(|buf| &mut buf.data)
}
