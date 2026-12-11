#[path = "sal_interp_pool.rs"]
mod pool;

#[path = "sal_interp_ordered.rs"]
mod ordered;

use super::{Eval, SalFault, Value, runtime};
use pool::Pool;
use sal_core::TypeExpr;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

/// One family of copy-on-write handle tables (`lists`, `maps`, ...).
type Table<T> = fn(&mut Heap) -> &mut BTreeMap<i64, Rc<T>>;

#[derive(Default)]
pub(super) struct Heap {
    next: i64,
    bytes: BTreeMap<i64, Vec<u8>>,
    lists: BTreeMap<i64, Rc<Vec<Value>>>,
    /// Insertion-ordered entries: overwriting keeps a key's first position.
    maps: BTreeMap<i64, Rc<Vec<(Value, Value)>>>,
    sets: BTreeMap<i64, Rc<Vec<Value>>>,
    queues: BTreeMap<i64, Rc<VecDeque<Value>>>,
    pools: BTreeMap<i64, Pool>,
    /// Type arguments of typed containers (`List<Int32>` -> `[Int32]`). Legacy `Int`-handle
    /// containers have none and keep storing plain `Int` words.
    types: BTreeMap<i64, Vec<TypeExpr>>,
}

impl Heap {
    fn handle(&mut self) -> i64 {
        self.next += 1;
        self.next
    }

    pub(super) fn insert_bytes(&mut self, bytes: Vec<u8>) -> Value {
        // @sace-calls handle
        let handle = self.handle();
        self.bytes.insert(handle, bytes);
        Value::BytesHandle(handle)
    }

    pub(super) fn bytes_contents(&self, handle: i64) -> Vec<u8> {
        self.bytes.get(&handle).cloned().unwrap_or_default()
    }

    /// Type arguments recorded for a typed container handle.
    pub(super) fn container_types(&self, handle: i64) -> Option<&[TypeExpr]> {
        self.types.get(&handle).map(Vec::as_slice)
    }

    /// Mark `handle` as a typed container over `args`.
    pub(super) fn set_container_types(&mut self, handle: i64, args: Vec<TypeExpr>) {
        self.types.insert(handle, args);
    }

    /// Elements of a typed `List` handle (for `asSlice`).
    pub(super) fn list_items(&self, handle: i64) -> Eval<Vec<Value>> {
        self.lists.get(&handle).map(|items| items.to_vec()).ok_or(SalFault::StaleHandle)
    }

    /// The stored form of an element or key: typed containers keep the value itself, legacy
    /// containers its `Int` word (pool ids pack to their ABI integer).
    fn store(&self, handle: i64, value: &Value) -> Eval {
        if self.types.contains_key(&handle) {
            Ok(value.clone())
        } else {
            int_argument(value).map(Value::Int)
        }
    }

    // @sace-calls handle
    /// `New` / `Clone` / `Drop` / `RefCount` of one copy-on-write container family; a clone
    /// is an O(1) alias that keeps the element types.
    fn lifecycle<T: Default>(&mut self, table: Table<T>, op: &str, args: &[Value]) -> Option<Value> {
        Some(match (op, args) {
            ("New", []) => {
                let handle = self.handle();
                table(self).insert(handle, Rc::default());
                Value::Int(handle)
            }
            ("Clone", [Value::Int(handle)]) => {
                let Some(data) = table(self).get(handle).cloned() else {
                    return Some(Value::Int(0));
                };
                let alias = self.handle();
                table(self).insert(alias, data);
                if let Some(types) = self.types.get(handle).cloned() {
                    self.types.insert(alias, types);
                }
                Value::Int(alias)
            }
            ("Drop", [Value::Int(handle)]) => {
                self.types.remove(handle);
                Value::Bool(table(self).remove(handle).is_some())
            }
            ("RefCount", [Value::Int(handle)]) => {
                length(table(self).get(handle).map_or(0, Rc::strong_count))
            }
            _ => return None,
        })
    }

    pub(super) fn heap_call(&mut self, name: &str, args: &[Value]) -> Eval {
        // @sace-calls bytes_call
        // @sace-calls list_call
        // @sace-calls map_call
        // @sace-calls set_call
        // @sace-calls queue_call
        // @sace-calls pool_call
        match name {
            name if name.starts_with("string") => string_call(name, args),
            name if name.starts_with("bytes") || name == "sal_rt_bytes_drop" => {
                self.bytes_call(name, args)
            }
            name if name.starts_with("list") => self.list_call(name, args),
            name if name.starts_with("map") => self.map_call(name, args),
            name if name.starts_with("set") => self.set_call(name, args),
            name if name.starts_with("queue") => self.queue_call(name, args),
            name if name.starts_with("pool") || name.starts_with("sal_rt_pool_") => {
                self.pool_call(name, args)
            }
            _ => Err(runtime(format!("unbound host function {name}"))),
        }
    }

    fn bytes_call(&mut self, name: &str, args: &[Value]) -> Eval {
        // @sace-calls insert_bytes
        let value = match (name, args) {
            ("bytesNew", []) => self.insert_bytes(Vec::new()),
            ("bytesLength", [Value::BytesHandle(handle)]) => {
                length(self.bytes.get(handle).map_or(0, Vec::len))
            }
            ("bytesGet", [Value::BytesHandle(handle), Value::Int(index)]) => {
                let values = self.bytes.get(handle).ok_or(SalFault::StaleHandle)?;
                let byte = values.get(as_index(*index)).ok_or(SalFault::Bounds)?;
                Value::UInt8(*byte)
            }
            ("bytesPush", [Value::BytesHandle(handle), Value::UInt8(byte)]) => {
                let Some(bytes) = self.bytes.get_mut(handle) else {
                    return Ok(Value::Int(-1));
                };
                bytes.push(*byte);
                length(bytes.len())
            }
            (
                "bytesSet",
                [
                    Value::BytesHandle(handle),
                    Value::Int(index),
                    Value::UInt8(byte),
                ],
            ) => Value::Bool(
                self.bytes
                    .get_mut(handle)
                    .and_then(|bytes| bytes.get_mut(as_index(*index)))
                    .is_some_and(|value| {
                        *value = *byte;
                        true
                    }),
            ),
            ("sal_rt_bytes_drop", [Value::BytesHandle(handle)]) => {
                Value::Int(i64::from(self.bytes.remove(handle).is_some()))
            }
            _ => return Err(runtime(format!("unbound bytes operation {name}"))),
        };
        Ok(value)
    }

    // @sace-calls lifecycle
    // @sace-calls store
    fn list_call(&mut self, name: &str, args: &[Value]) -> Eval {
        let op = name.strip_prefix("list").unwrap_or_default();
        if let Some(value) = self.lifecycle(|heap| &mut heap.lists, op, args) {
            return Ok(value);
        }
        let value = match (op, args) {
            ("Length", [Value::Int(handle)]) => {
                length(self.lists.get(handle).map_or(0, |list| list.len()))
            }
            ("Get", [Value::Int(handle), Value::Int(index)]) => {
                let list = self.lists.get(handle).ok_or(SalFault::StaleHandle)?;
                list.get(as_index(*index)).ok_or(SalFault::Bounds)?.clone()
            }
            ("Push", [Value::Int(handle), value]) => {
                let input = self.store(*handle, value)?;
                let Some(list) = self.lists.get_mut(handle) else {
                    return Ok(Value::Int(0));
                };
                let list = Rc::make_mut(list);
                list.push(input);
                length(list.len())
            }
            ("Pop", [Value::Int(handle)]) => {
                let value = self
                    .lists
                    .get_mut(handle)
                    .filter(|list| !list.is_empty())
                    .and_then(|list| Rc::make_mut(list).pop());
                value.unwrap_or(Value::Int(0))
            }
            ("Set", [Value::Int(handle), Value::Int(index), value]) => {
                let input = self.store(*handle, value)?;
                let index = as_index(*index);
                let Some(list) = self.lists.get_mut(handle).filter(|list| index < list.len())
                else {
                    return Ok(Value::Bool(false));
                };
                Rc::make_mut(list)[index] = input;
                Value::Bool(true)
            }
            _ => return Err(runtime(format!("unbound list operation {name}"))),
        };
        Ok(value)
    }

    fn pool_call(&mut self, name: &str, args: &[Value]) -> Eval {
        // @sace-calls handle
        // @sace-calls store
        // @sace-calls allocate
        // @sace-calls capacity
        // @sace-calls live_count
        // @sace-calls update
        let value = match (name, args) {
            ("poolNew" | "poolNewBounded", _) => {
                let capacity = if let [Value::Int(capacity)] = args {
                    let Ok(capacity) = usize::try_from(*capacity) else {
                        return Ok(Value::Int(0));
                    };
                    Some(capacity)
                } else {
                    None
                };
                let handle = self.handle();
                self.pools.insert(handle, Pool::new(capacity));
                Value::Int(handle)
            }
            ("poolAlloc", [Value::Int(handle), value]) => {
                let value = self.store(*handle, value)?;
                return self
                    .pools
                    .get_mut(handle)
                    .map_or(Ok(Value::Int(-1)), |pool| pool.allocate(*handle, value));
            }
            ("poolGet", [Value::Int(handle), id]) => {
                let pool = self.pools.get(handle).ok_or(SalFault::StaleHandle)?;
                pool.get(*handle, id)?.ok_or(SalFault::StaleHandle)?.clone()
            }
            ("poolIsLive", [Value::Int(handle), id]) => Value::Bool(
                self.pools
                    .get(handle)
                    .is_some_and(|pool| pool.get(*handle, id).is_ok_and(|val| val.is_some())),
            ),
            ("poolSet", [Value::Int(handle), id, value]) => {
                let value = self.store(*handle, value)?;
                let pool = self.pools.get_mut(handle).ok_or(SalFault::StaleHandle)?;
                Value::Bool(pool.update(*handle, id, Some(value))?)
            }
            ("poolFree", [Value::Int(handle), id]) => {
                let pool = self.pools.get_mut(handle).ok_or(SalFault::StaleHandle)?;
                Value::Bool(pool.update(*handle, id, None)?)
            }
            ("poolLength", [Value::Int(handle)]) => {
                length(self.pools.get(handle).map_or(0, Pool::live_count))
            }
            ("poolCapacity" | "sal_rt_pool_capacity", [Value::Int(handle)]) => {
                length(self.pools.get(handle).map_or(0, Pool::capacity))
            }
            // The generated linearity check consumes a Token through this host
            // function. An aggregate argument cannot name a runtime pool.
            ("sal_rt_pool_capacity", [Value::Record(..)]) => Value::Int(0),
            ("sal_rt_pool_drop", [Value::Int(handle)]) => {
                self.types.remove(handle);
                Value::Int(i64::from(self.pools.remove(handle).is_some()))
            }
            _ => return Err(runtime(format!("unbound pool operation {name}"))),
        };
        Ok(value)
    }
}

fn length(count: usize) -> Value {
    Value::Int(i64::try_from(count).unwrap_or(i64::MAX))
}

fn as_index(index: i64) -> usize {
    usize::try_from(index).unwrap_or(usize::MAX)
}

fn int_argument(value: &Value) -> Eval<i64> {
    value.as_i64().ok_or_else(|| runtime("expected Int"))
}

fn string_call(name: &str, args: &[Value]) -> Eval {
    let value = match (name, args) {
        ("stringLength", [Value::String(text)]) => length(text.len()),
        ("stringEquals", [Value::String(left), Value::String(right)]) => Value::Bool(left == right),
        ("stringConcat", [Value::String(left), Value::String(right)]) => {
            Value::String(format!("{left}{right}"))
        }
        ("stringByteAt", [Value::String(text), Value::Int(index)]) => {
            let byte = text.as_bytes().get(as_index(*index)).ok_or(SalFault::Bounds)?;
            Value::Int(i64::from(*byte))
        }
        ("stringSlice", [Value::String(text), Value::Int(start), Value::Int(end)]) => {
            let lo = usize::try_from(*start).map_err(|_| SalFault::Bounds)?;
            let hi = usize::try_from(*end).map_err(|_| SalFault::Bounds)?;
            if lo > hi || hi > text.len() {
                return Err(SalFault::Bounds);
            }
            let slice = text.get(lo..hi).ok_or(SalFault::Bounds)?;
            Value::String(slice.to_owned())
        }
        _ => return Err(runtime(format!("unbound string operation {name}"))),
    };
    Ok(value)
}
