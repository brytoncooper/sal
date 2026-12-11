#[path = "sal_interp_pool.rs"]
mod pool;

use super::{Eval, SalFault, Value, runtime};
use pool::Pool;
use std::{collections::BTreeMap, rc::Rc};

#[derive(Default)]
pub(super) struct Heap {
    next: i64,
    bytes: BTreeMap<i64, Vec<u8>>,
    lists: BTreeMap<i64, Rc<Vec<i64>>>,
    maps: BTreeMap<i64, Rc<BTreeMap<i64, i64>>>,
    pools: BTreeMap<i64, Pool>,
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

    pub(super) fn heap_call(&mut self, name: &str, args: &[Value]) -> Eval {
        // @sace-calls bytes_call
        // @sace-calls list_call
        // @sace-calls map_call
        // @sace-calls pool_call
        match name {
            name if name.starts_with("string") => string_call(name, args),
            name if name.starts_with("bytes") || name == "sal_rt_bytes_drop" => {
                self.bytes_call(name, args)
            }
            name if name.starts_with("list") => self.list_call(name, args),
            name if name.starts_with("map") => self.map_call(name, args),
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

    fn list_call(&mut self, name: &str, args: &[Value]) -> Eval {
        // @sace-calls handle
        let value = match (name, args) {
            ("listNew", []) => {
                let handle = self.handle();
                self.lists.insert(handle, Rc::default());
                Value::Int(handle)
            }
            ("listClone", [Value::Int(handle)]) => {
                let Some(data) = self.lists.get(handle).cloned() else {
                    return Ok(Value::Int(0));
                };
                let handle = self.handle();
                self.lists.insert(handle, data);
                Value::Int(handle)
            }
            ("listDrop", [Value::Int(handle)]) => Value::Bool(self.lists.remove(handle).is_some()),
            ("listLength", [Value::Int(handle)]) => {
                length(self.lists.get(handle).map_or(0, |list| list.len()))
            }
            ("listRefCount", [Value::Int(handle)]) => {
                length(self.lists.get(handle).map_or(0, Rc::strong_count))
            }
            ("listGet", [Value::Int(handle), Value::Int(index)]) => {
                let list = self.lists.get(handle).ok_or(SalFault::StaleHandle)?;
                let item = list.get(as_index(*index)).ok_or(SalFault::Bounds)?;
                Value::Int(*item)
            }
            ("listPush", [Value::Int(handle), value]) => {
                let input = int_argument(value)?;
                let Some(list) = self.lists.get_mut(handle) else {
                    return Ok(Value::Int(0));
                };
                let list = Rc::make_mut(list);
                list.push(input);
                length(list.len())
            }
            ("listPop", [Value::Int(handle)]) => {
                let value = self
                    .lists
                    .get_mut(handle)
                    .filter(|list| !list.is_empty())
                    .and_then(|list| Rc::make_mut(list).pop());
                Value::Int(value.unwrap_or(0))
            }
            ("listSet", [Value::Int(handle), Value::Int(index), value]) => {
                let input = int_argument(value)?;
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

    fn map_call(&mut self, name: &str, args: &[Value]) -> Eval {
        // @sace-calls handle
        let value = match (name, args) {
            ("mapNew", []) => {
                let handle = self.handle();
                self.maps.insert(handle, Rc::default());
                Value::Int(handle)
            }
            ("mapClone", [Value::Int(handle)]) => {
                let Some(data) = self.maps.get(handle).cloned() else {
                    return Ok(Value::Int(0));
                };
                let handle = self.handle();
                self.maps.insert(handle, data);
                Value::Int(handle)
            }
            ("mapDrop", [Value::Int(handle)]) => Value::Bool(self.maps.remove(handle).is_some()),
            ("mapLength", [Value::Int(handle)]) => {
                length(self.maps.get(handle).map_or(0, |map| map.len()))
            }
            ("mapRefCount", [Value::Int(handle)]) => {
                length(self.maps.get(handle).map_or(0, Rc::strong_count))
            }
            ("mapGet", [Value::Int(handle), key]) => {
                let key = int_argument(key)?;
                let map = self.maps.get(handle).ok_or(SalFault::StaleHandle)?;
                let item = map.get(&key).ok_or(SalFault::Bounds)?;
                Value::Int(*item)
            }
            ("mapHas", [Value::Int(handle), key]) => {
                let key = int_argument(key)?;
                Value::Bool(
                    self.maps
                        .get(handle)
                        .is_some_and(|map| map.contains_key(&key)),
                )
            }
            ("mapSet" | "mapInsert", [Value::Int(handle), key, value]) => {
                let (key, value) = (int_argument(key)?, int_argument(value)?);
                let Some(map) = self.maps.get_mut(handle) else {
                    return Ok(Value::Int(0));
                };
                Rc::make_mut(map).insert(key, value);
                Value::Int(1)
            }
            ("mapRemove", [Value::Int(handle), key]) => {
                let key = int_argument(key)?;
                let removed = self
                    .maps
                    .get_mut(handle)
                    .filter(|map| map.contains_key(&key))
                    .and_then(|map| Rc::make_mut(map).remove(&key));
                Value::Bool(removed.is_some())
            }
            _ => return Err(runtime(format!("unbound map operation {name}"))),
        };
        Ok(value)
    }

    fn pool_call(&mut self, name: &str, args: &[Value]) -> Eval {
        // @sace-calls handle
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
                let value = int_argument(value)?;
                return self
                    .pools
                    .get_mut(handle)
                    .map_or(Ok(Value::Int(-1)), |pool| pool.allocate(*handle, value));
            }
            ("poolGet", [Value::Int(handle), id]) => {
                let pool = self.pools.get(handle).ok_or(SalFault::StaleHandle)?;
                let val = pool.get(*handle, id)?.ok_or(SalFault::StaleHandle)?;
                Value::Int(val)
            }
            ("poolIsLive", [Value::Int(handle), id]) => Value::Bool(
                self.pools
                    .get(handle)
                    .is_some_and(|pool| pool.get(*handle, id).is_ok_and(|val| val.is_some())),
            ),
            ("poolSet", [Value::Int(handle), id, value]) => {
                let pool = self.pools.get_mut(handle).ok_or(SalFault::StaleHandle)?;
                Value::Bool(pool.update(*handle, id, Some(int_argument(value)?))?)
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
