use super::EvalValue;
use super::heap::Heap;
use std::collections::BTreeMap;

#[derive(Clone, PartialEq)]
pub(super) enum Value {
    Unit,
    Bool(bool),
    Int(i64),
    Int8(i8),
    Int16(i16),
    Int32(i32),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Float32(f32),
    Float64(f64),
    Decimal(i128, u8),
    String(String),
    BytesHandle(i64),
    Secret(Box<Self>),
    List(Vec<Self>),
    Map(BTreeMap<String, Self>),
    Record(String, BTreeMap<String, Self>),
    Choice(String, String, Vec<Self>),
    PoolHandle {
        pool_id: u64,
        slot: usize,
        r#gen: u64,
    },
}

impl Heap {
    pub(super) fn value_from_host(&mut self, value: EvalValue) -> Value {
        // @sace-calls insert_bytes
        match value {
            EvalValue::Unit => Value::Unit,
            EvalValue::Bool(value) => Value::Bool(value),
            EvalValue::Int(value) => Value::Int(value),
            EvalValue::Int8(value) => Value::Int8(value),
            EvalValue::Int16(value) => Value::Int16(value),
            EvalValue::Int32(value) => Value::Int32(value),
            EvalValue::UInt8(value) => Value::UInt8(value),
            EvalValue::UInt16(value) => Value::UInt16(value),
            EvalValue::UInt32(value) => Value::UInt32(value),
            EvalValue::UInt64(value) => Value::UInt64(value),
            EvalValue::Float32(value) => Value::Float32(value),
            EvalValue::Float64(value) => Value::Float64(value),
            EvalValue::String(value) => Value::String(value),
            EvalValue::Decimal(n, scale) => Value::Decimal(n, scale),
            EvalValue::Bytes(bytes) => self.insert_bytes(bytes),
            EvalValue::List(items) => Value::List(
                items
                    .into_iter()
                    .map(|item| self.value_from_host(item))
                    .collect(),
            ),
            EvalValue::Map(items) => Value::Map(
                items
                    .into_iter()
                    .map(|(key, item)| (key, self.value_from_host(item)))
                    .collect(),
            ),
            EvalValue::Record(name, fields) => Value::Record(
                name,
                fields
                    .into_iter()
                    .map(|(key, item)| (key, self.value_from_host(item)))
                    .collect(),
            ),
            EvalValue::Choice(name, variant, payload) => Value::Choice(
                name,
                variant,
                payload
                    .into_iter()
                    .map(|item| self.value_from_host(item))
                    .collect(),
            ),
            EvalValue::PoolHandle {
                pool_id,
                slot,
                r#gen,
            } => Value::PoolHandle {
                pool_id,
                slot,
                r#gen,
            },
        }
    }

    pub(super) fn value_to_host(&self, value: Value) -> EvalValue {
        // @sace-calls bytes_contents
        match value {
            Value::Unit => EvalValue::Unit,
            Value::Bool(value) => EvalValue::Bool(value),
            Value::Int(value) => EvalValue::Int(value),
            Value::Int8(value) => EvalValue::Int8(value),
            Value::Int16(value) => EvalValue::Int16(value),
            Value::Int32(value) => EvalValue::Int32(value),
            Value::UInt8(value) => EvalValue::UInt8(value),
            Value::UInt16(value) => EvalValue::UInt16(value),
            Value::UInt32(value) => EvalValue::UInt32(value),
            Value::UInt64(value) => EvalValue::UInt64(value),
            Value::Float32(value) => EvalValue::Float32(value),
            Value::Float64(value) => EvalValue::Float64(value),
            Value::String(value) => EvalValue::String(value),
            Value::Decimal(n, scale) => EvalValue::Decimal(n, scale),
            Value::BytesHandle(handle) => EvalValue::Bytes(self.bytes_contents(handle)),
            Value::Secret(inner) => self.value_to_host(*inner),
            Value::List(items) => EvalValue::List(
                items
                    .into_iter()
                    .map(|item| self.value_to_host(item))
                    .collect(),
            ),
            Value::Map(items) => EvalValue::Map(
                items
                    .into_iter()
                    .map(|(key, item)| (key, self.value_to_host(item)))
                    .collect(),
            ),
            Value::Record(name, fields) => EvalValue::Record(
                name,
                fields
                    .into_iter()
                    .map(|(key, item)| (key, self.value_to_host(item)))
                    .collect(),
            ),
            Value::Choice(name, variant, payload) => EvalValue::Choice(
                name,
                variant,
                payload
                    .into_iter()
                    .map(|item| self.value_to_host(item))
                    .collect(),
            ),
            Value::PoolHandle { .. } => EvalValue::Int(value.as_i64().unwrap_or(-1)),
        }
    }
}

/// Exact decimal equality across scales (`1.0 == 1.00`).
fn decimal_eq(a: i128, a_scale: u8, b: i128, b_scale: u8) -> bool {
    let (low, low_scale, high, high_scale) =
        if a_scale <= b_scale { (a, a_scale, b, b_scale) } else { (b, b_scale, a, a_scale) };
    10_i128
        .checked_pow(u32::from(high_scale - low_scale))
        .and_then(|factor| low.checked_mul(factor))
        == Some(high)
}

impl Heap {
    /// Structural `==` / `assertEq`: decimals compare by value, `Bytes` by content, and
    /// records, choices, arrays, maps and secrets element by element.
    // @sace-calls decimal_eq
    // @sace-calls bytes_contents
    // @sace-calls all_equal
    // @sace-calls fields_equal
    pub(super) fn values_equal(&self, left: &Value, right: &Value) -> bool {
        match (left, right) {
            (Value::Decimal(a, sa), Value::Decimal(b, sb)) => decimal_eq(*a, *sa, *b, *sb),
            (Value::BytesHandle(a), Value::BytesHandle(b)) => {
                a == b || self.bytes_contents(*a) == self.bytes_contents(*b)
            }
            (Value::Secret(a), Value::Secret(b)) => self.values_equal(a, b),
            (Value::List(a), Value::List(b)) => self.all_equal(a, b),
            (Value::Map(a), Value::Map(b)) => self.fields_equal(a, b),
            (Value::Record(na, a), Value::Record(nb, b)) => na == nb && self.fields_equal(a, b),
            (Value::Choice(ca, va, a), Value::Choice(cb, vb, b)) => {
                ca == cb && va == vb && self.all_equal(a, b)
            }
            _ => left == right,
        }
    }

    fn all_equal(&self, left: &[Value], right: &[Value]) -> bool {
        left.len() == right.len() && left.iter().zip(right).all(|(a, b)| self.values_equal(a, b))
    }

    fn fields_equal(&self, left: &BTreeMap<String, Value>, right: &BTreeMap<String, Value>) -> bool {
        left.len() == right.len()
            && left.iter().zip(right).all(|((ka, a), (kb, b))| ka == kb && self.values_equal(a, b))
    }
}
