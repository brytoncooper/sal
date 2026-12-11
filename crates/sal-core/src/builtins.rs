//! Single declarative registry of core SAL runtime builtins.
//!
//! Used by `sal-core` (type/effect checking) and `sal-codegen` (Cranelift JIT/AOT and WASM
//! runtime imports) so builtin names, signatures, effects, and C-ABI runtime symbols live
//! in one canonical table.

/// Declarative specification of one core SAL runtime builtin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuiltinSpec {
    pub name: &'static str,
    pub rt_symbol: &'static str,
    pub params: &'static [(&'static str, &'static str)],
    pub ret: &'static str,
    pub effects: &'static [&'static str],
}

impl BuiltinSpec {
    #[must_use]
    pub const fn arity(self) -> usize {
        self.params.len()
    }
}

const fn b(
    name: &'static str,
    rt_symbol: &'static str,
    params: &'static [(&'static str, &'static str)],
    ret: &'static str,
    effects: &'static [&'static str],
) -> BuiltinSpec {
    BuiltinSpec {
        name,
        rt_symbol,
        params,
        ret,
        effects,
    }
}

/// All core SAL runtime builtins in canonical order.
pub const BUILTIN_SPECS: &[BuiltinSpec] = &[
    // Pure (`effects none`) — String, Bytes, Exact Base-10 Decimal, Collection reads
    b("stringLength", "sal_rt_str_len", &[("text", "String")], "Int", &[]),
    b("stringByteAt", "sal_rt_str_byte_at", &[("text", "String"), ("index", "Int")], "Int", &[]),
    b("stringEquals", "sal_rt_str_eq", &[("left", "String"), ("right", "String")], "Bool", &[]),
    b("bytesLength", "sal_rt_bytes_len", &[("data", "Bytes")], "Int", &[]),
    b("bytesGet", "sal_rt_bytes_get", &[("data", "Bytes"), ("index", "Int")], "UInt8", &[]),
    b("decimalFromInt", "sal_rt_dec_from_int", &[("value", "Int")], "Decimal", &[]),
    b(
        "decimalFromScaled",
        "sal_rt_dec_from_scaled",
        &[("mantissa", "Int"), ("scale", "Int")],
        "Decimal",
        &[],
    ),
    b("decimalAdd", "sal_rt_dec_add", &[("left", "Decimal"), ("right", "Decimal")], "Decimal", &[]),
    b("decimalSub", "sal_rt_dec_sub", &[("left", "Decimal"), ("right", "Decimal")], "Decimal", &[]),
    b("decimalMul", "sal_rt_dec_mul", &[("left", "Decimal"), ("right", "Decimal")], "Decimal", &[]),
    b("decimalEquals", "sal_rt_dec_eq", &[("left", "Decimal"), ("right", "Decimal")], "Bool", &[]),
    b(
        "decimalLessThan",
        "sal_rt_dec_lt",
        &[("left", "Decimal"), ("right", "Decimal")],
        "Bool",
        &[],
    ),
    b("decimalMantissa", "sal_rt_dec_mantissa", &[("value", "Decimal")], "Int", &[]),
    b("decimalScale", "sal_rt_dec_scale", &[("value", "Decimal")], "Int", &[]),
    b("listLength", "sal_rt_list_len", &[("list", "Int")], "Int", &[]),
    b("listGet", "sal_rt_list_get", &[("list", "Int"), ("index", "Int")], "Int", &[]),
    b("listRefCount", "sal_rt_list_rc", &[("list", "Int")], "Int", &[]),
    b("poolGet", "sal_rt_pool_get", &[("pool", "Int"), ("id", "Int")], "Int", &[]),
    b("poolIsLive", "sal_rt_pool_is_live", &[("pool", "Int"), ("id", "Int")], "Bool", &[]),
    b("poolLength", "sal_rt_pool_len", &[("pool", "Int")], "Int", &[]),
    b("poolCapacity", "sal_rt_pool_capacity", &[("pool", "Int")], "Int", &[]),
    b("mapGet", "sal_rt_map_get", &[("map", "Int"), ("key", "Int")], "Int", &[]),
    b("mapHas", "sal_rt_map_has", &[("map", "Int"), ("key", "Int")], "Bool", &[]),
    b("mapLength", "sal_rt_map_len", &[("map", "Int")], "Int", &[]),
    b("mapRefCount", "sal_rt_map_rc", &[("map", "Int")], "Int", &[]),
    b("mapKeyAt", "sal_rt_map_key_at", &[("map", "Int"), ("index", "Int")], "Int", &[]),
    b("mapValAt", "sal_rt_map_val_at", &[("map", "Int"), ("index", "Int")], "Int", &[]),
    b("setRefCount", "sal_rt_set_rc", &[("set", "Int")], "Int", &[]),
    b("setContains", "sal_rt_set_contains", &[("set", "Int"), ("value", "Int")], "Bool", &[]),
    b("setLength", "sal_rt_set_len", &[("set", "Int")], "Int", &[]),
    b("setGetAt", "sal_rt_set_get_at", &[("set", "Int"), ("index", "Int")], "Int", &[]),
    b("queueRefCount", "sal_rt_queue_rc", &[("queue", "Int")], "Int", &[]),
    b("queuePeek", "sal_rt_queue_peek", &[("queue", "Int")], "Int", &[]),
    b("queueLength", "sal_rt_queue_len", &[("queue", "Int")], "Int", &[]),
    // Allocating / mutating heap lifecycle (`effects [alloc]`)
    b(
        "stringSlice",
        "sal_rt_str_slice",
        &[("text", "String"), ("start", "Int"), ("end", "Int")],
        "String",
        &["alloc"],
    ),
    b(
        "stringConcat",
        "sal_rt_str_concat",
        &[("left", "String"), ("right", "String")],
        "String",
        &["alloc"],
    ),
    b("bytesNew", "sal_rt_bytes_new", &[], "Bytes", &["alloc"]),
    b("bytesPush", "sal_rt_bytes_push", &[("data", "Bytes"), ("byte", "UInt8")], "Int", &["alloc"]),
    b(
        "bytesSet",
        "sal_rt_bytes_set",
        &[("data", "Bytes"), ("index", "Int"), ("byte", "UInt8")],
        "Bool",
        &["alloc"],
    ),
    b("listNew", "sal_rt_list_new", &[], "Int", &["alloc"]),
    b("listClone", "sal_rt_list_clone", &[("list", "Int")], "Int", &["alloc"]),
    b("listDrop", "sal_rt_list_drop", &[("list", "Int")], "Bool", &["alloc"]),
    b("listPush", "sal_rt_list_push", &[("list", "Int"), ("value", "Int")], "Int", &["alloc"]),
    b(
        "listSet",
        "sal_rt_list_set",
        &[("list", "Int"), ("index", "Int"), ("value", "Int")],
        "Bool",
        &["alloc"],
    ),
    b("poolNew", "sal_rt_pool_new", &[], "Int", &["alloc"]),
    b("poolNewBounded", "sal_rt_pool_new_bounded", &[("capacity", "Int")], "Int", &["alloc"]),
    b("poolAlloc", "sal_rt_pool_alloc", &[("pool", "Int"), ("value", "Int")], "Int", &["alloc"]),
    b(
        "poolSet",
        "sal_rt_pool_set",
        &[("pool", "Int"), ("id", "Int"), ("value", "Int")],
        "Bool",
        &["alloc"],
    ),
    b("poolFree", "sal_rt_pool_free", &[("pool", "Int"), ("id", "Int")], "Bool", &["alloc"]),
    b("mapNew", "sal_rt_map_new", &[], "Int", &["alloc"]),
    b("mapClone", "sal_rt_map_clone", &[("map", "Int")], "Int", &["alloc"]),
    b("mapDrop", "sal_rt_map_drop", &[("map", "Int")], "Bool", &["alloc"]),
    b(
        "mapSet",
        "sal_rt_map_set",
        &[("map", "Int"), ("key", "Int"), ("value", "Int")],
        "Int",
        &["alloc"],
    ),
    b("mapRemove", "sal_rt_map_remove", &[("map", "Int"), ("key", "Int")], "Bool", &["alloc"]),
    b("setNew", "sal_rt_set_new", &[], "Int", &["alloc"]),
    b("setClone", "sal_rt_set_clone", &[("set", "Int")], "Int", &["alloc"]),
    b("setDrop", "sal_rt_set_drop", &[("set", "Int")], "Bool", &["alloc"]),
    b("setInsert", "sal_rt_set_insert", &[("set", "Int"), ("value", "Int")], "Int", &["alloc"]),
    b("setRemove", "sal_rt_set_remove", &[("set", "Int"), ("value", "Int")], "Bool", &["alloc"]),
    b("queueNew", "sal_rt_queue_new", &[], "Int", &["alloc"]),
    b("queueClone", "sal_rt_queue_clone", &[("queue", "Int")], "Int", &["alloc"]),
    b("queueDrop", "sal_rt_queue_drop", &[("queue", "Int")], "Bool", &["alloc"]),
    b("queuePush", "sal_rt_queue_push", &[("queue", "Int"), ("value", "Int")], "Int", &["alloc"]),
    b("queuePop", "sal_rt_queue_pop", &[("queue", "Int")], "Int", &["alloc"]),
    // I/O (`effects [io]`)
    b("printInt", "sal_rt_io_print_i64", &[("value", "Int")], "Int", &["io"]),
    b("printText", "sal_rt_io_print_str", &[("text", "String")], "Int", &["io"]),
];

/// Look up a core SAL runtime builtin specification by SAL name.
#[must_use]
pub fn lookup_builtin(name: &str) -> Option<BuiltinSpec> {
    BUILTIN_SPECS.iter().copied().find(|spec| spec.name == name)
}
