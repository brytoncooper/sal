use super::effects_from;
use crate::ast::{FnSig, Param, ParamMode, Span, TypeExpr};

fn sig(name: &str, params: &[(&str, &str)], ret: &str, effects: &[&str]) -> FnSig {
    let span = Span::default();
    FnSig {
        name: name.to_string(),
        params: params
            .iter()
            .map(|(p, ty)| Param {
                mode: ParamMode::Read,
                name: (*p).to_string(),
                ty: TypeExpr::named(*ty),
                span,
            })
            .collect(),
        ret: TypeExpr::named(ret),
        effects: effects_from(effects),
        span,
    }
}

/// Look up the signature and effect set of a core SAL runtime builtin.
pub fn builtin_fn_sig(name: &str) -> Option<FnSig> {
    let s = match name {
        // Pure (`effects none`) — String, Collections, Exact Base-10 Decimal, Bytes reads
        "stringLength" => sig(name, &[("text", "String")], "Int", &[]),
        "stringByteAt" => sig(name, &[("text", "String"), ("index", "Int")], "Int", &[]),
        "stringEquals" => sig(name, &[("left", "String"), ("right", "String")], "Bool", &[]),
        "bytesLength" => sig(name, &[("data", "Bytes")], "Int", &[]),
        "bytesGet" => sig(name, &[("data", "Bytes"), ("index", "Int")], "UInt8", &[]),
        "decimalFromInt" => sig(name, &[("value", "Int")], "Decimal", &[]),
        "decimalFromScaled" => {
            sig(name, &[("mantissa", "Int"), ("scale", "Int")], "Decimal", &[])
        }
        "decimalAdd" => sig(name, &[("left", "Decimal"), ("right", "Decimal")], "Decimal", &[]),
        "decimalSub" => sig(name, &[("left", "Decimal"), ("right", "Decimal")], "Decimal", &[]),
        "decimalMul" => sig(name, &[("left", "Decimal"), ("right", "Decimal")], "Decimal", &[]),
        "decimalEquals" => sig(name, &[("left", "Decimal"), ("right", "Decimal")], "Bool", &[]),
        "decimalLessThan" => sig(name, &[("left", "Decimal"), ("right", "Decimal")], "Bool", &[]),
        "decimalMantissa" => sig(name, &[("value", "Decimal")], "Int", &[]),
        "decimalScale" => sig(name, &[("value", "Decimal")], "Int", &[]),
        "listLength" => sig(name, &[("list", "Int")], "Int", &[]),
        "listGet" => sig(name, &[("list", "Int"), ("index", "Int")], "Int", &[]),
        "listRefCount" => sig(name, &[("list", "Int")], "Int", &[]),
        "poolGet" => sig(name, &[("pool", "Int"), ("id", "Int")], "Int", &[]),
        "poolIsLive" => sig(name, &[("pool", "Int"), ("id", "Int")], "Bool", &[]),
        "poolLength" => sig(name, &[("pool", "Int")], "Int", &[]),
        "poolCapacity" => sig(name, &[("pool", "Int")], "Int", &[]),
        "mapGet" => sig(name, &[("map", "Int"), ("key", "Int")], "Int", &[]),
        "mapHas" => sig(name, &[("map", "Int"), ("key", "Int")], "Bool", &[]),
        "mapLength" => sig(name, &[("map", "Int")], "Int", &[]),
        "mapRefCount" => sig(name, &[("map", "Int")], "Int", &[]),
        // Allocating / mutating heap lifecycle (`effects [alloc]`)
        "stringSlice" => sig(
            name,
            &[("text", "String"), ("start", "Int"), ("end", "Int")],
            "String",
            &["alloc"],
        ),
        "stringConcat" => sig(
            name,
            &[("left", "String"), ("right", "String")],
            "String",
            &["alloc"],
        ),
        "bytesNew" => sig(name, &[], "Bytes", &["alloc"]),
        "bytesPush" => sig(name, &[("data", "Bytes"), ("byte", "UInt8")], "Int", &["alloc"]),
        "bytesSet" => sig(
            name,
            &[("data", "Bytes"), ("index", "Int"), ("byte", "UInt8")],
            "Bool",
            &["alloc"],
        ),
        "listNew" => sig(name, &[], "Int", &["alloc"]),
        "listClone" => sig(name, &[("list", "Int")], "Int", &["alloc"]),
        "listDrop" => sig(name, &[("list", "Int")], "Bool", &["alloc"]),
        "listPush" => sig(name, &[("list", "Int"), ("value", "Int")], "Int", &["alloc"]),
        "listSet" => sig(
            name,
            &[("list", "Int"), ("index", "Int"), ("value", "Int")],
            "Bool",
            &["alloc"],
        ),
        "poolNew" => sig(name, &[], "Int", &["alloc"]),
        "poolNewBounded" => sig(name, &[("capacity", "Int")], "Int", &["alloc"]),
        "poolAlloc" => sig(name, &[("pool", "Int"), ("value", "Int")], "Int", &["alloc"]),
        "poolSet" => sig(
            name,
            &[("pool", "Int"), ("id", "Int"), ("value", "Int")],
            "Bool",
            &["alloc"],
        ),
        "poolFree" => sig(name, &[("pool", "Int"), ("id", "Int")], "Bool", &["alloc"]),
        "mapNew" => sig(name, &[], "Int", &["alloc"]),
        "mapClone" => sig(name, &[("map", "Int")], "Int", &["alloc"]),
        "mapDrop" => sig(name, &[("map", "Int")], "Bool", &["alloc"]),
        "mapSet" => sig(
            name,
            &[("map", "Int"), ("key", "Int"), ("value", "Int")],
            "Int",
            &["alloc"],
        ),
        // I/O (`effects [io]`)
        "printInt" => sig(name, &[("value", "Int")], "Int", &["io"]),
        "printText" => sig(name, &[("text", "String")], "Int", &["io"]),
        _ => return None,
    };
    Some(s)
}
