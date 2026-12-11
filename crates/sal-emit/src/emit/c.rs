//! Zero-alloc C11 emitter (and `--header` public header) printed directly from `SAL-MIR`:
//! [`lower_for_emit`] + [`gate_mir`] under [`C_FEATURES`], then records / choices in lexical
//! dependency order (over [`topo_type_order`]), `unit` typedefs, extern declarations and
//! prototypes, and (unless `--header`) every function body; structural-hash helpers are
//! attached from [`mir_hash_use`]. Namespaced functions and types use the `sal_ns_…` ABI of the
//! AOT objects; externs keep their bare C names. Every construct C11 cannot lower soundly fails
//! closed.

#[path = "c_conv.rs"]
mod c_conv;

#[path = "c_ctrl.rs"]
mod c_ctrl;

#[path = "c_expr.rs"]
mod c_expr;

#[path = "c_fn.rs"]
mod c_fn;

#[path = "c_ops.rs"]
mod c_ops;

#[path = "c_runtime.rs"]
mod c_runtime;

use super::EmitError;
use super::mir_common::{MirTargetFeatures, gate_mir, lower_for_emit, mir_hash_use, topo_type_order};
use super::order::types_in_dependency_order;
use super::p111_walk::Node;
use super::p112::{C_DEC_HASH, DEC_HASH, HashUse, attach_hash_helpers, walk_fn};
use super::p112_views::require_view_place;
use sal_mir::mir::{MirFunction, MirModule, MirType, extern_symbol};
use c_fn::{emit_fn, param_list};
use c_ops::{TARGET, c_decl, c_ident, c_name, c_type};
use c_runtime::{CUses, emit_c_preamble};
use sal_core::ast::{Expr, Item, Module};
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CEmitOptions {
    pub emit_header: bool,
    pub fault_flag: bool,
}

/// What C11 lowers: 64-bit scalars, `Decimal128`, UTF-8 `String`, payload choices, `match`,
/// recursion, effects, structural `hash`, scalar `Slice<T>` views, and externs. `Bytes`,
/// aggregate views, `Own<T>` boxes, and runtime containers need the SAL heap runtime.
const C_FEATURES: MirTargetFeatures = MirTargetFeatures {
    allow_64bit: true, allow_decimal: true, allow_string: true, allow_bytes: false,
    allow_choice_payload: true, allow_match: true, allow_recursion: true, allow_impure: true,
    allow_hash: true, allow_slice_scalar: true, allow_slice_agg: false, allow_own: false,
    allow_containers: false, allow_externs: true,
};

/// Structural-hash externs, defined natively instead of declared.
const HASH_EXTERNS: [&str; 3] = ["sal_rt_hash_init", "sal_rt_hash_mix", DEC_HASH];

/// The record / choice a field of type `ty` holds by value (and so must follow).
fn value_dep(ty: &MirType) -> Option<&str> {
    match ty {
        MirType::Record(n) | MirType::Choice(n) => Some(n),
        MirType::Array(elem, _) => value_dep(elem),
        _ => None,
    }
}

/// Every record / choice as `(name, is_choice)` after the types it holds by value, choosing the
/// lexically first ready type each step (Kahn), so declaration order never depends on source
/// order and matches the other emitters' `Beta, Zulu, Alpha` contract.
// @sace-calls topo_type_order
// @sace-calls value_dep
fn type_order(mir: &MirModule) -> Vec<(&str, bool)> {
    let mut pending: BTreeSet<(&str, bool)> = topo_type_order(mir).into_iter().collect();
    let deps = |name: &str, is_choice: bool| -> Vec<&MirType> {
        let record = mir.records.get(name).filter(|_| !is_choice).into_iter().flat_map(|r| &r.fields);
        let choice = mir.choices.get(name).filter(|_| is_choice).into_iter().flat_map(|c| &c.variants).flat_map(|v| &v.fields);
        record.chain(choice).map(|f| &f.ty).collect()
    };
    let mut order = Vec::with_capacity(pending.len());
    while let Some(&next) = pending.iter().find(|(n, c)| deps(n, *c).into_iter().filter_map(value_dep).all(|d| order.iter().any(|(o, _)| *o == d))) {
        pending.remove(&next);
        order.push(next);
    }
    order.extend(pending);
    order
}

/// `typedef`s of every record and choice in [`type_order`], then the erased `unit` aliases.
// @sace-calls type_order
// @sace-calls c_name
// @sace-calls c_ident
// @sace-calls c_decl
// @sace-calls c_type
fn emit_types(mir: &MirModule, uses: &mut CUses, out: &mut String) -> Result<(), EmitError> {
    for (name, is_choice) in type_order(mir) {
        let cname = c_name(name);
        if let Some(r) = mir.records.get(name).filter(|_| !is_choice) {
            out.push_str("typedef struct {\n");
            if r.fields.is_empty() {
                out.push_str("    uint8_t _empty;\n");
            }
            for f in &r.fields {
                let _ = writeln!(out, "    {};", c_decl(&f.ty, &c_ident(&f.name), uses)?);
            }
            let _ = writeln!(out, "}} {cname};\n");
            continue;
        }
        let Some(c) = mir.choices.get(name) else { continue };
        out.push_str("typedef enum {\n");
        if !c.variants.iter().any(|v| !v.fields.is_empty()) {
            c.variants.iter().for_each(|v| { let _ = writeln!(out, "    {cname}_{},", c_name(&v.name)); });
            let _ = writeln!(out, "}} {cname};\n");
            continue;
        }
        c.variants.iter().for_each(|v| { let _ = writeln!(out, "    {cname}_TAG_{} = {},", c_name(&v.name), v.tag); });
        let _ = writeln!(out, "}} {cname}_Tag;\n\ntypedef struct {{\n    {cname}_Tag tag;\n    union {{");
        for v in c.variants.iter().filter(|v| !v.fields.is_empty()) {
            out.push_str("        struct {\n");
            for f in &v.fields {
                let _ = writeln!(out, "            {};", c_decl(&f.ty, &c_ident(&f.name), uses)?);
            }
            let _ = writeln!(out, "        }} {};", c_name(&v.name));
        }
        let _ = writeln!(out, "    }} data;\n}} {cname};\n");
    }
    for (name, ty) in &mir.units {
        let _ = writeln!(out, "typedef {} {}; /* compile-time unit erased */", c_type(ty, uses)?, c_name(name));
    }
    Ok(())
}

/// The `--header` text: includes, the `SalDecimal` / view typedefs and fault flag it needs,
/// then `body` (types and prototypes).
fn header(body: &str, uses: &CUses, opts: CEmitOptions) -> String {
    let mut hdr = String::with_capacity(body.len() + 256);
    hdr.push_str("/* Generated by SAL Stage 0 — C11 public header */\n#pragma once\n#include <stdint.h>\n#include <stdbool.h>\n\n");
    if uses.uses_decimal {
        hdr.push_str(
            "__extension__ typedef __int128 sal_i128;\n\
             __extension__ typedef unsigned __int128 sal_u128;\n\
             typedef struct { sal_i128 mantissa; uint8_t scale; } SalDecimal;\n\n",
        );
    }
    for typedef in &uses.slice_typedefs {
        hdr.push_str(typedef);
        hdr.push('\n');
    }
    if opts.fault_flag {
        hdr.push_str("extern int sal_fault;\nextern int sal_fault_code;\n\n");
    }
    hdr.push_str(body);
    hdr
}

/// The C11 source (or header) of a gated `SAL-MIR` module.
// @sace-calls emit_types
// @sace-calls mir_hash_use
// @sace-calls extern_symbol
// @sace-calls c_ident
// @sace-calls c_type
// @sace-calls param_list
// @sace-calls c_name
// @sace-calls header
// @sace-calls emit_fn
// @sace-calls emit_c_preamble
fn emit_mir(mir: &MirModule, opts: CEmitOptions) -> Result<String, EmitError> {
    let mut uses = CUses { fault_flag: opts.fault_flag, ..CUses::default() };
    let mut body = String::new();
    emit_types(mir, &mut uses, &mut body)?;
    // `sal_rt_dec_hash` follows the typedefs, once `SalDecimal` is in the preamble.
    if !opts.emit_header && mir_hash_use(mir).dec {
        uses.uses_decimal = true;
        body.push_str(C_DEC_HASH);
    }
    let mut externs: Vec<_> = mir.externs.iter().filter(|e| !HASH_EXTERNS.contains(&e.name.as_str())).collect();
    externs.sort_by(|a, b| a.name.cmp(&b.name));
    for e in externs {
        let (ret, params) = (c_type(&e.ret, &mut uses)?, param_list(&e.params, &mut uses)?);
        let _ = writeln!(body, "extern {ret} {}({params});\n", c_ident(extern_symbol(&e.name)));
    }
    let mut fns: Vec<&MirFunction> = mir.functions.iter().collect();
    fns.sort_by(|a, b| a.name.cmp(&b.name));
    for f in &fns {
        let (ret, params) = (c_type(&f.ret, &mut uses)?, param_list(&f.params, &mut uses)?);
        let _ = writeln!(body, "{ret} {}({params});", c_name(&f.name));
    }
    if opts.emit_header {
        return Ok(header(&body, &uses, opts));
    }
    body.push('\n');
    for f in fns {
        emit_fn(mir, f, &mut uses, &mut body)?;
    }
    let mut out = String::with_capacity(body.len() + 512);
    emit_c_preamble(&mut out, &uses);
    out.push_str(&body);
    Ok(out)
}

/// `asSlice` must borrow a variable or field: a view over a temporary array would keep a
/// pointer into an expired compound literal (same diagnostic as the other view emitters).
// @sace-calls walk_fn
// @sace-calls require_view_place
// @sace-calls require_view_place
fn check_view_places(module: &Module) -> Result<(), EmitError> {
    let mut found = Ok(());
    for item in &module.items {
        if let Item::Fn(f) = item {
            walk_fn(f, &mut |node| {
                if let (Ok(()), Node::Expr(Expr::Call { callee, args, .. })) = (&found, node)
                    && callee == "asSlice"
                    && let Some(array) = args.first()
                {
                    found = require_view_place(TARGET, &array.expr);
                }
            });
        }
    }
    found
}

/// Names the heap runtime in [`gate_mir`] denials of `Own<T>` boxes, typed containers and
/// their builtins, and `StrSlice` views (the diagnostic every source emitter shares).
fn heap_note(e: EmitError) -> EmitError {
    let EmitError::Unsupported { target, construct } = e;
    let heap = ["Own<T>", "runtime containers", "runtime builtin", "StrSlice"].iter().any(|k| construct.contains(k));
    let construct = if heap { format!("{construct}: Own boxes, typed containers and StrSlice views need the SAL heap runtime, which C11 does not link") } else { construct };
    EmitError::Unsupported { target, construct }
}

/// Emit `module` as C11 (`emit::emit_c_with_options` / `emit::emit_module` dispatch here).
// @sace-calls check_view_places
// @sace-calls lower_for_emit
// @sace-calls types_in_dependency_order
// @sace-calls gate_mir
// @sace-calls heap_note
// @sace-calls emit_mir
// @sace-calls mir_hash_use
// @sace-calls attach_hash_helpers
pub fn emit_c_from_module(module: &Module, opts: CEmitOptions) -> Result<String, EmitError> {
    check_view_places(module)?;
    // Cyclic by-value types fail closed as `cyclic type`; recursion through `Own<T>` or a
    // container reaches the heap-runtime diagnostic of the gate first.
    let items: Vec<&Item> = module.items.iter().collect();
    let mir = match lower_for_emit(module, TARGET) {
        Ok(mir) => mir,
        Err(e) => return Err(types_in_dependency_order(&items, TARGET).err().unwrap_or(e)),
    };
    gate_mir(&mir, TARGET, &C_FEATURES).map_err(heap_note)?;
    types_in_dependency_order(&items, TARGET)?;
    let code = emit_mir(&mir, opts).map_err(heap_note)?;
    let hash = mir_hash_use(&mir);
    Ok(attach_hash_helpers(TARGET, code, HashUse { mix: hash.mix && !opts.emit_header, ..hash }))
}
