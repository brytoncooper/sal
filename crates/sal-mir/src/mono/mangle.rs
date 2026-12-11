//! Deterministic, bijective spelling of concrete types as SAL identifiers.
//!
//! Name characters `[A-Za-z0-9]` are kept; every other character is escaped behind `_`
//! (`_u` for `_`, `_c` for a `::` separator, `_x<6 hex>` for anything else), so a bare `_`
//! is always a control code: `_L` opens and `_R` closes a type-argument list, `_S`
//! separates arguments, `_A<elem>_S<size>_R` spells `Array<elem, size>`. No mangled type
//! contains `__`, which makes the `<choice>__<variant>` suffix unambiguous.

use sal_core::ast::TypeExpr;
use sal_core::checker::SymbolTable;
use std::fmt::Write as _;

/// `ty` with `Int64` / `Float64` spelled as their canonical `Int` / `Float` everywhere.
#[must_use]
// @sace-calls new
pub(crate) fn canon(ty: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::Named(name) => TypeExpr::Named(SymbolTable::canonical_type_name(name).to_string()),
        TypeExpr::Generic { name, args } => {
            TypeExpr::Generic { name: name.clone(), args: args.iter().map(canon).collect() }
        }
        TypeExpr::Array { elem, size } => TypeExpr::Array { elem: Box::new(canon(elem)), size: *size },
    }
}

/// Nesting depth of a type (`Int` is 1, `Box<Int>` is 2).
#[must_use]
pub(crate) fn type_depth(ty: &TypeExpr) -> usize {
    match ty {
        TypeExpr::Named(_) => 1,
        TypeExpr::Generic { args, .. } => 1 + args.iter().map(type_depth).max().unwrap_or(0),
        TypeExpr::Array { elem, .. } => 1 + type_depth(elem),
    }
}

fn push_name(out: &mut String, name: &str) {
    for (i, segment) in name.split("::").enumerate() {
        if i > 0 {
            out.push_str("_c");
        }
        for ch in segment.chars() {
            match ch {
                'a'..='z' | 'A'..='Z' | '0'..='9' => out.push(ch),
                '_' => out.push_str("_u"),
                other => {
                    let _ = write!(out, "_x{:06x}", u32::from(other));
                }
            }
        }
    }
}

// @sace-calls push_name
fn push_type(out: &mut String, ty: &TypeExpr) {
    match ty {
        TypeExpr::Named(name) => push_name(out, name),
        TypeExpr::Generic { name, args } => {
            push_name(out, name);
            out.push_str("_L");
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str("_S");
                }
                push_type(out, arg);
            }
            out.push_str("_R");
        }
        TypeExpr::Array { elem, size } => {
            out.push_str("_A");
            push_type(out, elem);
            let _ = write!(out, "_S{size}_R");
        }
    }
}

/// The identifier spelling of a concrete type.
#[must_use]
// @sace-calls new
// @sace-calls push_type
pub(crate) fn mangle_type(ty: &TypeExpr) -> String {
    let mut out = String::new();
    push_type(&mut out, ty);
    out
}

/// `__sal_m_<item>_L<args>_R`: one specialization of a generic declaration.
#[must_use]
// @sace-calls mangle_type
pub(crate) fn instance_name(item: &str, args: &[TypeExpr]) -> String {
    let ty = TypeExpr::Generic { name: item.to_string(), args: args.to_vec() };
    format!("__sal_m_{}", mangle_type(&ty))
}

/// `__sal_opt_<T>`: the synthesized choice for `Option<T>`.
#[must_use]
// @sace-calls mangle_type
pub(crate) fn option_name(payload: &TypeExpr) -> String {
    format!("__sal_opt_{}", mangle_type(payload))
}

/// `__sal_res_<T>_S<E>`: the synthesized choice for `Result<T, E>`.
#[must_use]
// @sace-calls mangle_type
pub(crate) fn result_name(ok: &TypeExpr, err: &TypeExpr) -> String {
    format!("__sal_res_{}_S{}", mangle_type(ok), mangle_type(err))
}

/// `<choice>__<variant>`: a variant of a synthesized choice (globally unique).
#[must_use]
// @sace-calls push_name
pub(crate) fn variant_name(choice: &str, variant: &str) -> String {
    let short = variant.rsplit("::").next().unwrap_or(variant);
    let mut out = format!("{choice}__");
    push_name(&mut out, short);
    out
}

/// `__sal_<kind>_<T>`: a synthesized structural helper.
#[must_use]
// @sace-calls mangle_type
pub(crate) fn helper_name(kind: &str, ty: &TypeExpr) -> String {
    format!("__sal_{kind}_{}", mangle_type(ty))
}
