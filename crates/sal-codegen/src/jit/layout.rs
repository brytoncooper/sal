//! Cycle-safe recursive 8-byte-aligned layouts for nested `Record` and `Choice` aggregates.

use super::choice::{ChoiceLayout, VariantFieldLayout, VariantLayout};
use super::lower::{RecordFieldLayout, RecordLayout};
use super::{JitError, JitType, scalar_of_type_expr, unwrap_unit_type};
use sal_core::ast::{ChoiceDecl, RecordDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

const MAX_AGG_BYTES: u32 = 16 * 1024 * 1024;

pub type AggregateLayouts = (
    BTreeMap<String, RecordLayout>,
    BTreeMap<String, ChoiceLayout>,
    BTreeMap<String, (String, usize)>,
);

fn align8(size: u32, owner: &str) -> Result<u32, JitError> {
    size.checked_add(7)
        .map(|n| n & !7)
        .ok_or_else(|| JitError::Lower {
            function: "<module>".to_string(),
            message: format!("aggregate layout size overflow in `{owner}`"),
        })
}

fn checked_advance(cursor: u32, size: u32, owner: &str) -> Result<u32, JitError> {
    let aligned = align8(size, owner)?;
    let next = cursor.checked_add(aligned).ok_or_else(|| JitError::Lower {
        function: "<module>".to_string(),
        message: format!("aggregate layout size overflow in `{owner}`"),
    })?;
    if next > MAX_AGG_BYTES {
        return Err(JitError::Lower {
            function: "<module>".to_string(),
            message: format!(
                "aggregate `{owner}` exceeds maximum layout size ({MAX_AGG_BYTES} bytes)"
            ),
        });
    }
    Ok(next)
}

fn offset_i32(cursor: u32, owner: &str) -> Result<i32, JitError> {
    i32::try_from(cursor).map_err(|_| JitError::Lower {
        function: "<module>".to_string(),
        message: format!("aggregate `{owner}` offset exceeds i32::MAX"),
    })
}

struct LayoutBuilder<'a> {
    units: &'a BTreeMap<String, TypeExpr>,
    record_decls: &'a BTreeMap<String, RecordDecl>,
    choice_decls: &'a BTreeMap<String, ChoiceDecl>,
    records: BTreeMap<String, RecordLayout>,
    choices: BTreeMap<String, ChoiceLayout>,
    visiting: BTreeSet<(bool, String)>,
}

fn field_kind_and_size(
    st: &mut LayoutBuilder<'_>,
    ty: &TypeExpr,
) -> Result<(JitType, u32), JitError> {
    match unwrap_unit_type(ty, st.units) {
        TypeExpr::Array { elem, size } => {
            let (kind, elem_size) = field_kind_and_size(st, elem)?;
            let stride = align8(elem_size, "Array")?;
            let len = u32::try_from(*size).ok();
            let total = len
                .and_then(|n| stride.checked_mul(n))
                .filter(|total| *total <= MAX_AGG_BYTES)
                .ok_or_else(|| JitError::Lower {
                    function: "<module>".to_string(),
                    message: format!("array type `{ty}` exceeds maximum layout size ({MAX_AGG_BYTES} bytes)"),
                })?;
            Ok((JitType::Array(Box::new(kind), len.unwrap_or(0)), total.max(8)))
        }
        TypeExpr::Named(n) if st.record_decls.contains_key(n) => {
            let size = resolve_record(st, n)?;
            Ok((JitType::Record(n.clone()), size))
        }
        TypeExpr::Named(n) if st.choice_decls.contains_key(n) => {
            let size = resolve_choice(st, n)?;
            Ok((JitType::Choice(n.clone()), size))
        }
        other => Ok((JitType::Scalar(scalar_of_type_expr(other, st.units)), 8)),
    }
}

fn resolve_record(st: &mut LayoutBuilder<'_>, name: &str) -> Result<u32, JitError> {
    if let Some(existing) = st.records.get(name) {
        return Ok(existing.size_bytes);
    }
    let key = (false, name.to_string());
    if !st.visiting.insert(key.clone()) {
        return Err(JitError::Lower {
            function: "<module>".to_string(),
            message: format!("cyclic value aggregate layout involving record `{name}`"),
        });
    }
    let Some(decl) = st.record_decls.get(name) else {
        st.visiting.remove(&key);
        return Err(JitError::Lower {
            function: "<module>".to_string(),
            message: format!("unknown record `{name}`"),
        });
    };
    let mut cursor = 0u32;
    let mut field_offsets = BTreeMap::new();
    for field in &decl.fields {
        let (kind, field_size) = field_kind_and_size(st, &field.ty)?;
        let offset = offset_i32(cursor, name)?;
        field_offsets.insert(field.name.clone(), RecordFieldLayout { offset, kind });
        cursor = checked_advance(cursor, field_size, name)?;
    }
    let size_bytes = cursor.max(8);
    st.visiting.remove(&key);
    st.records.insert(
        name.to_string(),
        RecordLayout {
            field_offsets,
            size_bytes,
        },
    );
    Ok(size_bytes)
}

fn resolve_choice(st: &mut LayoutBuilder<'_>, name: &str) -> Result<u32, JitError> {
    if let Some(existing) = st.choices.get(name) {
        return Ok(existing.size_bytes);
    }
    let key = (true, name.to_string());
    if !st.visiting.insert(key.clone()) {
        return Err(JitError::Lower {
            function: "<module>".to_string(),
            message: format!("cyclic value aggregate layout involving choice `{name}`"),
        });
    }
    let Some(decl) = st.choice_decls.get(name) else {
        st.visiting.remove(&key);
        return Err(JitError::Lower {
            function: "<module>".to_string(),
            message: format!("unknown choice `{name}`"),
        });
    };
    let mut variants = Vec::with_capacity(decl.variants.len());
    let mut max_size = 8u32;
    for (tag_idx, variant) in decl.variants.iter().enumerate() {
        let mut cursor = 8u32;
        let mut fields = Vec::with_capacity(variant.fields.len());
        for field in &variant.fields {
            let (kind, field_size) = field_kind_and_size(st, &field.ty)?;
            let offset = offset_i32(cursor, name)?;
            fields.push(VariantFieldLayout {
                name: field.name.clone(),
                offset,
                kind,
            });
            cursor = checked_advance(cursor, field_size, name)?;
        }
        max_size = max_size.max(cursor);
        variants.push(VariantLayout {
            name: variant.name.clone(),
            tag: tag_idx as i64,
            fields,
        });
    }
    let size_bytes = max_size.max(8);
    st.visiting.remove(&key);
    st.choices.insert(
        name.to_string(),
        ChoiceLayout {
            variants,
            size_bytes,
        },
    );
    Ok(size_bytes)
}

// @sace-calls slice_layout
pub fn build_aggregate_layouts(
    units: &BTreeMap<String, TypeExpr>,
    record_decls: &BTreeMap<String, RecordDecl>,
    choice_decls: &BTreeMap<String, ChoiceDecl>,
) -> Result<AggregateLayouts, JitError> {
    let mut builder = LayoutBuilder {
        units,
        record_decls,
        choice_decls,
        records: BTreeMap::new(),
        choices: BTreeMap::new(),
        visiting: BTreeSet::new(),
    };
    for name in record_decls.keys() {
        let _ = resolve_record(&mut builder, name)?;
    }
    for name in choice_decls.keys() {
        let _ = resolve_choice(&mut builder, name)?;
    }
    builder.records.insert(super::slices::SLICE_RECORD.to_string(), super::slices::slice_layout());
    let mut variants = BTreeMap::new();
    for (choice_name, layout) in &builder.choices {
        for (idx, v) in layout.variants.iter().enumerate() {
            variants.insert(v.name.clone(), (choice_name.clone(), idx));
        }
    }
    Ok((builder.records, builder.choices, variants))
}

/// Byte size of a value of `ty` inside an aggregate slot: 8 for scalars, the laid-out size
/// for records and choices, and `len * size(elem)` for fixed-size arrays (all multiples of 8).
pub(crate) fn jit_type_size(
    ty: &JitType,
    records: &BTreeMap<String, RecordLayout>,
    choices: &BTreeMap<String, ChoiceLayout>,
) -> u32 {
    match ty {
        JitType::Scalar(_) => 8,
        JitType::Record(name) => records.get(name).map_or(8, |l| l.size_bytes),
        JitType::Choice(name) => choices.get(name).map_or(8, |l| l.size_bytes),
        JitType::Array(elem, len) => jit_type_size(elem, records, choices).saturating_mul(*len).max(8),
    }
}
