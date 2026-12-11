//! Cycle-safe recursive 8-byte-aligned AST layouts for nested `Record` and `Choice`
//! aggregates, used by `SAL-MIR` lowering to number choice variants (tags) and to reject
//! cyclic or oversized value aggregates before `SAL-MIR` recomputes array-aware offsets.

use super::{JitError, unwrap_unit_type};
use sal_core::ast::{ChoiceDecl, RecordDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

/// Byte offset of one record field.
#[derive(Debug, Clone)]
pub struct RecordFieldLayout {
    pub offset: i32,
}

/// Field offsets and total size of a record.
#[derive(Debug, Clone)]
pub struct RecordLayout {
    pub field_offsets: BTreeMap<String, RecordFieldLayout>,
    pub size_bytes: u32,
}

/// Byte offset of one variant payload field (after the `i64` tag).
#[derive(Debug, Clone)]
pub struct VariantFieldLayout {
    pub name: String,
    pub offset: i32,
}

/// One choice variant with its tag.
#[derive(Debug, Clone)]
pub struct VariantLayout {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<VariantFieldLayout>,
}

/// Variants and total size of a choice.
#[derive(Debug, Clone)]
pub struct ChoiceLayout {
    pub variants: Vec<VariantLayout>,
    pub size_bytes: u32,
}

const MAX_AGG_BYTES: u32 = 16 * 1024 * 1024;

/// `(records, choices, variant -> (choice, tag))`, as built by [`build_aggregate_layouts`].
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

/// Memoizing, cycle-detecting builder state for [`build_aggregate_layouts`].
struct LayoutBuilder<'a> {
    units: &'a BTreeMap<String, TypeExpr>,
    record_decls: &'a BTreeMap<String, RecordDecl>,
    choice_decls: &'a BTreeMap<String, ChoiceDecl>,
    records: BTreeMap<String, RecordLayout>,
    choices: BTreeMap<String, ChoiceLayout>,
    visiting: BTreeSet<(bool, String)>,
}

// @sace-calls unwrap_unit_type
// @sace-calls resolve_record
// @sace-calls resolve_choice
/// Inline byte size of a value of `ty` (8 for scalars, arrays inline).
fn field_size(st: &mut LayoutBuilder<'_>, ty: &TypeExpr) -> Result<u32, JitError> {
    match unwrap_unit_type(ty, st.units) {
        TypeExpr::Array { elem, size } => {
            let stride = align8(field_size(st, elem)?, "Array")?;
            u32::try_from(*size)
                .ok()
                .and_then(|n| stride.checked_mul(n))
                .filter(|total| *total <= MAX_AGG_BYTES)
                .map(|total| total.max(8))
                .ok_or_else(|| JitError::Lower {
                    function: "<module>".to_string(),
                    message: format!("array type `{ty}` exceeds maximum layout size ({MAX_AGG_BYTES} bytes)"),
                })
        }
        TypeExpr::Named(n) if st.record_decls.contains_key(n) => resolve_record(st, n),
        TypeExpr::Named(n) if st.choice_decls.contains_key(n) => resolve_choice(st, n),
        _ => Ok(8),
    }
}

// @sace-calls field_size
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
        let size = field_size(st, &field.ty)?;
        let offset = offset_i32(cursor, name)?;
        field_offsets.insert(field.name.clone(), RecordFieldLayout { offset });
        cursor = checked_advance(cursor, size, name)?;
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

// @sace-calls field_size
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
            let size = field_size(st, &field.ty)?;
            let offset = offset_i32(cursor, name)?;
            fields.push(VariantFieldLayout { name: field.name.clone(), offset });
            cursor = checked_advance(cursor, size, name)?;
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

// @sace-calls resolve_record
// @sace-calls resolve_choice
/// Lay out every record and choice; returns `(records, choices, variant -> (choice, index))`.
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
    let mut variants = BTreeMap::new();
    for (choice_name, layout) in &builder.choices {
        for (idx, v) in layout.variants.iter().enumerate() {
            variants.insert(v.name.clone(), (choice_name.clone(), idx));
        }
    }
    Ok((builder.records, builder.choices, variants))
}

#[cfg(test)]
mod tests {
    use super::build_aggregate_layouts;
    use sal_core::ast::Item;
    use sal_core::parse_module;
    use std::collections::BTreeMap;

    // @sace-calls build_aggregate_layouts
    #[test]
    fn layouts_number_variants_inline_arrays_and_reject_cycles() -> Result<(), String> {
        let src = "record P\n  x: Int\n  xs: Array<Int, 3>\n  y: Int\nend\nchoice S\n  Dot\n  Box(p: P, k: Int)\nend\nfunction f() returns Int do return 0 end\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        let (mut records, mut choices) = (BTreeMap::new(), BTreeMap::new());
        for item in &module.items {
            match item {
                Item::Record(r) => drop(records.insert(r.name.clone(), r.clone())),
                Item::Choice(c) => drop(choices.insert(c.name.clone(), c.clone())),
                _ => {}
            }
        }
        let (rl, cl, variants) = build_aggregate_layouts(&BTreeMap::new(), &records, &choices).map_err(|e| e.to_string())?;
        let p = rl.get("P").ok_or("missing P")?;
        assert_eq!(p.size_bytes, 40);
        assert_eq!(p.field_offsets.get("y").map(|f| f.offset), Some(32));
        let s = cl.get("S").ok_or("missing S")?;
        assert_eq!(s.size_bytes, 56);
        assert_eq!(s.variants.iter().map(|v| (v.name.as_str(), v.tag)).collect::<Vec<_>>(), [("Dot", 0), ("Box", 1)]);
        assert_eq!(variants.get("Box"), Some(&("S".to_string(), 1)));
        let cyclic = parse_module("record R\n  next: R\nend\n").map_err(|e| e.to_string())?;
        let Some(Item::Record(r)) = cyclic.items.first() else { return Err("expected a record".to_string()) };
        let decls = BTreeMap::from([(r.name.clone(), r.clone())]);
        assert!(build_aggregate_layouts(&BTreeMap::new(), &decls, &BTreeMap::new()).is_err());
        Ok(())
    }
}
