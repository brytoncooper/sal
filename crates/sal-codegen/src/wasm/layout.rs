//! Recursive value-type memory layout computation for nested `Record` and `Choice`
//! declarations in WebAssembly 1.0, with cycle detection and stack-capacity bounds.

use super::encode::STACK_INIT_BYTES;
use super::numeric::{peel_unit_with, scalar_kind_with};
use super::{
    AggKind, ChoiceShape, FieldSlot, MemoryShape, VariantShape, WasmError, WasmType,
};
use sal_core::ast::{ChoiceDecl, Field, RecordDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

pub struct AggLayouts {
    pub shapes: BTreeMap<String, MemoryShape>,
    pub choices: BTreeMap<String, ChoiceShape>,
    pub variants: BTreeMap<String, (String, usize)>,
}

struct FieldsLayout {
    fields: BTreeMap<String, FieldSlot>,
    order: Vec<(String, FieldSlot)>,
    end: u32,
}

struct LayoutState<'a> {
    units: &'a BTreeMap<String, TypeExpr>,
    record_decls: BTreeMap<String, &'a RecordDecl>,
    choice_decls: BTreeMap<String, &'a ChoiceDecl>,
    shapes: BTreeMap<String, MemoryShape>,
    choices: BTreeMap<String, ChoiceShape>,
    variants: BTreeMap<String, (String, usize)>,
    visiting: BTreeSet<String>,
}

fn resolve_wasm_field(
    st: &mut LayoutState<'_>,
    owner: &str,
    field_name: &str,
    ty: &TypeExpr,
) -> Result<(WasmType, u32), WasmError> {
    if let Some(scalar) = scalar_kind_with(ty, st.units) {
        return Ok((WasmType::Scalar(scalar), 8));
    }
    if let TypeExpr::Array { elem, size } = peel_unit_with(ty, st.units) {
        let (elem_ty, elem_len) = resolve_wasm_field(st, owner, field_name, elem)?;
        let total = u32::try_from(*size)
            .ok()
            .and_then(|n| elem_len.checked_mul(n).map(|t| (n, t)))
            .filter(|(_, t)| *t <= STACK_INIT_BYTES as u32);
        let Some((len, total)) = total else {
            return Err(WasmError::Lower {
                function: owner.to_string(),
                message: format!("array field `{owner}.{field_name}` exceeds WebAssembly stack capacity"),
            });
        };
        return Ok((WasmType::Agg(AggKind::Array(Box::new(elem_ty), len)), total.max(8)));
    }
    if let TypeExpr::Named(name) = peel_unit_with(ty, st.units) {
        if st.record_decls.contains_key(name) {
            let len = resolve_wasm_record(st, name)?;
            return Ok((WasmType::Agg(AggKind::Record(name.clone())), len));
        }
        if st.choice_decls.contains_key(name) {
            let len = resolve_wasm_choice(st, name)?;
            return Ok((WasmType::Agg(AggKind::Choice(name.clone())), len));
        }
    }
    Err(WasmError::Lower {
        function: owner.to_string(),
        message: format!("unsupported field `{owner}.{field_name}` of type `{ty}`"),
    })
}

fn layout_wasm_fields(
    st: &mut LayoutState<'_>,
    owner: &str,
    start_offset: u32,
    decls: &[Field],
) -> Result<FieldsLayout, WasmError> {
    let mut fields = BTreeMap::new();
    let mut order = Vec::with_capacity(decls.len());
    let mut offset = start_offset;
    for f in decls {
        let (ty, byte_len) = resolve_wasm_field(st, owner, &f.name, &f.ty)?;
        let next = offset.checked_add(byte_len).ok_or_else(|| WasmError::Lower {
            function: owner.to_string(),
            message: format!("aggregate `{owner}` layout size overflow"),
        })?;
        let slot = FieldSlot { offset, ty };
        fields.insert(f.name.clone(), slot.clone());
        order.push((f.name.clone(), slot));
        offset = next;
    }
    Ok(FieldsLayout { fields, order, end: offset })
}

fn resolve_wasm_record(st: &mut LayoutState<'_>, name: &str) -> Result<u32, WasmError> {
    if let Some(existing) = st.shapes.get(name) {
        return Ok(existing.byte_len);
    }
    if !st.visiting.insert(name.to_string()) {
        return Err(WasmError::Lower {
            function: name.to_string(),
            message: format!("cyclic value type `{name}` has infinite layout size"),
        });
    }
    let Some(&decl) = st.record_decls.get(name) else {
        st.visiting.remove(name);
        return Err(WasmError::Lower {
            function: name.to_string(),
            message: format!("unknown record `{name}`"),
        });
    };
    let laid = layout_wasm_fields(st, name, 0, &decl.fields)?;
    let byte_len = laid.end.max(8);
    st.visiting.remove(name);
    if (STACK_INIT_BYTES as u32) < byte_len {
        return Err(WasmError::Lower {
            function: name.to_string(),
            message: format!("record `{name}` exceeds WebAssembly stack capacity"),
        });
    }
    st.shapes.insert(
        name.to_string(),
        MemoryShape { fields: laid.fields, order: laid.order, byte_len },
    );
    Ok(byte_len)
}

fn resolve_wasm_choice(st: &mut LayoutState<'_>, name: &str) -> Result<u32, WasmError> {
    if let Some(existing) = st.choices.get(name) {
        return Ok(existing.byte_len);
    }
    if !st.visiting.insert(name.to_string()) {
        return Err(WasmError::Lower {
            function: name.to_string(),
            message: format!("cyclic value type `{name}` has infinite layout size"),
        });
    }
    let Some(&decl) = st.choice_decls.get(name) else {
        st.visiting.remove(name);
        return Err(WasmError::Lower {
            function: name.to_string(),
            message: format!("unknown choice `{name}`"),
        });
    };
    let mut variants = Vec::with_capacity(decl.variants.len());
    let mut max_end = 8u32;
    for (tag_idx, v) in decl.variants.iter().enumerate() {
        let laid = layout_wasm_fields(st, &v.name, 8, &v.fields)?;
        max_end = max_end.max(laid.end);
        st.variants.insert(v.name.clone(), (name.to_string(), tag_idx));
        variants.push(VariantShape {
            name: v.name.clone(),
            tag: tag_idx as i64,
            fields: laid.fields,
            order: laid.order,
        });
    }
    st.visiting.remove(name);
    if (STACK_INIT_BYTES as u32) < max_end {
        return Err(WasmError::Lower {
            function: name.to_string(),
            message: format!("choice `{name}` exceeds WebAssembly stack capacity"),
        });
    }
    st.choices
        .insert(name.to_string(), ChoiceShape { variants, byte_len: max_end });
    Ok(max_end)
}

pub fn build_agg_layouts(
    units: &BTreeMap<String, TypeExpr>,
    record_decls: &[&RecordDecl],
    choice_decls: &[&ChoiceDecl],
) -> Result<AggLayouts, WasmError> {
    let mut st = LayoutState {
        units,
        record_decls: record_decls.iter().map(|r| (r.name.clone(), *r)).collect(),
        choice_decls: choice_decls.iter().map(|c| (c.name.clone(), *c)).collect(),
        shapes: BTreeMap::new(),
        choices: BTreeMap::new(),
        variants: BTreeMap::new(),
        visiting: BTreeSet::new(),
    };
    for r in record_decls {
        let _ = resolve_wasm_record(&mut st, &r.name)?;
    }
    for c in choice_decls {
        let _ = resolve_wasm_choice(&mut st, &c.name)?;
    }
    Ok(AggLayouts {
        shapes: st.shapes,
        choices: st.choices,
        variants: st.variants,
    })
}
