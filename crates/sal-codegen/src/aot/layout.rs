//! Recursive inline layout calculation for nested AOT `Record` and `Choice` aggregates.

use super::AotError;
use crate::jit::{ClifScalar, scalar_of_type_expr, unwrap_unit_type};
use sal_core::ast::{ChoiceDecl, RecordDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AotTypeKind {
    Scalar(ClifScalar),
    Record(String),
    Choice(String),
}

#[derive(Debug, Clone)]
pub struct AotFieldMeta {
    pub name: String,
    pub offset: i32,
    pub kind: AotTypeKind,
}

#[derive(Debug, Clone)]
pub struct AotRecordMeta {
    pub decl: RecordDecl,
    pub fields: Vec<AotFieldMeta>,
    pub field_index: BTreeMap<String, usize>,
    pub byte_size: u32,
}

impl AotRecordMeta {
    pub fn field(&self, name: &str) -> Option<&AotFieldMeta> {
        let &idx = self.field_index.get(name)?;
        self.fields.get(idx)
    }
}

#[derive(Debug, Clone)]
pub struct AotVariantMeta {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<AotFieldMeta>,
}

#[derive(Debug, Clone)]
pub struct AotChoiceMeta {
    pub decl: ChoiceDecl,
    pub variants: Vec<AotVariantMeta>,
    pub size_bytes: u32,
}

pub struct AggregateLayouts {
    pub records: BTreeMap<String, AotRecordMeta>,
    pub choices: BTreeMap<String, AotChoiceMeta>,
    pub variants: BTreeMap<String, (String, usize)>,
}

pub fn classify_aot_type(
    ty: &TypeExpr,
    units: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, AotRecordMeta>,
    choices: &BTreeMap<String, AotChoiceMeta>,
) -> AotTypeKind {
    match unwrap_unit_type(ty, units) {
        TypeExpr::Named(n) if records.contains_key(n) => AotTypeKind::Record(n.clone()),
        TypeExpr::Named(n) if choices.contains_key(n) => AotTypeKind::Choice(n.clone()),
        other => AotTypeKind::Scalar(scalar_of_type_expr(other, units)),
    }
}

struct LayoutBuilder<'a> {
    units: &'a BTreeMap<String, TypeExpr>,
    rec_decls: BTreeMap<&'a str, &'a RecordDecl>,
    choice_decls: BTreeMap<&'a str, &'a ChoiceDecl>,
    records: BTreeMap<String, AotRecordMeta>,
    choices: BTreeMap<String, AotChoiceMeta>,
    variants: BTreeMap<String, (String, usize)>,
    visiting: BTreeSet<String>,
}

fn layout_kind_of(b: &LayoutBuilder<'_>, ty: &TypeExpr) -> AotTypeKind {
    match unwrap_unit_type(ty, b.units) {
        TypeExpr::Named(n) if b.rec_decls.contains_key(n.as_str()) => {
            AotTypeKind::Record(n.clone())
        }
        TypeExpr::Named(n) if b.choice_decls.contains_key(n.as_str()) => {
            AotTypeKind::Choice(n.clone())
        }
        other => AotTypeKind::Scalar(scalar_of_type_expr(other, b.units)),
    }
}

fn ensure_kind_size(b: &mut LayoutBuilder<'_>, kind: &AotTypeKind) -> Result<u32, AotError> {
    match kind {
        AotTypeKind::Scalar(_) => Ok(8),
        AotTypeKind::Record(name) => ensure_record_layout(b, name),
        AotTypeKind::Choice(name) => ensure_choice_layout(b, name),
    }
}

fn ensure_record_layout(b: &mut LayoutBuilder<'_>, name: &str) -> Result<u32, AotError> {
    if let Some(meta) = b.records.get(name) {
        return Ok(meta.byte_size);
    }
    let Some(&decl) = b.rec_decls.get(name) else {
        return Err(AotError::Lower {
            function: name.to_string(),
            message: format!("unknown record `{name}` during layout"),
        });
    };
    let key = format!("r:{name}");
    if !b.visiting.insert(key.clone()) {
        return Err(AotError::Lower {
            function: name.to_string(),
            message: format!("cyclic value-type record layout involving `{name}`"),
        });
    }
    let mut fields = Vec::with_capacity(decl.fields.len());
    let mut field_index = BTreeMap::new();
    let mut cur_off = 0u32;
    for (idx, field) in decl.fields.iter().enumerate() {
        let kind = layout_kind_of(b, &field.ty);
        let fsize = ensure_kind_size(b, &kind)?;
        let offset = i32::try_from(cur_off).map_err(|_| AotError::Lower {
            function: name.to_string(),
            message: format!("record `{name}` field `{}` offset overflow", field.name),
        })?;
        cur_off = cur_off.checked_add(fsize).ok_or_else(|| AotError::Lower {
            function: name.to_string(),
            message: format!("record `{name}` size overflow"),
        })?;
        field_index.insert(field.name.clone(), idx);
        fields.push(AotFieldMeta {
            name: field.name.clone(),
            offset,
            kind,
        });
    }
    b.visiting.remove(&key);
    let byte_size = cur_off.max(8);
    b.records.insert(
        name.to_string(),
        AotRecordMeta {
            decl: decl.clone(),
            fields,
            field_index,
            byte_size,
        },
    );
    Ok(byte_size)
}

fn ensure_choice_layout(b: &mut LayoutBuilder<'_>, name: &str) -> Result<u32, AotError> {
    if let Some(meta) = b.choices.get(name) {
        return Ok(meta.size_bytes);
    }
    let Some(&decl) = b.choice_decls.get(name) else {
        return Err(AotError::Lower {
            function: name.to_string(),
            message: format!("unknown choice `{name}` during layout"),
        });
    };
    let all_scalar = decl.variants.iter().all(|v| {
        v.fields
            .iter()
            .all(|f| matches!(layout_kind_of(b, &f.ty), AotTypeKind::Scalar(_)))
    });
    if all_scalar {
        let flat = crate::jit::ChoiceLayout::from_decl(decl, b.units);
        let variants = flat
            .variants
            .into_iter()
            .enumerate()
            .map(|(tag_idx, v)| {
                b.variants
                    .insert(v.name.clone(), (name.to_string(), tag_idx));
                let fields = v
                    .fields
                    .into_iter()
                    .map(|f| AotFieldMeta {
                        name: f.name,
                        offset: f.offset,
                        kind: AotTypeKind::Scalar(f.scalar),
                    })
                    .collect();
                AotVariantMeta {
                    name: v.name,
                    tag: v.tag,
                    fields,
                }
            })
            .collect();
        let size_bytes = flat.size_bytes;
        b.choices.insert(
            name.to_string(),
            AotChoiceMeta {
                decl: decl.clone(),
                variants,
                size_bytes,
            },
        );
        return Ok(size_bytes);
    }
    let key = format!("c:{name}");
    if !b.visiting.insert(key.clone()) {
        return Err(AotError::Lower {
            function: name.to_string(),
            message: format!("cyclic value-type choice layout involving `{name}`"),
        });
    }
    let mut variants = Vec::with_capacity(decl.variants.len());
    let mut max_size = 8u32;
    for (tag_idx, variant) in decl.variants.iter().enumerate() {
        let mut cur_off = 8u32;
        let mut vfields = Vec::with_capacity(variant.fields.len());
        for field in &variant.fields {
            let kind = layout_kind_of(b, &field.ty);
            let fsize = ensure_kind_size(b, &kind)?;
            let offset = i32::try_from(cur_off).map_err(|_| AotError::Lower {
                function: name.to_string(),
                message: format!("variant `{}.{}` offset overflow", variant.name, field.name),
            })?;
            cur_off = cur_off.checked_add(fsize).ok_or_else(|| AotError::Lower {
                function: name.to_string(),
                message: format!("choice `{name}` size overflow"),
            })?;
            vfields.push(AotFieldMeta {
                name: field.name.clone(),
                offset,
                kind,
            });
        }
        max_size = max_size.max(cur_off);
        b.variants
            .insert(variant.name.clone(), (name.to_string(), tag_idx));
        variants.push(AotVariantMeta {
            name: variant.name.clone(),
            tag: tag_idx as i64,
            fields: vfields,
        });
    }
    b.visiting.remove(&key);
    b.choices.insert(
        name.to_string(),
        AotChoiceMeta {
            decl: decl.clone(),
            variants,
            size_bytes: max_size,
        },
    );
    Ok(max_size)
}

pub fn build_aggregate_layouts(
    record_decls: &[&RecordDecl],
    choice_decls: &[&ChoiceDecl],
    units: &BTreeMap<String, TypeExpr>,
) -> Result<AggregateLayouts, AotError> {
    let mut rec_decls = BTreeMap::new();
    for &r in record_decls {
        rec_decls.insert(r.name.as_str(), r);
    }
    let mut choice_decls_map = BTreeMap::new();
    for &c in choice_decls {
        choice_decls_map.insert(c.name.as_str(), c);
    }
    let mut builder = LayoutBuilder {
        units,
        rec_decls,
        choice_decls: choice_decls_map,
        records: BTreeMap::new(),
        choices: BTreeMap::new(),
        variants: BTreeMap::new(),
        visiting: BTreeSet::new(),
    };
    for &r in record_decls {
        let _ = ensure_record_layout(&mut builder, &r.name)?;
    }
    for &c in choice_decls {
        let _ = ensure_choice_layout(&mut builder, &c.name)?;
    }
    Ok(AggregateLayouts {
        records: builder.records,
        choices: builder.choices,
        variants: builder.variants,
    })
}
