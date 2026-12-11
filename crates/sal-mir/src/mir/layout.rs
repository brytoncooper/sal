//! Array-aware slot-based aggregate layout for `SAL-MIR`: the single layout authority.
//!
//! Records lay their fields out in declaration order and choices put an `i64` tag at offset 0
//! with each variant's payload after it: every scalar takes one [`SLOT_BYTES`] slot and nested
//! aggregates are stored inline. Fixed `Array<T, N>` values are stored inline as `N`
//! consecutive element slots, so arrays nest inside records, choices and other arrays.
//! `Slice` / `StrSlice` views take three slots. Choice variant tags are numbered here in
//! declaration order, and value cycles (including through arrays) and aggregates larger than
//! [`MAX_AGG_BYTES`] are rejected.

use super::ty::VIEW_BYTES;
use super::{MirChoice, MirError, MirModule, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Bytes of one scalar / pointer / tag slot; every size and offset is a multiple of it. Views
/// still use the fixed three-slot `VIEW_BYTES`, so per-target slot sizing must adjust both.
const SLOT_BYTES: u32 = 8;

/// Largest aggregate the native backends lay out (matches the Cranelift limit).
const MAX_AGG_BYTES: u32 = 16 * 1024 * 1024;

/// Aggregate identity: `(is_choice, name)`.
type AggKey = (bool, String);

/// Variant name -> `(owning choice, tag index)`, as numbered by [`layout_module`].
pub(super) type VariantIndex = BTreeMap<String, (String, usize)>;

struct Sizer<'m> {
    module: &'m MirModule,
    sizes: BTreeMap<AggKey, u32>,
    visiting: BTreeSet<AggKey>,
}

fn too_big(owner: &str) -> MirError {
    MirError::Layout(format!("aggregate `{owner}` exceeds maximum layout size ({MAX_AGG_BYTES} bytes)"))
}

// @sace-calls too_big
/// Advance `cursor` past one inline value of `size` bytes, rounded up to whole slots.
fn advance(cursor: u32, size: u32, owner: &str) -> Result<u32, MirError> {
    let padded = size.checked_add(SLOT_BYTES - 1).ok_or_else(|| too_big(owner))? & !(SLOT_BYTES - 1);
    let next = cursor.checked_add(padded).ok_or_else(|| too_big(owner))?;
    if next > MAX_AGG_BYTES {
        return Err(too_big(owner));
    }
    Ok(next)
}

impl Sizer<'_> {
    // @sace-calls aggregate
    // @sace-calls advance
    // @sace-calls too_big
    /// Inline byte size of one value of `ty`.
    fn size(&mut self, ty: &MirType, owner: &str) -> Result<u32, MirError> {
        match ty {
            MirType::Record(n) => self.aggregate((false, n.clone())),
            MirType::Choice(n) => self.aggregate((true, n.clone())),
            MirType::Array(elem, len) => {
                let stride = advance(0, self.size(elem, owner)?, owner)?;
                let len = u32::try_from(*len).map_err(|_| too_big(owner))?;
                let total = stride.checked_mul(len).filter(|t| *t <= MAX_AGG_BYTES).ok_or_else(|| too_big(owner))?;
                Ok(total.max(SLOT_BYTES))
            }
            MirType::Slice(_) | MirType::StrSlice => Ok(VIEW_BYTES),
            _ => Ok(SLOT_BYTES),
        }
    }

    // @sace-calls advance
    fn aggregate(&mut self, key: AggKey) -> Result<u32, MirError> {
        if let Some(size) = self.sizes.get(&key) {
            return Ok(*size);
        }
        if !self.visiting.insert(key.clone()) {
            return Err(MirError::Layout(format!("cyclic value aggregate layout involving `{}`", key.1)));
        }
        let module = self.module;
        let size = if key.0 {
            let mut max = SLOT_BYTES;
            for v in module.choices.get(&key.1).into_iter().flat_map(|c| &c.variants) {
                let mut cursor = SLOT_BYTES;
                for f in &v.fields {
                    cursor = advance(cursor, self.size(&f.ty, &key.1)?, &key.1)?;
                }
                max = max.max(cursor);
            }
            max
        } else {
            let mut cursor = 0u32;
            for f in module.records.get(&key.1).into_iter().flat_map(|r| &r.fields) {
                cursor = advance(cursor, self.size(&f.ty, &key.1)?, &key.1)?;
            }
            cursor.max(SLOT_BYTES)
        };
        self.visiting.remove(&key);
        self.sizes.insert(key, size);
        Ok(size)
    }
}

/// Number every choice's variant tags in declaration order (`0, 1, ...`) and index variants
/// by name. Choices are visited in name order, so on a variant-name collision the
/// alphabetically last choice wins, deterministically.
fn number_variants(choices: &mut BTreeMap<String, MirChoice>) -> Result<VariantIndex, MirError> {
    let mut index = VariantIndex::new();
    for (name, choice) in choices {
        for (idx, v) in choice.variants.iter_mut().enumerate() {
            v.tag = i64::try_from(idx).map_err(|_| MirError::Layout(format!("too many variants in `{name}`")))?;
            index.insert(v.name.clone(), (name.clone(), idx));
        }
    }
    Ok(index)
}

/// Recompute every record / choice field offset and size of `module` with inline arrays.
// @sace-calls size
// @sace-calls aggregate
fn relayout(module: &mut MirModule) -> Result<(), MirError> {
    let snapshot = module.clone();
    let mut sizer = Sizer { module: &snapshot, sizes: BTreeMap::new(), visiting: BTreeSet::new() };
    for (name, rec) in &mut module.records {
        let mut cursor = 0u32;
        for f in &mut rec.fields {
            f.offset = cursor;
            cursor = advance(cursor, sizer.size(&f.ty, name)?, name)?;
        }
        rec.size = sizer.aggregate((false, name.clone()))?;
    }
    for (name, choice) in &mut module.choices {
        for v in &mut choice.variants {
            let mut cursor = SLOT_BYTES;
            for f in &mut v.fields {
                f.offset = cursor;
                cursor = advance(cursor, sizer.size(&f.ty, name)?, name)?;
            }
        }
        choice.size = sizer.aggregate((true, name.clone()))?;
    }
    Ok(())
}

// @sace-calls number_variants
// @sace-calls relayout
/// Number choice variant tags, then lay out every record and choice of `module` (field
/// offsets and sizes). Returns the variant-name index used by `SAL-MIR` lowering.
///
/// # Errors
/// Returns [`MirError::Layout`] for cyclic or oversized aggregates.
pub(super) fn layout_module(module: &mut MirModule) -> Result<VariantIndex, MirError> {
    let index = number_variants(&mut module.choices)?;
    relayout(module)?;
    Ok(index)
}

// @sace-calls size
// @sace-calls checked_type_size
/// Overflow-checked inline byte size of one value of `ty`, enforcing [`MAX_AGG_BYTES`] through
/// nested arrays, records and choices. An `Own<T>` box is one slot inline, but its pointee `T`
/// must fit the same bound, so `Own<Array<T, N>>` cannot smuggle an oversized array either.
///
/// # Errors
/// Returns [`MirError::Layout`] for oversized (or cyclic) types.
pub fn checked_type_size(module: &MirModule, ty: &MirType, owner: &str) -> Result<u32, MirError> {
    if let MirType::Own(inner) = ty {
        checked_type_size(module, inner, owner)?;
        return Ok(SLOT_BYTES);
    }
    let mut sizer = Sizer { module, sizes: BTreeMap::new(), visiting: BTreeSet::new() };
    sizer.size(ty, owner)
}

#[cfg(test)]
mod tests {
    use super::{checked_type_size, layout_module};
    use crate::mir::{
        MirChoice, MirError, MirExpr, MirExprKind, MirField, MirModule, MirStmt, MirType, MirVariant, lower_module_to_mir, verify_mir,
    };
    use sal_core::numeric::IntWidth;
    use sal_core::parse_module;

    fn choice(name: &str, variants: &[(&str, &[MirType])]) -> MirChoice {
        let variants = variants
            .iter()
            .map(|(v, tys)| MirVariant {
                name: (*v).to_string(),
                tag: -1,
                fields: tys.iter().enumerate().map(|(i, ty)| MirField { name: format!("f{i}"), ty: ty.clone(), offset: 0 }).collect(),
            })
            .collect();
        MirChoice { name: name.to_string(), variants, size: 0 }
    }

    // @sace-calls lower_module_to_mir
    #[test]
    fn layouts_number_variants_inline_arrays_and_reject_cycles() -> Result<(), String> {
        let src = "record P\n  x: Int\n  xs: Array<Int, 3>\n  y: Int\nend\nchoice S\n  Dot\n  Box(p: P, k: Int)\nend\nfunction f() returns Int do return 0 end\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        let p = mir.records.get("P").ok_or("missing P")?;
        assert_eq!(p.size, 40);
        assert_eq!(p.fields.iter().find(|f| f.name == "y").map(|f| f.offset), Some(32));
        let s = mir.choices.get("S").ok_or("missing S")?;
        assert_eq!(s.size, 56);
        assert_eq!(s.variants.iter().map(|v| (v.name.as_str(), v.tag)).collect::<Vec<_>>(), [("Dot", 0), ("Box", 1)]);
        assert_eq!(s.variants.get(1).map(|v| v.fields.iter().map(|f| f.offset).collect::<Vec<_>>()), Some(vec![8, 48]));
        let cyclic = parse_module("record R\n  next: R\nend\n").map_err(|e| e.to_string())?;
        assert!(matches!(lower_module_to_mir(&cyclic, None), Err(MirError::Layout(_))));
        Ok(())
    }

    // @sace-calls layout_module
    // @sace-calls choice
    #[test]
    fn variant_index_is_declaration_ordered_and_cycles_through_choices_fail() -> Result<(), String> {
        let mut module = MirModule::default();
        let s = choice("S", &[("Dot", &[]), ("Box", &[MirType::Array(Box::new(MirType::Float64), 2)])]);
        module.choices.insert("S".to_string(), s);
        let alone = layout_module(&mut module.clone()).map_err(|e| e.to_string())?;
        assert_eq!(alone.get("Box"), Some(&("S".to_string(), 1)));
        module.choices.insert("T".to_string(), choice("T", &[("Box", &[]), ("Pair", &[MirType::Choice("S".to_string())])]));
        let index = layout_module(&mut module).map_err(|e| e.to_string())?;
        assert_eq!(index.get("Dot"), Some(&("S".to_string(), 0)));
        assert_eq!(index.get("Box"), Some(&("T".to_string(), 0)), "the name-order-last choice wins a collision");
        assert_eq!(index.get("Pair"), Some(&("T".to_string(), 1)));
        assert_eq!(module.choices.get("S").map(|c| c.size), Some(24));
        assert_eq!(module.choices.get("T").map(|c| (c.size, c.variants.iter().map(|v| v.tag).collect::<Vec<_>>())), Some((32, vec![0, 1])));
        let mut cyclic = MirModule::default();
        cyclic.choices.insert("Tree".to_string(), choice("Tree", &[("Leaf", &[]), ("Branch", &[MirType::Choice("Tree".to_string())])]));
        assert!(matches!(layout_module(&mut cyclic), Err(MirError::Layout(_))));
        let mut huge = MirModule::default();
        let big = MirType::Array(Box::new(MirType::Bool), 1 << 22);
        huge.choices.insert("Huge".to_string(), choice("Huge", &[("H", &[big])]));
        assert!(matches!(layout_module(&mut huge), Err(MirError::Layout(_))));
        Ok(())
    }

    // @sace-calls checked_type_size
    // @sace-calls lower_module_to_mir
    // @sace-calls verify_mir
    /// Neon P0-1: standalone arrays in signatures and locals (bare, nested, boxed in `Own`, or
    /// past `u32`) are bounded by the 16 MiB aggregate limit, not only record / choice fields.
    #[test]
    fn standalone_oversized_arrays_fail_closed_in_signatures_and_locals() -> Result<(), String> {
        let ints = |n: usize| MirType::Array(Box::new(MirType::Int(IntWidth::Int64)), n);
        for ty in ["Array<Int, 536870913>", "Array<Int, 3000000>", "Own<Array<Int, 3000000>>", "Own<Array<Int, 536870913>>"] {
            let module = parse_module(&format!("function f(a: {ty}) returns Int do return 0 end\n")).map_err(|e| e.to_string())?;
            assert!(matches!(lower_module_to_mir(&module, None), Err(MirError::Layout(_))), "param `{ty}` must be rejected");
        }
        let src = parse_module("function f() returns Int do return 0 end\n").map_err(|e| e.to_string())?;
        let base = lower_module_to_mir(&src, None).map_err(|e| e.to_string())?;
        let zero = |ty: &MirType| MirExpr { ty: ty.clone(), kind: MirExprKind::Zero };
        let nested = MirType::Array(Box::new(ints(2_000)), 2_000);
        for ty in [ints(536_870_913), ints(3_000_000), MirType::Own(Box::new(ints(3_000_000))), nested] {
            let (mut ret, mut local) = (base.clone(), base.clone());
            let f = ret.functions.first_mut().ok_or("missing f")?;
            f.ret = ty.clone();
            f.body = vec![MirStmt::Return(Some(zero(&ty)))];
            assert!(matches!(verify_mir(&ret), Err(MirError::Layout(_))), "return {ty:?} must be rejected");
            let f = local.functions.first_mut().ok_or("missing f")?;
            f.body.insert(0, MirStmt::Let { name: "big".to_string(), ty: ty.clone(), value: zero(&ty) });
            assert!(matches!(verify_mir(&local), Err(MirError::Layout(_))), "local {ty:?} must be rejected");
        }
        assert_eq!(checked_type_size(&base, &ints(2_097_152), "f"), Ok(16 * 1024 * 1024));
        assert!(matches!(checked_type_size(&base, &ints(2_097_153), "f"), Err(MirError::Layout(_))));
        Ok(())
    }
}
