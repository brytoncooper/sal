//! Array-aware 8-byte-slot aggregate layout for `SAL-MIR`.
//!
//! Records lay their fields out in declaration order and choices put an `i64` tag at offset 0
//! with each variant's payload after it, exactly like the Cranelift backends: every scalar takes
//! one 8-byte slot and nested aggregates are stored inline. `SAL-MIR` additionally stores fixed
//! `Array<T, N>` values inline as `N` consecutive element slots, so arrays nest inside records,
//! choices and other arrays. `Slice` / `StrSlice` views take three slots. Value cycles
//! (including through arrays) are rejected.

use super::ty::VIEW_BYTES;
use super::{MirError, MirModule, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Largest aggregate the native backends lay out (matches the Cranelift limit).
const MAX_AGG_BYTES: u32 = 16 * 1024 * 1024;

/// Aggregate identity: `(is_choice, name)`.
type AggKey = (bool, String);

struct Sizer<'m> {
    module: &'m MirModule,
    sizes: BTreeMap<AggKey, u32>,
    visiting: BTreeSet<AggKey>,
}

fn too_big(owner: &str) -> MirError {
    MirError::Layout(format!("aggregate `{owner}` exceeds maximum layout size ({MAX_AGG_BYTES} bytes)"))
}

// @sace-calls too_big
/// Advance `cursor` past one inline value of `size` bytes (sizes are multiples of 8).
fn advance(cursor: u32, size: u32, owner: &str) -> Result<u32, MirError> {
    let next = cursor.checked_add(size.checked_add(7).ok_or_else(|| too_big(owner))? & !7).ok_or_else(|| too_big(owner))?;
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
                Ok(total.max(8))
            }
            MirType::Slice(_) | MirType::StrSlice => Ok(VIEW_BYTES),
            _ => Ok(8),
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
            let mut max = 8u32;
            for v in module.choices.get(&key.1).into_iter().flat_map(|c| &c.variants) {
                let mut cursor = 8u32;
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
            cursor.max(8)
        };
        self.visiting.remove(&key);
        self.sizes.insert(key, size);
        Ok(size)
    }
}

/// Recompute every record / choice field offset and size of `module` with inline arrays.
///
/// # Errors
/// Returns [`MirError::Layout`] for cyclic or oversized aggregates.
// @sace-calls size
// @sace-calls aggregate
pub(super) fn relayout(module: &mut MirModule) -> Result<(), MirError> {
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
            let mut cursor = 8u32;
            for f in &mut v.fields {
                f.offset = cursor;
                cursor = advance(cursor, sizer.size(&f.ty, name)?, name)?;
            }
        }
        choice.size = sizer.aggregate((true, name.clone()))?;
    }
    Ok(())
}
