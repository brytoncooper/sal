//! The proof cache: verdicts of unchanged owners are reused across runs.
//!
//! Only `Proved` and replay-verified `Refuted` verdicts are cached, never `Unknown`. Tier 0 and
//! SMT proofs live under an owner's *shallow* key (callee contracts only), Lean kernel proofs
//! and refutations under its *deep* key (every transitive callee body): see [`key`]. Entries
//! are authenticated ([`hmac`]); one that fails authentication is a hint only and its
//! obligations are proved again (fail closed). A run with a soundness error caches nothing.

pub mod hmac;
pub mod key;
pub mod store;

pub use key::{OwnerKeys, ProofKey, lean_prelude_id, owner_keys, owner_keys_in, prover_build_id};
pub use store::FsProofCache;

use crate::engine::Verdicts;
use crate::obligation::{ObligationVerdict, TrustLevel};
use crate::report::ProveReport;
use sal_mir::fir::FirModule;
use std::collections::BTreeMap;

/// The outcome of one cache read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CacheLookup {
    Miss,
    /// An authenticated entry: obligation id and verdict pairs.
    Hit(Vec<(String, ObligationVerdict)>),
    /// An entry exists but is not trusted (why).
    Rejected(String),
}

/// A proof-cache backend.
pub trait ProofCache {
    /// Reads the entry of `key`.
    fn load(&self, key: &ProofKey) -> CacheLookup;

    /// Writes (replaces) the entry of `key`.
    ///
    /// # Errors
    /// The entry cannot be written.
    fn store(&self, key: &ProofKey, verdicts: &[(String, ObligationVerdict)]) -> Result<(), String>;
}

/// `true` when `v` belongs under a deep key (whole-program evidence).
fn cache_is_deep(v: &ObligationVerdict) -> bool {
    matches!(v, ObligationVerdict::Refuted { replay_verified: true, .. } | ObligationVerdict::Proved(TrustLevel::Kernel | TrustLevel::Native))
}

/// `true` when `v` belongs under a shallow key.
fn cache_is_shallow(v: &ObligationVerdict) -> bool {
    matches!(v, ObligationVerdict::Proved(TrustLevel::Tier0 | TrustLevel::Smt1 | TrustLevel::Smt2))
}

/// The keys of every function and law of `fir`.
#[must_use]
pub fn cache_keys(fir: &FirModule, solver: &str) -> BTreeMap<String, OwnerKeys> {
    let owners = fir.functions.iter().map(|f| f.name.clone()).chain(fir.laws.iter().map(|l| l.name.clone()));
    owners.filter_map(|o| owner_keys(fir, &o, solver).map(|k| (o, k))).collect()
}

// @sace-calls load
// @sace-calls cache_is_deep
// @sace-calls cache_is_shallow
/// Cached verdicts of every owner in `keys`, plus notes on rejected entries.
pub fn cache_lookup(cache: &dyn ProofCache, keys: &BTreeMap<String, OwnerKeys>) -> (Verdicts, Vec<String>) {
    let mut known = Verdicts::new();
    let mut notes = Vec::new();
    for (owner, k) in keys {
        let prefix = format!("{owner}#s");
        for (key, deep) in [(k.shallow, false), (k.deep, true)] {
            match cache.load(&key) {
                CacheLookup::Miss => {}
                CacheLookup::Rejected(why) => notes.push(format!("cache entry of `{owner}` not trusted ({why}): re-verified")),
                CacheLookup::Hit(list) => {
                    let fits = |v: &ObligationVerdict| if deep { cache_is_deep(v) } else { cache_is_shallow(v) };
                    for (id, v) in list.into_iter().filter(|(id, v)| id.starts_with(&prefix) && fits(v)) {
                        known.insert(id, v);
                    }
                }
            }
        }
    }
    (known, notes)
}

// @sace-calls store
// @sace-calls cache_is_deep
// @sace-calls cache_is_shallow
/// Writes the cacheable verdicts of `report` (nothing after a soundness error); returns the
/// number of entries written.
///
/// # Errors
/// The first entry that cannot be written.
pub fn cache_store(cache: &dyn ProofCache, keys: &BTreeMap<String, OwnerKeys>, report: &ProveReport) -> Result<usize, String> {
    if !report.soundness_errors.is_empty() {
        return Ok(0);
    }
    let mut written = 0;
    for (owner, k) in keys {
        let mine: Vec<_> = report.results.iter().filter(|r| &r.obligation.owner == owner).collect();
        for (key, deep) in [(k.shallow, false), (k.deep, true)] {
            let fits = |v: &ObligationVerdict| if deep { cache_is_deep(v) } else { cache_is_shallow(v) };
            if !mine.iter().any(|r| !r.cached && fits(&r.verdict)) {
                continue;
            }
            let list: Vec<(String, ObligationVerdict)> = mine.iter().filter(|r| fits(&r.verdict)).map(|r| (r.obligation.id(), r.verdict.clone())).collect();
            cache.store(&key, &list)?;
            written += 1;
        }
    }
    Ok(written)
}
