//! Phase 1.1.3 bindings for the Lean closure-capture, `must` ledger, and `may_suspend`
//! queries of `sal-lean-oracle` (`proofs/SAL/Oracle/BatchClosures.lean`, `BatchLedger.lean`,
//! `BatchSuspend.lean`), plus the reference decision matrix (`ClosuresModel` / `SuspendPoly`
//! verdicts and the oracle-layer capture rules) that the Lean replies must reproduce.

use super::{LeanBatchOracle, LeanOracleResult};
use std::io;

/// Signature events in Lean mask-bit order: `suspend` = 1, `io` = 2, …, `alloc` = 16.
pub const SIG_EVENTS: [&str; 5] = ["suspend", "io", "log", "net", "alloc"];

/// Number of distinct signature masks over [`SIG_EVENTS`].
pub const SIG_MASKS: u8 = 32;

/// How a closure captures a location (`SAL.Phase1.CaptureMode`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaptureMode {
    Read,
    Edit,
    Take,
}

impl CaptureMode {
    pub const ALL: [Self; 3] = [Self::Read, Self::Edit, Self::Take];

    #[must_use]
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Edit => "edit",
            Self::Take => "take",
        }
    }

    /// `edit` and `take` need exclusive access (`CaptureMode.writes`).
    #[must_use]
    pub const fn writes(self) -> bool {
        !matches!(self, Self::Read)
    }
}

/// One `capture` query: a capture of location `0` by closure `0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CaptureCase {
    pub mode: CaptureMode,
    pub must: bool,
    pub mutable: bool,
    pub escapes: bool,
    pub aliased_edit: bool,
}

impl CaptureCase {
    /// Every `(mode, must, mutable, escapes, aliased_edit)` combination: 48 cases.
    #[must_use]
    pub fn matrix() -> Vec<Self> {
        let mut cases = Vec::new();
        for mode in CaptureMode::ALL {
            for bits in 0..16_u8 {
                let flag = |bit: u8| bits & (1 << bit) != 0;
                cases.push(Self {
                    mode,
                    must: flag(0),
                    mutable: flag(1),
                    escapes: flag(2),
                    aliased_edit: flag(3),
                });
            }
        }
        cases
    }

    #[must_use]
    pub fn query(&self) -> String {
        let flag = |on: bool| if on { "1" } else { "0" };
        format!(
            "capture {} {} {} {} {}",
            self.mode.keyword(),
            flag(self.must),
            flag(self.mutable),
            flag(self.escapes),
            flag(self.aliased_edit)
        )
    }

    /// The decision matrix, first fault wins: a `must` moves only by `take`, `edit` needs
    /// `let mut`, a live `edit` excludes every other capture (`canCapture`), and an escaping
    /// closure may not keep an `edit` borrow. Only `aliasConflict` comes from
    /// `ClosuresModel`; the other faults are oracle-layer rules.
    #[must_use]
    pub fn expected(&self) -> LeanOracleResult {
        let edit = self.mode == CaptureMode::Edit;
        let fault = if self.must && self.mode != CaptureMode::Take {
            "linearCapture"
        } else if edit && !self.mutable {
            "immutableEdit"
        } else if self.aliased_edit {
            "aliasConflict"
        } else if self.escapes && edit {
            "captureEscape"
        } else {
            return ok(1);
        };
        LeanOracleResult::Fault(fault.to_owned())
    }
}

/// An `OK:<value>` reply.
#[must_use]
pub fn ok(value: impl ToString) -> LeanOracleResult {
    LeanOracleResult::Value(value.to_string())
}

/// A `FAULT:<kind>` reply.
#[must_use]
pub fn fault(kind: &str) -> LeanOracleResult {
    LeanOracleResult::Fault(kind.to_owned())
}

/// A signature mask as the query's comma-separated events, or `none`.
#[must_use]
pub fn sig_csv(mask: u8) -> String {
    let events = SIG_EVENTS
        .iter()
        .enumerate()
        .filter(|(bit, _)| mask & (1 << bit) != 0)
        .map(|(_, event)| *event)
        .collect::<Vec<_>>();
    if events.is_empty() {
        "none".to_owned()
    } else {
        events.join(",")
    }
}

#[must_use]
pub fn inst_sig_query(ho: u8, cb: u8) -> String {
    format!("inst_sig {} {}", sig_csv(ho), sig_csv(cb))
}

/// `instSig(ho, cb) = sig(ho) ∪ sig(cb)`.
#[must_use]
pub fn expected_inst_sig(ho: u8, cb: u8) -> LeanOracleResult {
    ok(ho | cb)
}

#[must_use]
pub fn well_signed_query(caller: u8, ho: u8, cb: u8) -> String {
    format!(
        "well_signed {} {} {}",
        sig_csv(caller),
        sig_csv(ho),
        sig_csv(cb)
    )
}

/// `WellSigned` holds iff the caller's declared signature covers `sig(ho) ∪ sig(cb)`.
#[must_use]
pub fn expected_well_signed(caller: u8, ho: u8, cb: u8) -> LeanOracleResult {
    let inst = ho | cb;
    if inst & !caller == 0 {
        ok(inst)
    } else if inst & 1 != 0 && caller & 1 == 0 {
        fault("suspendViolation")
    } else {
        fault("effectViolation")
    }
}

/// A query whose Lean reply differs from the reference verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    pub query: String,
    pub lean: LeanOracleResult,
    pub expected: LeanOracleResult,
}

impl LeanBatchOracle {
    /// Send every query in one batch and return each reply that differs from its reference.
    ///
    /// # Errors
    ///
    /// Returns an error when the batch itself fails (see [`LeanBatchOracle::run_batch`]).
    pub fn divergences(
        &self,
        cases: &[(String, LeanOracleResult)],
    ) -> io::Result<Vec<Divergence>> {
        let queries = cases.iter().map(|(query, _)| query).collect::<Vec<_>>();
        let replies = self.run_batch(&queries)?;
        Ok(cases
            .iter()
            .zip(replies)
            .filter(|((_, expected), lean)| lean != expected)
            .map(|((query, expected), lean)| Divergence {
                query: query.clone(),
                lean,
                expected: expected.clone(),
            })
            .collect())
    }
}
