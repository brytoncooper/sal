//! `sal-prove`: standalone verification of SAL `FIR` obligations.
//!
//! Every check site of every function and every `ensures` clause of every `law` in a
//! [`FirModule`](sal_mir::fir::FirModule) is a proof obligation ([`obligation`]). A prove run
//! discharges them in increasing cost:
//!
//! 1. a 5 ms property pre-filter ([`prefilter`], via `sal-prop`) refutes broken laws with a
//!    shrunk SAL counterexample before any proof attempt;
//! 2. Tier 0 ([`tier0`]), an in-process interval / condition-refinement prover, discharges
//!    trivial overflow, shift-count, cast and slice-bounds checks in microseconds;
//! 3. the SMT stage ([`smt_stage`]) encodes the remaining obligations to SMT-LIB2 ([`smt`]) and
//!    discharges them on persistent Bitwuzla / Z3 workers; every `sat` model is replayed on
//!    the `FIR` reference interpreter ([`interp`]) before it may refute anything ([`replay`]).
//!
//! Every verdict carries a [`TrustLevel`]; only `Kernel` and `Tier0` proofs certify runtime
//! check elision with no opt-in, through HMAC-authenticated facts files ([`facts_sig`]). This crate depends on `sal-core`, `sal-mir`, `sal-prop` and
//! `sha2` only: never a native backend, never SACE.

#![forbid(unsafe_code)]

pub mod cache;
pub mod engine;
pub mod facts_sig;
pub mod interp;
mod interp_prim;
pub mod obligation;
pub mod prefilter;
pub mod replay;
pub mod report;
pub mod smt;
pub mod smt_stage;
pub mod tier0;
pub mod tier0_iv;

pub use engine::{ProveInput, ProveOptions, Verdicts, prove_module, prove_module_cached, tier0_module};
pub use obligation::{Obligation, ObligationVerdict, OwnerKind, TrustLevel, enumerate_obligations};
pub use prefilter::{PrefilterFinding, PrefilterLaw, run_prefilter_laws};
pub use report::{ObligationResult, ProveReport, ReportCounts};
pub use smt_stage::{SmtConfig, SmtEngine};
