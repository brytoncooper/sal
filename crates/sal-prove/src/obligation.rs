//! Proof obligations of a [`FirModule`] and the trust lattice of their verdicts.
//!
//! Every obligation site of every function (body checks, the well-definedness of its own
//! `requires` clauses, callee `requires` at call sites, and its `ensures` clauses) and every
//! non-`requires` site of every `law` (a law's `requires` clauses define its domain, so their
//! inner checks are not obligations) is one [`Obligation`].

use sal_mir::fir::{FaultKind, FirModule, ObligationSite, SiteId, SiteKind, SitePart};

/// How much an obligation's proof can be trusted, strongest first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TrustLevel {
    /// Lean 4 kernel-checked theorem (standard axioms only).
    Kernel,
    /// In-process interval / known-bits prover (`Interval.lean`).
    Tier0,
    /// Both Bitwuzla and Z3 answered `unsat`.
    Smt2,
    /// One SMT solver answered `unsat`.
    Smt1,
    /// Lean with compiler-trust axioms (`bv_decide` / `native_decide`).
    Native,
    /// Exhaustively or randomly tested: never a proof.
    Tested,
}

impl TrustLevel {
    pub const ALL: [Self; 6] = [Self::Kernel, Self::Tier0, Self::Smt2, Self::Smt1, Self::Native, Self::Tested];

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Kernel => "kernel",
            Self::Tier0 => "tier0",
            Self::Smt2 => "smt2",
            Self::Smt1 => "smt1",
            Self::Native => "native",
            Self::Tested => "tested",
        }
    }

    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|t| t.as_str() == text)
    }

    /// `true` for a mathematical proof (everything but [`Self::Tested`]).
    #[must_use]
    pub const fn is_proof(self) -> bool {
        !matches!(self, Self::Tested)
    }

    /// `true` when a proof at this level may elide a runtime check with no opt-in.
    #[must_use]
    pub const fn certifies_elision(self) -> bool {
        matches!(self, Self::Kernel | Self::Tier0)
    }
}

/// The verdict on one obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObligationVerdict {
    Proved(TrustLevel),
    /// A concrete input violates the obligation; `replay_verified` when re-running it on the
    /// executable code reproduced the failure.
    Refuted { counterexample: String, replay_verified: bool },
    Unknown(String),
}

impl ObligationVerdict {
    #[must_use]
    pub const fn proved_at(&self) -> Option<TrustLevel> {
        if let Self::Proved(t) = self { Some(*t) } else { None }
    }

    #[must_use]
    pub const fn is_refuted(&self) -> bool {
        matches!(self, Self::Refuted { .. })
    }

    /// Only decided verdicts are ever cached (never `Unknown` or a timeout).
    #[must_use]
    pub const fn is_cacheable(&self) -> bool {
        !matches!(self, Self::Unknown(_))
    }
}

/// Whether an obligation belongs to a function or a law.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OwnerKind {
    Function,
    Law,
}

/// One proof obligation: a site of a function or law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Obligation {
    pub owner: String,
    pub kind: OwnerKind,
    pub site: ObligationSite,
}

impl Obligation {
    /// Stable identifier `<owner>#s<site>`.
    #[must_use]
    pub fn id(&self) -> String {
        format!("{}#s{}", self.owner, self.site.id.0)
    }

    #[must_use]
    pub const fn fault(&self) -> FaultKind {
        FaultKind::of_site(self.site.kind)
    }

    /// Short human description (`AddOverflow in body`, `ensures clause 0`, ...).
    #[must_use]
    pub fn describe(&self) -> String {
        let part = match self.site.part {
            SitePart::Body => "body".to_string(),
            SitePart::Requires(i) => format!("requires clause {i}"),
            SitePart::Ensures(i) => format!("ensures clause {i}"),
        };
        match (&self.site.kind, &self.site.callee) {
            (SiteKind::Ensures, _) => part,
            (SiteKind::Requires, Some((callee, i))) => format!("requires {i} of `{callee}` at a call in {part}"),
            (kind, _) => format!("{kind:?} in {part}"),
        }
    }
}

/// `true` when `site` of a law is an obligation (a law's `requires` clauses are its domain).
#[must_use]
pub const fn law_site_is_obligation(site: &ObligationSite) -> bool {
    !matches!(site.part, SitePart::Requires(_))
}

/// Every obligation of `fir`: each function's sites, then each law's obligation sites.
#[must_use]
pub fn enumerate_obligations(fir: &FirModule) -> Vec<Obligation> {
    let mut out = Vec::new();
    for f in &fir.functions {
        out.extend(f.sites.iter().map(|s| Obligation { owner: f.name.clone(), kind: OwnerKind::Function, site: s.clone() }));
    }
    for law in &fir.laws {
        let sites = law.sites.iter().filter(|s| law_site_is_obligation(s));
        out.extend(sites.map(|s| Obligation { owner: law.name.clone(), kind: OwnerKind::Law, site: s.clone() }));
    }
    out
}

/// The site `id` of `owner` in `fir`, if any.
#[must_use]
pub fn find_site<'f>(fir: &'f FirModule, owner: &str, id: SiteId) -> Option<&'f ObligationSite> {
    let sites = fir.function(owner).map(|f| &f.sites).or_else(|| fir.law(owner).map(|l| &l.sites))?;
    sites.iter().find(|s| s.id == id)
}
