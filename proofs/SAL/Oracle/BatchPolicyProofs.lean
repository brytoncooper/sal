import SAL.Oracle.BatchPolicy

/-!
# Multi-offer `CryptoPolicy` negotiation guarantees

`policySelect` (behind `policy_list`) lifts the `SAL.Phase1` theorems to whole offer lists:
`strict` never selects a classical primitive, `hybrid` selects a post-quantum suite whenever one
is offered, and any selected suite was actually offered.
-/

namespace SAL.Oracle.Batch

open SAL.Phase1

theorem policySelect_ok_iff {p : CryptoPolicy} {offers : List Suite} {s : Suite} :
    policySelect p offers = .ok s ↔ negotiate p offers = some s := by
  unfold policySelect
  split <;> simp_all

theorem policySelect_offered {p : CryptoPolicy} {offers : List Suite} {s : Suite}
    (h : policySelect p offers = .ok s) : s ∈ offers := by
  have hmem := List.mem_of_find?_eq_some (policySelect_ok_iff.mp h)
  simp only [List.mem_append, List.mem_filter] at hmem
  rcases hmem with ⟨m, _⟩ | ⟨m, _⟩ <;> exact m

/-- `policy_list strict ...` never downgrades to a classical primitive. -/
theorem policyList_strict_non_downgrade {offers : List Suite} {s : Suite}
    (h : policySelect .postQuantumStrict offers = .ok s) :
    s.kem.postQuantum = true ∧ s.sig.postQuantum = true :=
  strict_policy_non_downgrade (policySelect_ok_iff.mp h)

/-- `policy_list hybrid ...` picks a post-quantum suite whenever the peer offers one. -/
theorem policyList_hybrid_prefers_post_quantum {offers : List Suite} {pq : Suite}
    (mem : pq ∈ offers) (hpq : pq.compat = false) :
    ∃ s, policySelect .hybridPreferred offers = .ok s ∧ s.compat = false := by
  obtain ⟨s, hs, hc⟩ := hybrid_prefers_post_quantum mem hpq
  exact ⟨s, policySelect_ok_iff.mpr hs, hc⟩

/-- `policy_list hybrid X25519:Ed25519 X25519MLKEM768:ML-DSA-65` selects the hybrid suite. -/
example : policySelect .hybridPreferred [⟨.x25519, .ed25519⟩, ⟨.x25519MlKem768, .mlDsa65⟩] =
    .ok ⟨.x25519MlKem768, .mlDsa65⟩ := rfl

/-- With only classical offers, `hybrid` falls back to the first one. -/
example : policySelect .hybridPreferred [⟨.x25519, .ed25519⟩, ⟨.x25519, .mlDsa65⟩] =
    .ok ⟨.x25519, .ed25519⟩ := rfl

/-- `strict` rejects an all-classical offer list. -/
example : policySelect .postQuantumStrict [⟨.x25519, .ed25519⟩, ⟨.mlKem768, .ed25519⟩] =
    .error "downgradeRejected" := rfl

end SAL.Oracle.Batch
