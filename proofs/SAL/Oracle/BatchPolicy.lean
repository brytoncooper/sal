import SAL.Phase1.CryptoSecret

/-!
# Phase 1.0.4 batch checker: `CryptoPolicy` negotiation

Policies are exactly `SAL.Phase1.CryptoPolicy`: `strict` = `PostQuantumStrict`, `hybrid` =
`HybridPreferred`. `<kex>` is one of `ML-KEM-768`, `X25519MLKEM768`, `X25519`; `<sig>` one of
`ML-DSA-65`, `SLH-DSA`, `Ed25519`.

* `policy strict|hybrid <kex> <sig>`: a lone offer; `OK:1` when `negotiate` selects it.
* `policy_list strict|hybrid <kex>:<sig> ...`: the peer's offers in order;
  `OK:<kex>:<sig>` names the suite `negotiate` selects.

Both fault `downgradeRejected` when nothing is admitted.
-/

namespace SAL.Oracle.Batch

open SAL.Phase1

private def parsePolicy : String → Except String CryptoPolicy
  | "strict" => .ok .postQuantumStrict
  | "hybrid" => .ok .hybridPreferred
  | _ => .error "invalidQuery"

def kemName : Kem → String
  | .mlKem768 => "ML-KEM-768"
  | .x25519MlKem768 => "X25519MLKEM768"
  | .x25519 => "X25519"

def sigName : SigAlg → String
  | .mlDsa65 => "ML-DSA-65"
  | .slhDsa => "SLH-DSA"
  | .ed25519 => "Ed25519"

private def parseKem : String → Except String Kem
  | "ML-KEM-768" => .ok .mlKem768
  | "X25519MLKEM768" => .ok .x25519MlKem768
  | "X25519" => .ok .x25519
  | _ => .error "invalidQuery"

private def parseSig : String → Except String SigAlg
  | "ML-DSA-65" => .ok .mlDsa65
  | "SLH-DSA" => .ok .slhDsa
  | "Ed25519" => .ok .ed25519
  | _ => .error "invalidQuery"

private def parseOffer (token : String) : Except String Suite :=
  match token.splitOn ":" with
  | [kex, sig] => do pure ⟨← parseKem kex, ← parseSig sig⟩
  | _ => .error "invalidQuery"

/-- The suite `negotiate` selects from the offers, or `downgradeRejected`. -/
def policySelect (p : CryptoPolicy) (offers : List Suite) : Except String Suite :=
  match negotiate p offers with
  | some s => .ok s
  | none => .error "downgradeRejected"

/-- The policy accepts a lone offer iff `negotiate` selects it. -/
def policyAccepts (p : CryptoPolicy) (s : Suite) : Bool := (negotiate p [s]).isSome

def policyQuery : List String → Except String String
  | [policy, kex, sig] => do
      let p ← parsePolicy policy
      let s : Suite := ⟨← parseKem kex, ← parseSig sig⟩
      if policyAccepts p s then pure "1" else throw "downgradeRejected"
  | _ => throw "invalidQuery"

def policyListQuery : List String → Except String String
  | policy :: offer :: rest => do
      let s ← policySelect (← parsePolicy policy) (← (offer :: rest).mapM parseOffer)
      pure s!"{kemName s.kem}:{sigName s.sig}"
  | _ => throw "invalidQuery"

/-- A lone offer can only negotiate to itself. -/
theorem negotiate_single {p : CryptoPolicy} {s t : Suite} (h : negotiate p [s] = some t) :
    t = s := by
  unfold negotiate at h
  have hmem := List.mem_of_find?_eq_some h
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hmem
  rcases hmem with ⟨e, _⟩ | ⟨e, _⟩ <;> exact e

/-- Accepted under `strict` means fully post-quantum, via `strict_policy_non_downgrade`. -/
theorem policy_strict_non_downgrade {s : Suite}
    (h : policyAccepts .postQuantumStrict s = true) :
    s.kem.postQuantum = true ∧ s.sig.postQuantum = true := by
  cases hn : negotiate .postQuantumStrict [s] with
  | none => simp [policyAccepts, hn] at h
  | some t =>
    have := strict_policy_non_downgrade hn
    rwa [negotiate_single hn] at this

/-- `strict` acceptance coincides exactly with "not a `compat` suite". -/
theorem policy_strict_iff (k : Kem) (g : SigAlg) :
    policyAccepts .postQuantumStrict ⟨k, g⟩ = !(Suite.compat ⟨k, g⟩) := by
  cases k <;> cases g <;> decide

/-- `hybrid` accepts every lone suite. -/
theorem policy_hybrid_accepts (k : Kem) (g : SigAlg) :
    policyAccepts .hybridPreferred ⟨k, g⟩ = true := by
  cases k <;> cases g <;> decide

/-- `strict` rejects the classical `X25519` key exchange whatever the signature. -/
theorem policy_strict_rejects_x25519 (g : SigAlg) :
    policyAccepts .postQuantumStrict ⟨.x25519, g⟩ = false := by
  cases g <;> decide

end SAL.Oracle.Batch
