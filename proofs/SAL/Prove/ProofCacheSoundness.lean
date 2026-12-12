import SAL.Prove.Core

/-!
# Proof-cache soundness

A cache key is a hash `H` of a tagged, length-prefixed encoding of everything a verdict reads
(`KeyInput`). The encoding is injective (`encode_injective`); with the explicit hypothesis that
`H` is injective (collision resistance, stated, never assumed as an axiom), every hit of a
cache built only from valid verdicts is valid for the queried inputs (`lookup_sound`).

The shallow key omits opaque callee bodies. That is sound for modular proofs, which hold for
every body meeting the callee's contract (`calleeBodyFree_sound`), and unsound for a proof that
read a callee's body when only the contract is hashed (`contractOnlyKey_unsound`): that is why
transparent callees and spec helpers enter the key with their full `FIR`.
-/

namespace SAL.Prove

/-- Length-prefixed concatenation of fields (`key_field` in `cache/key.rs`). -/
def encodeFields : List (List Nat) → List Nat
  | [] => []
  | f :: fs => f.length :: (f ++ encodeFields fs)

theorem encodeFields_injective : ∀ {a b : List (List Nat)}, encodeFields a = encodeFields b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encodeFields] at h
  | _ :: _, [], h => by simp [encodeFields] at h
  | f :: fs, g :: gs, h => by
    simp only [encodeFields, List.cons.injEq] at h
    obtain ⟨hl, h⟩ := h
    obtain ⟨rfl, h'⟩ := List.append_inj h hl
    rw [encodeFields_injective h']

/-- Everything a verdict depends on, as canonical texts. -/
structure KeyInput where
  owner : List Nat
  contracts : List (List Nat)
  bodies : List (List Nat)
  solver : List Nat

/-- The key encoding: owner, solver, the contract count, then contracts and bodies. -/
def encode (k : KeyInput) : List Nat :=
  encodeFields ([k.owner, k.solver, [k.contracts.length]] ++ k.contracts ++ k.bodies)

theorem encode_injective {k k' : KeyInput} (h : encode k = encode k') : k = k' := by
  have h := encodeFields_injective h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨ho, hs, hn, h⟩ := h
  simp only [and_true] at hn
  obtain ⟨hc, hb⟩ := List.append_inj h hn
  cases k; cases k'; simp_all

/-- Caches reachable by storing valid verdicts under their keys (any order, overwrites). -/
inductive Built {D V : Type} [DecidableEq D] (H : List Nat → D) (Valid : KeyInput → V → Prop) :
    (D → Option V) → Prop
  | empty : Built H Valid (fun _ => none)
  | store (c : D → Option V) (k : KeyInput) (v : V) :
      Built H Valid c → Valid k v → Built H Valid (fun d => if d = H (encode k) then some v else c d)

theorem lookup_sound {D V : Type} [DecidableEq D] (H : List Nat → D) (hH : Function.Injective H)
    (Valid : KeyInput → V → Prop) (c : D → Option V) (hc : Built H Valid c) (k : KeyInput) (v : V)
    (hit : c (H (encode k)) = some v) : Valid k v := by
  induction hc with
  | empty => simp at hit
  | store c k' v' _ hv ih =>
    by_cases hk : H (encode k) = H (encode k')
    · simp only [hk, ite_true, Option.some.injEq] at hit
      subst hit
      rw [encode_injective (hH hk)]; exact hv
    · simp only [hk, ite_false] at hit; exact ih hit

/-- A caller over an opaque callee: the callee's contract text and its (unhashed) body. -/
structure Prog where
  caller : List Nat
  contract : List Nat
  body : Int → Int

/-- A modular proof recorded for `p`'s shallow key holds for every program with that key whose
callee meets the same contract, whatever its body. -/
theorem calleeBodyFree_sound (callerSem : List Nat → (Int → Int) → Prop)
    (contractSem : List Nat → Int → Int → Prop) (p q : Prog)
    (hk : (p.caller, p.contract) = (q.caller, q.contract))
    (modular : ∀ g : Int → Int, (∀ x, contractSem p.contract x (g x)) → callerSem p.caller g)
    (meets : ∀ x, contractSem q.contract x (q.body x)) : callerSem q.caller q.body := by
  simp only [Prod.mk.injEq] at hk
  rw [← hk.1]; rw [← hk.2] at meets; exact modular q.body meets

/-- Negative: a verdict that read the callee's body is not determined by the caller and the
contract alone: two programs share that key, yet the property holds for one and not the other. -/
theorem contractOnlyKey_unsound :
    ∃ (callerSem : List Nat → (Int → Int) → Prop) (p q : Prog),
      (p.caller, p.contract) = (q.caller, q.contract) ∧ callerSem p.caller p.body ∧ ¬ callerSem q.caller q.body :=
  ⟨fun _ g => g 0 = 0, ⟨[], [], fun _ => 0⟩, ⟨[], [], fun _ => 1⟩, rfl, rfl, by decide⟩

end SAL.Prove
