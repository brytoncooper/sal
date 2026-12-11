import SAL.Phase1.ClosuresModel

namespace SAL.Phase1

/-- Capturing under the checker's rule preserves MVS exclusivity. -/
theorem closure_capture_exclusivity {env env' : List Capture} {c : Capture}
    (h : Exclusive env) (hc : capture env c = some env') : Exclusive env' := by
  unfold capture at hc
  split at hc
  · rename_i ok
    cases hc
    have ok' := List.all_eq_true.mp ok
    intro c₁ h₁ c₂ h₂ same writes
    rcases List.mem_cons.mp h₁ with e₁ | m₁ <;> rcases List.mem_cons.mp h₂ with e₂ | m₂
    · rw [e₁, e₂]
    · subst e₁
      have := ok' c₂ m₂
      simp [same, writes] at this
    · subst e₂
      have := ok' c₁ m₁
      simp [same, writes] at this
    · exact h c₁ m₁ c₂ m₂ same writes
  · cases hc

/-- No two distinct closures ever hold an `edit` and any other capture of one location. -/
theorem no_edit_alias {env : List Capture} (h : Exclusive env) {k₁ k₂ l : Nat} {m : CaptureMode}
    (h₁ : ⟨k₁, l, .edit⟩ ∈ env) (h₂ : ⟨k₂, l, m⟩ ∈ env) : k₁ = k₂ ∧ m = .edit := by
  have := h _ h₁ _ h₂ rfl rfl
  cases this
  exact ⟨rfl, rfl⟩

theorem map_fst_keep (l : Ledger) (f : Nat × Holder → Nat × Holder) (hf : ∀ e, (f e).1 = e.1) :
    (l.map f).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, hf, ih]

theorem moveEntry_fst {l l' : Ledger} {r : Nat} {old new : Holder}
    (h : moveEntry l r old new = some l') : l'.map Prod.fst = l.map Prod.fst := by
  unfold moveEntry at h
  split at h
  · cases h
    exact map_fst_keep l _ fun e => by by_cases he : e = (r, old) <;> simp [he]
  · cases h

theorem withLedger_fst {s s' : MustState} {o : Option Ledger}
    (hm : ∀ l, o = some l → l.map Prod.fst = s.ledger.map Prod.fst)
    (h : s.withLedger o = some s') : s'.ledger.map Prod.fst = s.ledger.map Prod.fst ∧
      s'.minted = s.minted := by
  cases o with
  | none => cases h
  | some l => cases h; exact ⟨hm l rfl, rfl⟩

/-- Every step, including `Cancel` while a resource is in transit, preserves exact
    one-to-one linear `must` accounting: no leak, no duplicate, no double-consume. -/
theorem cancel_preserves_must_conservation {s s' : MustState} {a : MustAction}
    (h : Conserved s) (step : mustStep s a = some s') : Conserved s' := by
  obtain ⟨fst, nd⟩ := h
  cases a with
  | mint r t =>
    simp only [mustStep] at step
    split at step
    · cases step
    · rename_i fresh
      cases step
      refine ⟨by simp [fst], ?_⟩
      exact List.nodup_append.mpr ⟨nd, by simp, by
        intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact fresh ha⟩
  | cancel k =>
    simp only [mustStep] at step
    cases step
    exact ⟨(map_fst_keep s.ledger (fun e => (e.1, k.retarget e.2)) fun _ => rfl).trans fst, nd⟩
  | send | deliver | captureMust | consume | invoke =>
    obtain ⟨hl, hmint⟩ := withLedger_fst (fun _ hl => moveEntry_fst hl) step
    exact ⟨by rw [hl, hmint, fst], hmint ▸ nd⟩

/-- Entries of a conserved ledger are determined by their resource id. -/
theorem ledger_entry_unique {l : Ledger} (nd : (l.map Prod.fst).Nodup) {a b : Nat × Holder}
    (ha : a ∈ l) (hb : b ∈ l) (same : a.1 = b.1) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    have hx := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
    · rw [ea, eb]
    · subst ea
      exact absurd (same ▸ List.mem_map_of_mem (f := Prod.fst) mb) hx.1
    · subst eb
      exact absurd (same.symm ▸ List.mem_map_of_mem (f := Prod.fst) ma) hx.1
    · exact ih hx.2 ma mb

/-- Conservation means every minted `must` has exactly one accountable holder. -/
theorem must_unique_owner {s : MustState} (h : Conserved s) {r : Nat} (hr : r ∈ s.minted) :
    ∃ o, (r, o) ∈ s.ledger ∧ ∀ o', (r, o') ∈ s.ledger → o' = o := by
  rw [← h.1] at hr
  obtain ⟨⟨r', o⟩, mem, rfl⟩ := List.mem_map.mp hr
  have nd : (s.ledger.map Prod.fst).Nodup := h.1 ▸ h.2
  exact ⟨o, mem, fun o' h' => (Prod.mk.inj (ledger_entry_unique nd h' mem rfl)).2⟩

end SAL.Phase1
