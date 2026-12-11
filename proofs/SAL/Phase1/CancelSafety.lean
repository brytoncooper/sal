import SAL.Phase1.ClosuresCancel

/-!
# Cancellation is an atomic ownership transition

After `Cancel`, no `must` obligation still names a cancelled task, closure, or transfer
endpoint: each was delivered, returned, or reclaimed in the same step. Consumption is
terminal, so a resource can never be consumed twice.
-/

namespace SAL.Phase1

/-- Whether a holder still points at a cancelled task, closure, or transfer endpoint. -/
def Cancel.orphans (k : Cancel) : Holder → Bool
  | .task t => k.doomed t
  | .closure c => k.doomedClosure c
  | .transit s d => k.doomed s || k.doomed d
  | .consumed => false
  | .finalized => false

/-- An in-flight transfer touching the cancelled subtree is delivered to the receiver,
    returned to the sender, or reclaimed by the heir: atomically, never lost. -/
theorem cancel_transit_outcome (k : Cancel) {s d : Nat} (touch : (k.doomed s || k.doomed d) = true) :
    k.retarget (.transit s d) = .task d ∨ k.retarget (.transit s d) = .task s ∨
      k.retarget (.transit s d) = k.heir := by
  simp only [Cancel.retarget, touch, ite_true]
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem cancel_retarget_resolved (k : Cancel) (heirOk : k.orphans k.heir = false) (o : Holder) :
    k.orphans (k.retarget o) = false := by
  cases o with
  | task t =>
    simp only [Cancel.retarget]
    split
    · exact heirOk
    · simp_all [Cancel.orphans]
  | closure c =>
    simp only [Cancel.retarget]
    split
    · exact heirOk
    · simp_all [Cancel.orphans]
  | transit s d =>
    simp only [Cancel.retarget]
    split
    · split
      · simp_all [Cancel.orphans]
      · split
        · simp_all [Cancel.orphans]
        · exact heirOk
    · simp_all [Cancel.orphans]
  | consumed => rfl
  | finalized => rfl

/-- After cancelling a subtree (with a surviving heir), no obligation is orphaned. -/
theorem cancel_leaves_no_orphan {s s' : MustState} {k : Cancel} (heirOk : k.orphans k.heir = false)
    (step : mustStep s (.cancel k) = some s') : ∀ e ∈ s'.ledger, k.orphans e.2 = false := by
  simp only [mustStep, Option.some.injEq] at step
  subst step
  intro e he
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  exact cancel_retarget_resolved k heirOk x.2

/-- Consumption is terminal: a consumed `must` can never be consumed again, by anyone. -/
theorem no_double_consume {s s' : MustState} {r t : Nat} (h : Conserved s)
    (step : mustStep s (.consume r t) = some s') (t' : Nat) : mustStep s' (.consume r t') = none := by
  have nd : (s.ledger.map Prod.fst).Nodup := h.1 ▸ h.2
  simp only [mustStep, moveEntry] at step
  split at step
  · rename_i held
    simp only [MustState.withLedger, Option.some.injEq] at step
    subst step
    have gone : (r, Holder.task t') ∉
        s.ledger.map (fun e => if e = (r, .task t) then (r, .consumed) else e) := by
      intro mem
      obtain ⟨e, he, img⟩ := List.mem_map.mp mem
      by_cases eq : e = (r, .task t)
      · simp [eq] at img
      · simp only [eq, ite_false] at img
        subst img
        exact eq (ledger_entry_unique nd he held rfl)
    simp [mustStep, moveEntry, MustState.withLedger, gone]
  · simp [MustState.withLedger] at step

end SAL.Phase1
