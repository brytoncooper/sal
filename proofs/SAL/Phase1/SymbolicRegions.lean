import SAL.Phase1.RegionsModel

/-!
# Region non-escape and O(1) collective reclamation

Structured reclamation plus the escape check mean no live reference can outlive its region,
and reclaiming a finished or cancelled child scope frees exactly the regions it owns while
every surviving parent/result reference stays valid.
-/

namespace SAL.Phase1

/-- Ancestors are never deeper than their descendants. -/
theorem ancestor_depth_le {T : TaskTree} {a h : Nat} (anc : T.Ancestor a h) : T.depth a ≤ T.depth h := by
  induction anc with
  | refl => exact Nat.le_refl _
  | up hp _ ih => exact Nat.le_trans ih (Nat.le_of_lt (T.nested _ _ hp))

/-- Caller-owned `result` and parent-owned `task_scope` regions live at a strictly
    shallower nesting depth than the child that creates them. -/
theorem shared_region_shallower {T : TaskTree} {t o : Nat} {k : RegionKind}
    (hk : k ≠ .scratch) (ho : T.owner ⟨t, k⟩ = some o) : T.depth o < T.depth t := by
  cases k with
  | scratch => exact absurd rfl hk
  | result => exact T.nested _ _ ho
  | taskScope => exact T.nested _ _ ho

/-- Under structured reclamation, reclaiming a scope implies all of its descendants are gone. -/
theorem reclaimed_descendant {T : TaskTree} {s : RegionState} (st : Structured T s) {a h : Nat}
    (anc : T.Ancestor a h) (ha : s.reclaimed a = true) : s.reclaimed h = true := by
  induction anc with
  | refl => exact ha
  | up hp _ ih => exact st _ _ hp (ih ha)

/-- Non-escape: every reference a live task holds points to a live allocation. -/
theorem region_non_escape {T : TaskTree} {s : RegionState} (st : Structured T s) (safe : RefsSafe T s)
    {h a : Nat} (mem : (h, a) ∈ s.refs) : s.Live T a := by
  obtain ⟨notRec, r, hr, out⟩ := safe h a mem
  refine ⟨r, hr, fun o ho => ?_⟩
  cases hrec : s.reclaimed o with
  | false => rfl
  | true =>
    have := reclaimed_descendant st (out o ho) hrec
    rw [notRec] at this
    cases this

/-- Reclaiming child scope `t` (after its own children) is safe and collective: it frees every
    allocation `t` owns, leaves every other allocation's liveness unchanged, and keeps every
    surviving reference valid. -/
theorem collective_reclaim_safe {T : TaskTree} {s : RegionState} {t : Nat}
    (st : Structured T s) (safe : RefsSafe T s)
    (childrenDone : ∀ c, T.parent c = some t → s.reclaimed c = true) :
    Structured T (reclaim s t) ∧ RefsSafe T (reclaim s t) ∧
      (∀ a r, s.region a = some r → T.owner r = some t → ¬ (reclaim s t).Live T a) ∧
      (∀ a r, s.region a = some r → T.owner r ≠ some t → ((reclaim s t).Live T a ↔ s.Live T a)) ∧
      (∀ h a, (h, a) ∈ (reclaim s t).refs → (reclaim s t).Live T a) := by
  have st' : Structured T (reclaim s t) := by
    intro c p hp hrec
    simp only [reclaim, Bool.or_eq_true, beq_iff_eq] at hrec ⊢
    rcases hrec with rfl | hrec
    · exact .inr (childrenDone c hp)
    · exact .inr (st c p hp hrec)
  have safe' : RefsSafe T (reclaim s t) := by
    intro h a mem
    simp only [reclaim, List.mem_filter, bne_iff_ne, ne_eq] at mem
    obtain ⟨notRec, rest⟩ := safe h a mem.1
    refine ⟨?_, rest⟩
    simp [reclaim, notRec, mem.2]
  refine ⟨st', safe', ?_, ?_, fun h a mem => region_non_escape st' safe' mem⟩
  · intro a r hr ho ⟨r', hr', live⟩
    simp only [reclaim, hr, Option.some.injEq] at hr'
    cases hr'
    have := live t ho
    simp [reclaim] at this
  · intro a r hr ho
    constructor
    · rintro ⟨r', hr', live⟩
      refine ⟨r', hr', fun o h' => ?_⟩
      have := live o h'
      simp only [reclaim, Bool.or_eq_false_iff] at this
      exact this.2
    · rintro ⟨r', hr', live⟩
      rw [hr] at hr'
      cases hr'
      refine ⟨r, hr, fun o h' => ?_⟩
      have ne : o ≠ t := fun e => ho (e ▸ h')
      simp [reclaim, ne, live o h']

end SAL.Phase1
