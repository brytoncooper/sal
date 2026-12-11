import SAL.Oracle.BatchMustInv

/-!
# Soundness of the batch `must` checker

If `mustTrace ops = .ok ()` then every id is created at most once, finished (`take`/`consume`)
exactly as often as it is created, and every created id ends `.moved` or `.consumed`: no
obligation is leaked, resurrected, or consumed twice.
-/

namespace SAL.Oracle.Batch

theorem lookup_live_any {env : MustEnv} {id : String} (h : env.lookup id = some .live) :
    env.any (·.2 == .live) = true := by
  simp only [MustEnv.lookup, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, hlive⟩ := h
  exact List.any_eq_true.mpr ⟨p, List.mem_of_find?_eq_some hp, by simp [hlive]⟩

/-- **Soundness**: an accepted trace finishes every created id exactly once and never leaks,
resurrects, or double-consumes an obligation. -/
theorem mustTrace_sound {ops : List MustOp} (h : mustTrace ops = .ok ()) :
    ∃ env, ops.foldlM mustStep [] = .ok env ∧ ∀ id,
      ops.countP (MustOp.creates id) ≤ 1 ∧
      ops.countP (MustOp.finishes id) = ops.countP (MustOp.creates id) ∧
      (MustOp.create id ∈ ops → env.lookup id = some .moved ∨ env.lookup id = some .consumed) := by
  cases hf : ops.foldlM mustStep [] with
  | error e => simp [mustTrace, hf, bind, Except.bind] at h
  | ok env =>
    have hfin : env.any (·.2 == .live) = false := by
      cases hany : env.any (·.2 == .live) with
      | false => rfl
      | true => simp [mustTrace, hf, bind, Except.bind, mustFinish, hany] at h
    have hinv := mustInv_fold (cr := fun _ => 0) (fin := fun _ => 0)
      (fun _ => by simp [MustEnv.lookup, createdCount, finishedCount]) hf
    refine ⟨env, rfl, fun id => ?_⟩
    obtain ⟨hc, hd⟩ := hinv id
    simp only [Nat.zero_add] at hc hd
    have hpos : MustOp.create id ∈ ops → 0 < ops.countP (MustOp.creates id) := fun hm =>
      List.countP_pos_iff.mpr ⟨_, hm, by simp [MustOp.creates]⟩
    cases hl : env.lookup id with
    | none =>
      simp only [hl, createdCount, finishedCount] at hc hd
      exact ⟨by omega, by omega, fun hm => absurd (hpos hm) (by omega)⟩
    | some s =>
      cases s with
      | live => exact absurd (lookup_live_any hl) (by simp [hfin])
      | moved =>
        simp only [hl, createdCount, finishedCount] at hc hd
        exact ⟨by omega, by omega, fun _ => .inl rfl⟩
      | consumed =>
        simp only [hl, createdCount, finishedCount] at hc hd
        exact ⟨by omega, by omega, fun _ => .inr rfl⟩

end SAL.Oracle.Batch
