import SAL.Unified.Artifact

namespace SAL.Unified

theorem ArtifactConforms.same_contract_ty_eq {codec : ContractCodec} {c : Sace.Contract}
    {a b : CompiledArtifact} (ha : ArtifactConforms codec c a)
    (hb : ArtifactConforms codec c b) : a.ty = b.ty :=
  codec.tyId_inj (ha.1.trans hb.1.symm)

theorem ArtifactConforms.effect_in_declared {codec : ContractCodec} {c : Sace.Contract}
    {a : CompiledArtifact} (h : ArtifactConforms codec c a) {es : List Effect}
    (hEffs : c.effects = es.map codec.effId) {e : Effect} (he : e ∈ a.budget) : e ∈ es := by
  have hMem := h.effect_declared he
  rw [hEffs, List.mem_map] at hMem
  obtain ⟨e', he', hEq⟩ := hMem
  exact codec.effId_inj hEq ▸ he'

/-- Injective encoding of SAL nominal strings into `Nat` via codepoints and `encodeNats`. -/
def encodeString (s : String) : Nat :=
  encodeNats (s.toList.map Char.toNat)

theorem encodeString_injective : Function.Injective encodeString := by
  intro s₁ s₂ h
  have hMap := encodeNats_injective h
  have hList : s₁.toList = s₂.toList := by
    generalize s₁.toList = l₁, s₂.toList = l₂ at hMap ⊢
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hMap
    | cons c₁ cs₁ ih =>
      cases l₂ with
      | nil => simp at hMap
      | cons c₂ cs₂ =>
        simp only [List.map_cons, List.cons.injEq] at hMap
        rw [Char.toNat_inj.mp hMap.1, ih cs₂ hMap.2]
  exact String.ext hList

/-- Canonical injective encoding of every SAL `Ty` into `Sace.TypeId`. -/
def encodeTy : Ty → Sace.TypeId
  | .i64 => pair 0 0
  | .bool => pair 1 0
  | .unit => pair 2 0
  | .unitTy name base => pair 3 (pair (encodeString name) (encodeTy base))
  | .mustTy name => pair 4 (encodeString name)
  | .secretTy inner => pair 5 (encodeTy inner)

theorem encodeTy_injective : Function.Injective encodeTy := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | i64 => cases t₂ <;> first | rfl | exact absurd (pair_injective h).1 (by decide)
  | bool => cases t₂ <;> first | rfl | exact absurd (pair_injective h).1 (by decide)
  | unit => cases t₂ <;> first | rfl | exact absurd (pair_injective h).1 (by decide)
  | unitTy n₁ b₁ ih =>
    cases t₂ with
    | unitTy n₂ b₂ =>
      obtain ⟨hName, hBase⟩ := pair_injective (pair_injective h).2
      rw [encodeString_injective hName, ih hBase]
    | _ => exact absurd (pair_injective h).1 (by decide)
  | mustTy n₁ =>
    cases t₂ with
    | mustTy n₂ => rw [encodeString_injective (pair_injective h).2]
    | _ => exact absurd (pair_injective h).1 (by decide)
  | secretTy i₁ ih =>
    cases t₂ with
    | secretTy i₂ => rw [ih (pair_injective h).2]
    | _ => exact absurd (pair_injective h).1 (by decide)

/-- Canonical injective encoding of every SAL `Effect` into `Sace.EffectId`. -/
def encodeEffect : Effect → Sace.EffectId
  | .alloc => 0
  | .io => 1
  | .log => 2
  | .net => 3
  | .hw => 4
  | .ffi => 5

theorem encodeEffect_injective : Function.Injective encodeEffect := by
  intro e₁ e₂ h
  cases e₁ <;> cases e₂ <;> first | rfl | cases h

/-- Canonical collision-free `ContractCodec` over all SAL types and effects. -/
def canonicalCodec : ContractCodec :=
  ⟨encodeTy, encodeEffect, encodeTy_injective, encodeEffect_injective⟩

end SAL.Unified
