import SAL.Sace.Cache

namespace SAL.Sace

/-- The fresh compilation of every live entry, viewed as a map of artifacts by symbol ID. -/
def fullArtifacts {Artifact : Type} (emit : ContentKey → Artifact)
    (repo : Repo) (id : SymId) : Option Artifact :=
  match repo.lookup id with
  | some sym => if sym.id = id then compileFresh emit repo sym else none
  | none => none

/-- Apply just the work set to the previous artifact map. -/
def incrementalArtifacts {Artifact : Type} (emit : ContentKey → Artifact)
    (cache : Cache Artifact) (previous : SymId → Option Artifact)
    (oldRepo newRepo : Repo) (edited : List SymId) (id : SymId) : Option Artifact :=
  if id ∈ workSet oldRepo newRepo edited then (compileAt emit cache newRepo id).1 else previous id

theorem incremental_artifacts_eq_full {Artifact : Type} {emit : ContentKey → Artifact}
    {cache : Cache Artifact} (sound : cache.Sound emit) {oldRepo newRepo : Repo}
    {edited : List SymId} (covered : EditCovered oldRepo newRepo edited)
    (index : newRepo.IndexExact) :
    incrementalArtifacts emit cache (fullArtifacts emit oldRepo) oldRepo newRepo edited =
      fullArtifacts emit newRepo := by
  funext id
  by_cases planned : id ∈ workSet oldRepo newRepo edited
  · rw [incrementalArtifacts, ite_eq_left planned]
    cases found : newRepo.lookup id with
    | none => simp [compileAt, fullArtifacts, found]
    | some sym =>
      by_cases key : sym.id = id
      · simpa [compileAt, fullArtifacts, found, key] using
          (cache_reuse_preserves_semantics sound newRepo sym).1
      · simp [compileAt, fullArtifacts, found, key]
  · rw [incrementalArtifacts, ite_eq_right planned]
    obtain ⟨sameLookup, sameKey⟩ := inputs_outside covered index planned
    cases found : newRepo.lookup id with
    | none => simp [fullArtifacts, ← sameLookup, found]
    | some sym => simp [fullArtifacts, ← sameLookup, found, compileFresh, sameKey sym found]

end SAL.Sace
