import SAL.Sace.Impact

namespace SAL.Sace

/-- The outer option is a hit. The inner option records success or rejection. -/
abbrev Cache (Artifact : Type) := ContentKey → Option (Option Artifact)

def compileInput {Artifact : Type} (emit : ContentKey → Artifact) (key : ContentKey) :
    Option Artifact :=
  if checkInput key then some (emit key) else none

def Cache.Sound {Artifact : Type} (cache : Cache Artifact)
    (emit : ContentKey → Artifact) : Prop :=
  ∀ key result, cache key = some result → result = compileInput emit key

def Cache.insert {Artifact : Type} (cache : Cache Artifact) (key : ContentKey)
    (result : Option Artifact) : Cache Artifact :=
  fun query => if query = key then some result else cache query

theorem Cache.sound_insert {Artifact : Type} {cache : Cache Artifact}
    {emit : ContentKey → Artifact} {key : ContentKey} {result : Option Artifact}
    (sound : cache.Sound emit) (correct : result = compileInput emit key) :
    (cache.insert key result).Sound emit := by
  intro query stored hit
  by_cases same : query = key
  · subst query
    simpa [Cache.insert, correct] using hit.symm
  · exact sound query stored (by simpa [Cache.insert, same] using hit)

def compileFresh {Artifact : Type} (emit : ContentKey → Artifact)
    (repo : Repo) (sym : Symbol) : Option Artifact :=
  if sym.refs = sym.body.refs then compileInput emit (contentKey repo.contracts sym) else none

/-- The second component counts fresh checker/compile invocations. A rejected body is cacheable. -/
def compileCached {Artifact : Type} (emit : ContentKey → Artifact)
    (cache : Cache Artifact) (repo : Repo) (sym : Symbol) : Option Artifact × Nat :=
  if sym.refs = sym.body.refs then
    let key := contentKey repo.contracts sym
    match cache key with
    | some result => (result, 0)
    | none => (compileInput emit key, 1)
  else (none, 0)

def compileAt {Artifact : Type} (emit : ContentKey → Artifact)
    (cache : Cache Artifact) (repo : Repo) (id : SymId) : Option Artifact × Nat :=
  match repo.lookup id with
  | some sym => if sym.id = id then compileCached emit cache repo sym else (none, 0)
  | none => (none, 0)

/-- A missing result removes the old artifact. Only planned IDs are emitted or removed. -/
def compileWorkSet {Artifact : Type} (emit : ContentKey → Artifact) (cache : Cache Artifact)
    (oldRepo newRepo : Repo) (edited : List SymId) : List (SymId × (Option Artifact × Nat)) :=
  (workSet oldRepo newRepo edited).toList.map fun id => (id, compileAt emit cache newRepo id)

theorem compileWorkSet_count {Artifact : Type} (emit : ContentKey → Artifact)
    (cache : Cache Artifact) (oldRepo newRepo : Repo) (edited : List SymId) :
    (compileWorkSet emit cache oldRepo newRepo edited).length =
      (workSet oldRepo newRepo edited).size := by
  simp [compileWorkSet, Std.TreeSet.length_toList]

theorem cache_reuse_preserves_semantics {Artifact : Type} {emit : ContentKey → Artifact}
    {cache : Cache Artifact} (sound : cache.Sound emit) (repo : Repo) (sym : Symbol) :
    (compileCached emit cache repo sym).1 = compileFresh emit repo sym ∧
      ((compileCached emit cache repo sym).2 = 1 ↔
        sym.refs = sym.body.refs ∧ cache (contentKey repo.contracts sym) = none) := by
  by_cases complete : sym.refs = sym.body.refs
  · cases hit : cache (contentKey repo.contracts sym) with
    | none => simp [compileCached, compileFresh, complete, hit]
    | some result => simp [compileCached, compileFresh, complete, hit, sound _ _ hit]
  · simp [compileCached, compileFresh, complete]

/-- The plan with reuse has the same artifacts as the plan with an empty cache. -/
theorem compileWorkSet_artifacts {Artifact : Type} {emit : ContentKey → Artifact}
    {cache : Cache Artifact} (sound : cache.Sound emit)
    (oldRepo newRepo : Repo) (edited : List SymId) :
    (compileWorkSet emit cache oldRepo newRepo edited).map (fun (id, result, _) => (id, result)) =
      (compileWorkSet emit (fun _ => none) oldRepo newRepo edited).map
        (fun (id, result, _) => (id, result)) := by
  simp only [compileWorkSet, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro id _
  cases found : newRepo.lookup id with
  | none => simp [compileAt, found]
  | some sym =>
    by_cases key : sym.id = id
    · simp only [compileAt, found, key, ite_true]
      rw [(cache_reuse_preserves_semantics sound newRepo sym).1,
        (cache_reuse_preserves_semantics (cache := fun _ => none)
          (fun _ _ hit => by cases hit) newRepo sym).1]
    · simp [compileAt, found, key]

end SAL.Sace
