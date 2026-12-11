import SAL.Oracle.BatchMust

/-!
# Invariant for the batch `must` checker

`MustInv env cr fin`: for every id, the environment state agrees with how many times the trace so
far created (`cr`) and finished (`fin`, via `take`/`consume`) that id. Every successful
`mustStep`, hence every successful fold, preserves it.
-/

namespace SAL.Oracle.Batch

def MustOp.creates (id : String) : MustOp → Bool
  | .create x => x == id
  | _ => false

def MustOp.finishes (id : String) : MustOp → Bool
  | .take x | .consume x => x == id
  | _ => false

/-- Creations an id in state `s` has seen. -/
def createdCount : Option MustState → Nat
  | none => 0
  | some _ => 1

/-- Finishes an id in state `s` has seen. -/
def finishedCount : Option MustState → Nat
  | some .moved | some .consumed => 1
  | _ => 0

/-- `env` agrees with the per-id creation/finish counts `cr`/`fin` of the trace so far. -/
def MustInv (env : MustEnv) (cr fin : String → Nat) : Prop :=
  ∀ id, cr id = createdCount (env.lookup id) ∧ fin id = finishedCount (env.lookup id)

theorem find?_filter_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (hpq : ∀ a, p a = true → q a = true) : (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hq : q a <;> cases hp : p a <;> simp_all

theorem MustEnv.lookup_set_ne (env : MustEnv) {x id : String} (s : MustState) (h : x ≠ id) :
    (env.set x s).lookup id = env.lookup id := by
  have key := find?_filter_of_imp (fun a : String × MustState => a.1 == id) (fun a => a.1 != x)
    env (fun a ha => by simp only [beq_iff_eq, bne_iff_ne] at ha ⊢; rw [ha]; exact Ne.symm h)
  have hne : (x == id) = false := by simpa using h
  simp only [MustEnv.lookup, MustEnv.set, List.find?_cons, hne, key]

theorem mustInv_set {env : MustEnv} {cr fin : String → Nat} (hinv : MustInv env cr fin)
    {x : String} {s : MustState} {dc df : Nat}
    (hx : cr x + dc = createdCount (some s) ∧ fin x + df = finishedCount (some s)) :
    MustInv (env.set x s) (fun id => cr id + if x = id then dc else 0)
      (fun id => fin id + if x = id then df else 0) := by
  intro id
  by_cases h : x = id
  · subst h; simpa [MustEnv.lookup_set] using hx
  · simpa [h, MustEnv.lookup_set_ne env s h] using hinv id

theorem mustInv_step {env env' : MustEnv} {cr fin : String → Nat} {op : MustOp}
    (hinv : MustInv env cr fin) (h : mustStep env op = .ok env') :
    MustInv env' (fun id => cr id + if op.creates id then 1 else 0)
      (fun id => fin id + if op.finishes id then 1 else 0) := by
  cases op with
  | create x =>
    have hx := hinv x
    cases hl : env.lookup x with
    | none =>
      simp only [mustStep, hl] at h; cases h
      rw [hl] at hx
      simpa [MustOp.creates, MustOp.finishes] using mustInv_set (x := x) (s := .live) (dc := 1)
        (df := 0) hinv (by simp [hx, createdCount, finishedCount])
    | some s => cases s <;> simp [mustStep, hl] at h
  | use x => simp [mustStep] at h
  | dropRval => simp [mustStep] at h
  | take x | consume x =>
    simp only [mustStep, finishAs] at h
    split at h
    · rename_i hl; cases h
      have hx := hinv x; rw [hl] at hx
      simpa [MustOp.creates, MustOp.finishes] using mustInv_set (x := x) (dc := 0) (df := 1)
        hinv (by simp [hx, createdCount, finishedCount])
    · cases h

theorem mustInv_fold {ops : List MustOp} {env env' : MustEnv} {cr fin : String → Nat}
    (hinv : MustInv env cr fin) (h : ops.foldlM mustStep env = .ok env') :
    MustInv env' (fun id => cr id + ops.countP (MustOp.creates id))
      (fun id => fin id + ops.countP (MustOp.finishes id)) := by
  induction ops generalizing env cr fin with
  | nil => simp only [List.foldlM_nil] at h; cases h; simpa using hinv
  | cons op rest ih =>
    simp only [List.foldlM_cons] at h
    cases hs : mustStep env op with
    | error e => simp [hs, bind, Except.bind] at h
    | ok e1 =>
      simp only [hs, bind, Except.bind] at h
      have step := ih (mustInv_step hinv hs) h
      intro id
      obtain ⟨h1, h2⟩ := step id
      simp only [List.countP_cons] at h1 h2 ⊢
      constructor <;> omega

end SAL.Oracle.Batch
