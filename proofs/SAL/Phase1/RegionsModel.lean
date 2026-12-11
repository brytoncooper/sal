/-!
# Phase 1.0.1: task-scoped symbolic memory regions

`scratch` regions are owned by their task; `result` regions are caller-owned and `task_scope`
regions parent-owned, so both outlive the creating child. A reference may only flow to a task
that its region's owner encloses. Mirrors `models/sal_closures_scopes.qnt`.
-/

namespace SAL.Phase1

inductive RegionKind where
  | scratch | result | taskScope
  deriving DecidableEq, Repr

structure Region where
  task : Nat
  kind : RegionKind
  deriving DecidableEq, Repr

/-- Static structured-concurrency tree: a child is strictly deeper than its parent. -/
structure TaskTree where
  parent : Nat → Option Nat
  depth : Nat → Nat
  nested : ∀ c p, parent c = some p → depth p < depth c

/-- The scope that owns a region (`none`: outlives every task). -/
def TaskTree.owner (T : TaskTree) (r : Region) : Option Nat :=
  match r.kind with
  | .scratch => some r.task
  | .result => T.parent r.task
  | .taskScope => T.parent r.task

inductive TaskTree.Ancestor (T : TaskTree) : Nat → Nat → Prop where
  | refl : T.Ancestor t t
  | up : T.parent t = some p → T.Ancestor a p → T.Ancestor a t

/-- A region owned by `o` outlives task `h` when `o` encloses `h` (or `o` is the outer world). -/
def TaskTree.Outlives (T : TaskTree) (o : Option Nat) (h : Nat) : Prop :=
  ∀ a, o = some a → T.Ancestor a h

structure RegionState where
  region : Nat → Option Region
  refs : List (Nat × Nat)
  reclaimed : Nat → Bool

/-- An allocation is live while its owning scope has not been reclaimed. Liveness is derived
    from one flag per scope, so reclaiming a scope frees all its regions in O(1). -/
def RegionState.Live (T : TaskTree) (s : RegionState) (a : Nat) : Prop :=
  ∃ r, s.region a = some r ∧ ∀ o, T.owner r = some o → s.reclaimed o = false

/-- Reclamation is structured: a scope is reclaimed only after its children. -/
def Structured (T : TaskTree) (s : RegionState) : Prop :=
  ∀ c p, T.parent c = some p → s.reclaimed p = true → s.reclaimed c = true

/-- Every reference is held by a live task and points into a region that outlives it. -/
def RefsSafe (T : TaskTree) (s : RegionState) : Prop :=
  ∀ h a, (h, a) ∈ s.refs → s.reclaimed h = false ∧ ∃ r, s.region a = some r ∧ T.Outlives (T.owner r) h

def allocate (s : RegionState) (a t : Nat) (k : RegionKind) : RegionState :=
  { s with region := fun x => if x = a then some ⟨t, k⟩ else s.region x, refs := (t, a) :: s.refs }

def share (s : RegionState) (dst a : Nat) : RegionState := { s with refs := (dst, a) :: s.refs }

/-- Reclaim task scope `t`: one flag flip plus dropping the references its frames held. -/
def reclaim (s : RegionState) (t : Nat) : RegionState :=
  { s with refs := s.refs.filter (fun e => e.1 != t), reclaimed := fun x => x == t || s.reclaimed x }

theorem owner_outlives_creator (T : TaskTree) (t : Nat) (k : RegionKind) :
    T.Outlives (T.owner ⟨t, k⟩) t := by
  intro o ho
  cases k with
  | scratch => cases ho; exact .refl
  | result => exact .up ho .refl
  | taskScope => exact .up ho .refl

/-- Allocating a fresh region in a live task keeps every reference safe. -/
theorem allocate_safe {T : TaskTree} {s : RegionState} {a t : Nat} (k : RegionKind)
    (safe : RefsSafe T s) (fresh : s.region a = none) (alive : s.reclaimed t = false) :
    RefsSafe T (allocate s a t k) := by
  intro h b mem
  rcases List.mem_cons.mp mem with e | mem
  · cases e
    exact ⟨alive, _, by simp [allocate], owner_outlives_creator T t k⟩
  · obtain ⟨notRec, r, hr, out⟩ := safe h b mem
    have : b ≠ a := fun e => by subst e; simp [fresh] at hr
    exact ⟨notRec, r, by simp [allocate, this, hr], out⟩

/-- The escape check: a reference only flows to a live task its region outlives. -/
theorem share_safe {T : TaskTree} {s : RegionState} {dst a : Nat} {r : Region}
    (safe : RefsSafe T s) (hr : s.region a = some r) (alive : s.reclaimed dst = false)
    (out : T.Outlives (T.owner r) dst) : RefsSafe T (share s dst a) := by
  intro h b mem
  rcases List.mem_cons.mp mem with e | mem
  · cases e
    exact ⟨alive, r, hr, out⟩
  · exact safe h b mem

end SAL.Phase1
