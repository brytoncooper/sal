import SAL.Oracle.BatchChecker

/-!
# Correctness of the batch MVS aliasing checker

`anyConflict` is exactly pairwise non-conflict, `mvsCheck` accepts exactly the valid, pairwise
non-aliasing argument lists, nested descendants of distinct siblings never overlap, and a root
`take` conflicts with every access below its root (no partial moves).
-/

namespace SAL.Oracle.Batch

theorem anyConflict_eq_false_iff (args : List PathArg) :
    anyConflict args = false ↔ args.Pairwise (fun x y => x.conflicts y = false) := by
  induction args with
  | nil => simp [anyConflict]
  | cons x rest ih => simp [anyConflict, List.pairwise_cons, ih]

theorem mvsCheck_ok_iff (args : List PathArg) :
    mvsCheck args = .ok () ↔
      (∀ x ∈ args, x.valid = true) ∧ args.Pairwise (fun x y => x.conflicts y = false) := by
  rw [← anyConflict_eq_false_iff, ← List.all_eq_true]
  cases hv : args.all PathArg.valid <;> cases hc : anyConflict args <;> simp [mvsCheck, hv, hc]

/-- Descendants of two distinct siblings `p.a…` and `p.b…` never overlap. -/
theorem nested_paths_disjoint (p q1 q2 : List String) {a b : String} (h : a ≠ b) :
    pathOverlap (p ++ [a] ++ q1) (p ++ [b] ++ q2) = false := by
  induction p with
  | nil => simp [pathOverlap, List.isPrefixOf, h, Ne.symm h]
  | cons x xs ih => simpa [pathOverlap, List.isPrefixOf] using ih

theorem sibling_paths_disjoint (p : List String) {a b : String} (h : a ≠ b) :
    pathOverlap (p ++ [a]) (p ++ [b]) = false := by
  simpa using nested_paths_disjoint p [] [] h

/-- `read`/`edit` accesses below distinct siblings never conflict. -/
theorem mvs_disjoint_accepts_siblings (p q1 q2 : List String) {a b : String} (h : a ≠ b)
    {x y : Access} (hx : x ≠ .take) (hy : y ≠ .take) :
    PathArg.conflicts ⟨x, p ++ [a] ++ q1⟩ ⟨y, p ++ [b] ++ q2⟩ = false := by
  have hd := nested_paths_disjoint p q1 q2 h
  simp only [List.append_assoc, List.singleton_append] at hd
  simp [PathArg.conflicts, hx, hy, hd]

/-- A root `take` conflicts with every access rooted at the same variable, siblings included. -/
theorem mvs_take_conflicts_with_sibling_field (r : String) (y : Access) (q : List String) :
    PathArg.conflicts ⟨.take, [r]⟩ ⟨y, r :: q⟩ = true := by
  simp [PathArg.conflicts]

/-- A dotted `take` is never valid: SAL has no partial moves. -/
theorem mvs_take_dotted_invalid (r s : String) (q : List String) :
    PathArg.valid ⟨.take, r :: s :: q⟩ = false := by
  simp [PathArg.valid]

theorem mvs_rejects_prefix_overlap (p q : List String) {x y : Access} (hx : x = .edit)
    (hy : y ≠ .take) : PathArg.conflicts ⟨x, p⟩ ⟨y, p ++ q⟩ = true := by
  subst hx
  simp [PathArg.conflicts, hy, Access.writes, pathOverlap, isPrefixOf_append]

theorem mvs_reads_never_conflict (p q : List String) :
    PathArg.conflicts ⟨.read, p⟩ ⟨.read, q⟩ = false := by
  simp [PathArg.conflicts, Access.writes]

/-- `edit:bank.low edit:bank.high` is accepted. -/
example : mvsCheck [⟨.edit, ["bank", "low"]⟩, ⟨.edit, ["bank", "high"]⟩] = .ok () := rfl

/-- `edit:bank.low read:bank` is rejected. -/
example : mvsCheck [⟨.edit, ["bank", "low"]⟩, ⟨.read, ["bank"]⟩] = .error "aliasConflict" := rfl

/-- `take:bank.low edit:bank.high` is a partial move. -/
example : mvsCheck [⟨.take, ["bank", "low"]⟩, ⟨.edit, ["bank", "high"]⟩] =
    .error "partialMove" := rfl

/-- `take:bank read:bank.high` is rejected: the take claims the whole root. -/
example : mvsCheck [⟨.take, ["bank"]⟩, ⟨.read, ["bank", "high"]⟩] = .error "aliasConflict" := rfl

end SAL.Oracle.Batch
