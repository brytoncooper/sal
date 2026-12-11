import SAL.Oracle.BatchMust
import SAL.Oracle.BatchFlow

/-!
# Phase 1.1.1 batch checker: disjoint field-path MVS aliasing

`mvs <access>:<path> ...` with `<access>` one of `read|edit|take` and `<path>` dot-separated
segments (`bank.low`). SAL has no partial moves: `take` always moves a whole root variable
(`sal-core/src/checker/calls.rs:172-182,247`), so a dotted `take:a.b` faults `partialMove`, and
`take:a` conflicts with every other access rooted at `a`. Between `read`/`edit` arguments, two
paths conflict iff one is a segment-prefix of (or equal to) the other and at least one is an
`edit`; sibling fields stay disjoint. Importing this module also brings the `must`, `secret`,
and `effect` checkers into scope.
-/

namespace SAL.Oracle.Batch

inductive Access where
  | read | edit | take
  deriving DecidableEq, Repr

/-- `edit` and `take` demand exclusive access; `read` is shared. -/
def Access.writes : Access → Bool
  | .read => false
  | .edit | .take => true

structure PathArg where
  access : Access
  path : List String
  deriving DecidableEq, Repr

/-- `take` only applies to a whole root variable. -/
def PathArg.valid (x : PathArg) : Bool := x.access != .take || x.path.length == 1

/-- Segment-prefix overlap: one path is a prefix of, or equal to, the other. -/
def pathOverlap (a b : List String) : Bool := a.isPrefixOf b || b.isPrefixOf a

/-- A `take` claims the whole root; otherwise field paths are compared segment-wise. -/
def PathArg.conflicts (x y : PathArg) : Bool :=
  if x.access = .take ∨ y.access = .take then x.path.head? == y.path.head?
  else (x.access.writes || y.access.writes) && pathOverlap x.path y.path

/-- Some pair of distinct arguments conflicts. -/
def anyConflict : List PathArg → Bool
  | [] => false
  | x :: rest => rest.any x.conflicts || anyConflict rest

/-- `partialMove` for a dotted `take`, else `aliasConflict` if any two arguments alias. -/
def mvsCheck (args : List PathArg) : Except String Unit :=
  if !args.all PathArg.valid then .error "partialMove"
  else if anyConflict args then .error "aliasConflict"
  else .ok ()

private def parseAccess : String → Except String Access
  | "read" => .ok .read
  | "edit" => .ok .edit
  | "take" => .ok .take
  | _ => .error "invalidQuery"

private def parsePathArg (token : String) : Except String PathArg := do
  match token.splitOn ":" with
  | [kind, path] =>
      let segments := path.splitOn "."
      if segments.any (·.isEmpty) then throw "invalidQuery"
      pure ⟨← parseAccess kind, segments⟩
  | _ => throw "invalidQuery"

/-- `OK:1` when every `take` is a root and no two arguments alias. -/
def mvsQuery (args : List String) : Except String String := do
  if args.isEmpty then throw "invalidQuery"
  mvsCheck (← args.mapM parsePathArg)
  pure "1"

theorem isPrefixOf_self (a : List String) : a.isPrefixOf a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [List.isPrefixOf, ih]

theorem isPrefixOf_append (p q : List String) : p.isPrefixOf (p ++ q) = true := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem pathOverlap_refl (a : List String) : pathOverlap a a = true := by
  simp [pathOverlap, isPrefixOf_self]

theorem pathOverlap_symm (a b : List String) : pathOverlap a b = pathOverlap b a := by
  unfold pathOverlap
  exact Bool.or_comm _ _

theorem PathArg.conflicts_symm (x y : PathArg) : x.conflicts y = y.conflicts x := by
  unfold PathArg.conflicts
  by_cases hx : x.access = .take <;> by_cases hy : y.access = .take <;>
    simp [hx, hy, pathOverlap_symm, Bool.or_comm] <;> exact BEq.comm

theorem PathArg.valid_take (p : List String) : PathArg.valid ⟨.take, p⟩ = (p.length == 1) := by
  simp [PathArg.valid]

end SAL.Oracle.Batch
