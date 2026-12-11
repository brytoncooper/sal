import SAL.Phase1.ClosuresCancel

/-!
# Phase 1.1.3 batch oracle: linear `must` holders (`SAL.Phase1.ClosuresModel`)

`must_ledger <r> <action> ...` replays `SAL.Phase1.mustStep` from the empty state and answers
the final holder of resource `r`: `OK:1` task, `2` closure, `3` transit, `4` consumed,
`5` finalized. Actions (decimal operands):
* `mint:r:t`, `consume:r:t`: mint into, or consume from, task `t`.
* `send:r:s:d`, `deliver:r:s:d`: hand `r` from task `s` into transit, then to task `d`.
* `capture:r:t:c`: `captureMust`, task `t` → closure `c` (a `take` capture of a `must`).
* `invoke:r:c`: invoking the single-use closure `c` consumes `r`.
* `cancel:t:c`: cancel task `t` and closure `c`; every other task is live, the heir is
  `finalized`.
Faults: `illegalTransfer` (the model refuses a step), `unknownId` (`r` was never minted).
-/

namespace SAL.Oracle.Batch

def ledgerEmpty : Phase1.MustState := ⟨[], []⟩

/-- Replay actions through the model's `mustStep`; `none` at the first refused step. -/
def ledgerRun (s : Phase1.MustState) : List Phase1.MustAction → Option Phase1.MustState
  | [] => some s
  | a :: rest => (Phase1.mustStep s a).bind (ledgerRun · rest)

def ledgerHolder (l : Phase1.Ledger) (r : Nat) : Option Phase1.Holder :=
  (l.find? (·.1 == r)).map (·.2)

def ledgerHolderCode : Phase1.Holder → Nat
  | .task _ => 1
  | .closure _ => 2
  | .transit _ _ => 3
  | .consumed => 4
  | .finalized => 5

/-- Cancel task `t` and closure `c`; orphaned resources are finalized. -/
def ledgerCancel (t c : Nat) : Phase1.Cancel :=
  { doomed := (· == t), doomedClosure := (· == c), live := (· != t), heir := .finalized }

private def ledgerNat (token : String) : Except String Nat :=
  match token.toNat? with
  | some n => .ok n
  | none => .error "invalidQuery"

private def ledgerAction (token : String) : Except String Phase1.MustAction := do
  let parts := token.splitOn ":"
  match parts.head?, ← (parts.drop 1).mapM ledgerNat with
  | some "mint", [r, t] => pure (.mint r t)
  | some "send", [r, s, d] => pure (.send r s d)
  | some "deliver", [r, s, d] => pure (.deliver r s d)
  | some "capture", [r, t, c] => pure (.captureMust r t c)
  | some "consume", [r, t] => pure (.consume r t)
  | some "invoke", [r, c] => pure (.invoke r c)
  | some "cancel", [t, c] => pure (.cancel (ledgerCancel t c))
  | _, _ => throw "invalidQuery"

/-- `OK:<holder code of r>` after replaying every action. -/
def mustLedgerQuery : List String → Except String String
  | r :: actions@(_ :: _) => do
      let r ← ledgerNat r
      let some s := ledgerRun ledgerEmpty (← actions.mapM ledgerAction) | throw "illegalTransfer"
      let some h := ledgerHolder s.ledger r | throw "unknownId"
      pure (toString (ledgerHolderCode h))
  | _ => .error "invalidQuery"

/-- Every replayed state is conserved: each minted `must` has exactly one ledger entry. -/
theorem ledgerRun_conserved {s s' : Phase1.MustState} {as : List Phase1.MustAction}
    (h : Phase1.Conserved s) (run : ledgerRun s as = some s') : Phase1.Conserved s' := by
  induction as generalizing s with
  | nil => cases run; exact h
  | cons a rest ih =>
    simp only [ledgerRun, Option.bind_eq_some_iff] at run
    obtain ⟨mid, step, rest⟩ := run
    exact ih (Phase1.cancel_preserves_must_conservation h step) rest

theorem ledgerEmpty_conserved : Phase1.Conserved ledgerEmpty := ⟨rfl, List.nodup_nil⟩

/-- Task → closure → consumed: `captureMust` then `invoke` consumes the resource once. -/
theorem ledger_capture_invoke_consumes :
    (ledgerRun ledgerEmpty [.mint 0 0, .captureMust 0 0 7, .invoke 0 7]).map
      (ledgerHolder ·.ledger 0) = some (some .consumed) := by decide

/-- After `captureMust`, the task no longer holds the resource: consuming it there is refused. -/
theorem ledger_capture_then_task_consume_refused :
    ledgerRun ledgerEmpty [.mint 0 0, .captureMust 0 0 7, .consume 0 0] = none := by decide

/-- A captured `must` cannot be consumed twice by re-invoking its closure. -/
theorem ledger_double_invoke_refused :
    ledgerRun ledgerEmpty [.mint 0 0, .captureMust 0 0 7, .invoke 0 7, .invoke 0 7] = none := by
  decide

/-- Cancelling a closure's task hands its captured `must` to the heir, never losing it. -/
theorem ledger_cancel_finalizes_capture :
    (ledgerRun ledgerEmpty [.mint 0 0, .captureMust 0 0 7, .cancel (ledgerCancel 0 7)]).map
      (ledgerHolder ·.ledger 0) = some (some .finalized) := by decide

end SAL.Oracle.Batch
