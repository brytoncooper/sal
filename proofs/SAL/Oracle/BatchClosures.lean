import SAL.Oracle.BatchLedger

/-!
# Phase 1.1.3 batch oracle: closure capture rules (`SAL.Phase1.ClosuresModel`)

`capture <read|edit|take> <must> <mutable> <escapes> <aliasedEdit>` (flags `0|1`) decides one
capture of location `0` by closure `0`. The first matching fault wins:
1. `linearCapture`: a `must` value captured by `read`/`edit`. Oracle rule: only a `take`
   moves a `must` into a closure (`captureMust`, `models/sal_closures_machine.qnt`).
2. `immutableEdit`: `edit` of a binding without `let mut`. Oracle rule mirroring sal-core's
   "cannot pass immutable binding as `edit`".
3. `aliasConflict`: the model's `SAL.Phase1.capture` refuses it; with `aliasedEdit`, closure `1`
   already holds a live `edit` capture of location `0`.
4. `captureEscape`: an escaping closure keeps an `edit` borrow. Oracle rule mirroring the
   sal-core closure checker: `read` copies by value and `take` moves, so only `edit` dangles.
An accepted `must` capture then replays `mint`, `captureMust`, `invoke` through `mustStep` and
must end `consumed` (else `ledgerViolation`). Acceptance answers `OK:1`.

`captures <mode>:<closure>:<loc> ...` folds `SAL.Phase1.capture` from the empty environment and
answers `OK:<live captures>` or `aliasConflict`.
-/

namespace SAL.Oracle.Batch

structure CaptureQuery where
  mode : Phase1.CaptureMode
  must : Bool
  mutable : Bool
  escapes : Bool
  aliasedEdit : Bool
  deriving Repr

/-- The live environment: closure `1` holds `edit` on location `0` iff `aliasedEdit`. -/
def CaptureQuery.env (q : CaptureQuery) : List Phase1.Capture :=
  if q.aliasedEdit then [⟨1, 0, .edit⟩] else []

def CaptureQuery.capture (q : CaptureQuery) : Phase1.Capture := ⟨0, 0, q.mode⟩

/-- The model's `must` transfer for a `take` capture: task `0` → closure `0` → consumed. -/
def captureMustConsumes : Bool :=
  match ledgerRun ledgerEmpty [.mint 0 0, .captureMust 0 0 0, .invoke 0 0] with
  | some s => ledgerHolder s.ledger 0 == some .consumed
  | none => false

def captureCheck (q : CaptureQuery) : Except String Unit :=
  if q.must && q.mode != .take then .error "linearCapture"
  else if q.mode == .edit && !q.mutable then .error "immutableEdit"
  else match Phase1.capture q.env q.capture with
    | none => .error "aliasConflict"
    | some _ =>
      if q.escapes && q.mode == .edit then .error "captureEscape"
      else if q.must && !captureMustConsumes then .error "ledgerViolation"
      else .ok ()

private def captureMode : String → Except String Phase1.CaptureMode
  | "read" => .ok .read
  | "edit" => .ok .edit
  | "take" => .ok .take
  | _ => .error "invalidQuery"

private def captureFlag : String → Except String Bool
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error "invalidQuery"

def captureQuery : List String → Except String String
  | [m, must, mutable, escapes, aliased] => do
      captureCheck ⟨← captureMode m, ← captureFlag must, ← captureFlag mutable,
        ← captureFlag escapes, ← captureFlag aliased⟩
      pure "1"
  | _ => .error "invalidQuery"

private def captureArg (token : String) : Except String Phase1.Capture :=
  match token.splitOn ":" with
  | [m, c, l] => match captureMode m, c.toNat?, l.toNat? with
    | .ok m, some c, some l => .ok ⟨c, l, m⟩
    | _, _, _ => .error "invalidQuery"
  | _ => .error "invalidQuery"

def capturesQuery (args : List String) : Except String String := do
  if args.isEmpty then throw "invalidQuery"
  let some env := (← args.mapM captureArg).foldlM Phase1.capture [] | throw "aliasConflict"
  pure (toString env.length)

theorem CaptureQuery.env_exclusive (q : CaptureQuery) : Phase1.Exclusive q.env := by
  unfold CaptureQuery.env Phase1.Exclusive
  split <;> simp_all

theorem captureMustConsumes_true : captureMustConsumes = true := by decide

/-- Every accepted capture is accepted by the model and preserves MVS exclusivity. -/
theorem captureCheck_sound {q : CaptureQuery} (h : captureCheck q = .ok ()) :
    ∃ env', Phase1.capture q.env q.capture = some env' ∧ Phase1.Exclusive env' := by
  unfold captureCheck at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i env' hc
    exact ⟨env', hc, Phase1.closure_capture_exclusivity q.env_exclusive hc⟩

/-- A live `edit` capture of the location rejects every further capture of it. -/
theorem captureCheck_aliased_rejects {q : CaptureQuery} (h : q.aliasedEdit = true) :
    captureCheck q ≠ .ok () := by
  intro ok
  obtain ⟨_, hc, _⟩ := captureCheck_sound ok
  cases q with
  | mk mode _ _ _ _ => cases mode <;> simp_all [CaptureQuery.env, CaptureQuery.capture,
      Phase1.capture, Phase1.canCapture, Phase1.CaptureMode.writes]

end SAL.Oracle.Batch
