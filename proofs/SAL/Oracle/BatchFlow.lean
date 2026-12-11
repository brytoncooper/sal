import SAL.Syntax

/-!
# Phase 1.1.1 batch checker: `Secret<T>` flow and effect budgets

Both checkers reuse `SAL.Effect` and `SAL.Effect.isSink` from `SAL.Syntax`, so the oracle cannot
drift from the core semantics (`sal-core/src/checker/calls.rs:94`).

* `secret <tainted:0|1> <sink>`: sinks `return_secret|return_plain|branch|eq|fmt|pure` or an
  effect `alloc|io|net|log|ffi|hw` (a call with that effect). A tainted value only faults
  `secretLeak` at a leaking sink: an `isSink` effect (`log|net|io|ffi|hw`), a plain return, a
  branch, an equality, or formatting. `return_secret`, `pure`, and `alloc` calls keep it sealed.
* `effect <caller_csv> <callee_csv>`: comma-separated effects (`none` = empty). The callee budget
  must be a subset of the caller's (`SAL.Budget.Within`), else `effectViolation`.
-/

namespace SAL.Oracle.Batch

/-- Where a (possibly `Secret<T>`) value flows. -/
inductive Sink where
  | returnSecret | returnPlain | branch | eq | fmt | pureCall
  | call (effect : Effect)
  deriving DecidableEq, Repr

/-- Effectful calls leak exactly when the effect `isSink`; `pure` and `alloc` calls do not. -/
def Sink.leaks : Sink → Bool
  | .returnSecret | .pureCall => false
  | .call e => e.isSink
  | .returnPlain | .branch | .eq | .fmt => true

def secretFlowOk (tainted : Bool) (sink : Sink) : Bool := !(tainted && sink.leaks)

private def parseEffect : String → Except String Effect
  | "alloc" => .ok .alloc
  | "io" => .ok .io
  | "net" => .ok .net
  | "log" => .ok .log
  | "ffi" => .ok .ffi
  | "hw" => .ok .hw
  | _ => .error "invalidQuery"

private def parseSink : String → Except String Sink
  | "return_secret" => .ok .returnSecret
  | "return_plain" => .ok .returnPlain
  | "branch" => .ok .branch
  | "eq" => .ok .eq
  | "fmt" => .ok .fmt
  | "pure" => .ok .pureCall
  | other => .call <$> parseEffect other

private def parseTaint : String → Except String Bool
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error "invalidQuery"

def secretQuery : List String → Except String String
  | [tainted, sink] => do
      if secretFlowOk (← parseTaint tainted) (← parseSink sink) then pure "1"
      else throw "secretLeak"
  | _ => throw "invalidQuery"

private def parseEffects (csv : String) : Except String (List Effect) :=
  if csv == "none" then .ok [] else (csv.splitOn ",").mapM parseEffect

/-- Every callee effect is in the caller's budget. -/
def effectAllowed (caller callee : List Effect) : Bool := callee.all (caller.contains ·)

def effectQuery : List String → Except String String
  | [caller, callee] => do
      if effectAllowed (← parseEffects caller) (← parseEffects callee) then pure "1"
      else throw "effectViolation"
  | _ => throw "invalidQuery"

theorem secret_untainted_ok (sink : Sink) : secretFlowOk false sink = true := rfl

theorem secret_return_secret_ok (t : Bool) : secretFlowOk t .returnSecret = true := by
  simp [secretFlowOk, Sink.leaks]

/-- Exact parity with the core rule: for a copyable argument type, the effect call is accepted
iff `SAL.Effect.accepts` admits it. -/
theorem secret_call_parity (e : Effect) {ty : Ty} (hc : ty.copyable = true) :
    secretFlowOk ty.secret (.call e) = e.accepts ty := by
  simp [secretFlowOk, Sink.leaks, Effect.accepts, hc, Bool.and_comm]

theorem secret_tainted_call_iff (e : Effect) : secretFlowOk true (.call e) = !e.isSink := by
  simp [secretFlowOk, Sink.leaks]

/-- `secret 1 hw` leaks; `secret 1 alloc` and `secret 1 pure` stay sealed. -/
example : secretFlowOk true (.call .hw) = false := rfl
example : secretFlowOk true (.call .alloc) = true := rfl
example : secretFlowOk true .pureCall = true := rfl

theorem effectAllowed_iff (caller callee : List Effect) :
    effectAllowed caller callee = true ↔ Budget.Within callee caller := by
  simp [effectAllowed, Budget.Within]

theorem effectAllowed_refl (es : List Effect) : effectAllowed es es = true :=
  (effectAllowed_iff es es).mpr fun _ h => h

theorem effectAllowed_none (caller : List Effect) : effectAllowed caller [] = true := rfl

theorem effectAllowed_trans {a b c : List Effect} (hab : effectAllowed a b = true)
    (hbc : effectAllowed b c = true) : effectAllowed a c = true :=
  (effectAllowed_iff a c).mpr fun e h =>
    (effectAllowed_iff a b).mp hab e ((effectAllowed_iff b c).mp hbc e h)

end SAL.Oracle.Batch
