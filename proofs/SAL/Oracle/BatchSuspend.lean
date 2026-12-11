import SAL.Phase1.SuspendPoly

/-!
# Phase 1.1.3 batch oracle: `may_suspend` and higher-order effects (`SAL.Phase1.SuspendPoly`)

Signatures are comma-separated events from `suspend,io,log,net,alloc`, or `none`. Replies
encode a signature as a mask: `suspend`=1, `io`=2, `log`=4, `net`=8, `alloc`=16.
* `inst_sig <ho> <cb>`: `OK:<mask of SAL.Phase1.instSig>`, i.e. `sig(ho) ∪ sig(cb)`.
* `well_signed <caller> <ho> <cb>`: the program whose function `0` (declared `caller`) runs
  `callHo 1 2`, whose higher-order function `1` performs `ho` then invokes its callback, and
  whose callback `2` performs `cb`. The model's `WellSigned` (decided by `wellSignedOn`, proved
  equivalent) answers `OK:<instSig mask>`; otherwise `suspendViolation` when the caller omits
  a required `suspend`, else `effectViolation`.
-/

namespace SAL.Oracle.Batch

/-- Every event, in mask-bit order. -/
def suspendEvents : List Phase1.Event :=
  [.suspend, .effect .io, .effect .log, .effect .net, .effect .alloc]

theorem mem_suspendEvents (ev : Phase1.Event) : ev ∈ suspendEvents := by
  rcases ev with _ | e <;> (try cases e) <;> simp [suspendEvents]

def suspendBit : Phase1.Event → Nat
  | .suspend => 0
  | .effect .io => 1
  | .effect .log => 2
  | .effect .net => 3
  | .effect .alloc => 4

def sigOfMask (m : Nat) : Phase1.Sig := fun ev => m.testBit (suspendBit ev)

def maskOfSig (s : Phase1.Sig) : Nat :=
  suspendEvents.foldr (fun ev acc => acc + if s ev then 2 ^ suspendBit ev else 0) 0

def eventBody : Phase1.Event → Phase1.Body
  | .suspend => .await
  | .effect e => .perform e

/-- A body producing exactly the events of mask `m`. -/
def bodyOfMask (m : Nat) : Phase1.Body :=
  suspendEvents.foldr (fun ev b => if sigOfMask m ev then .seq (eventBody ev) b else b) .skip

def hoEnv (ho cb : Nat) : Nat → Phase1.Body
  | 0 => .callHo 1 2
  | 1 => .seq (bodyOfMask ho) .invokeCb
  | 2 => bodyOfMask cb
  | _ => .skip

def hoSigs (caller ho cb : Nat) : Nat → Phase1.Sig
  | 0 => sigOfMask caller
  | 1 => sigOfMask ho
  | 2 => sigOfMask cb
  | _ => Phase1.Sig.none

/-- `WellSigned` restricted to the functions `fs`; every other body must be `skip`. -/
def wellSignedOn (env : Nat → Phase1.Body) (sigs : Nat → Phase1.Sig) (fs : List Nat) : Bool :=
  fs.all fun f => suspendEvents.all fun ev =>
    !Phase1.derive sigs Phase1.Sig.none (env f) ev || sigs f ev

theorem wellSignedOn_iff {env : Nat → Phase1.Body} {sigs : Nat → Phase1.Sig} {fs : List Nat}
    (hskip : ∀ f, f ∉ fs → env f = .skip) :
    wellSignedOn env sigs fs = true ↔ Phase1.WellSigned env sigs := by
  constructor
  · intro h f ev hd
    by_cases hf : f ∈ fs
    · have := List.all_eq_true.mp (List.all_eq_true.mp h f hf) ev (mem_suspendEvents ev)
      simp_all
    · rw [hskip f hf] at hd
      simp [Phase1.derive] at hd
  · intro h
    simp only [wellSignedOn, List.all_eq_true]
    intro f _ ev _
    cases hd : Phase1.derive sigs Phase1.Sig.none (env f) ev
    · simp
    · simp [h f ev hd]

theorem hoEnv_skip (ho cb : Nat) : ∀ f, f ∉ [0, 1, 2] → hoEnv ho cb f = .skip
  | _ + 3, _ => rfl

/-- An accepted `well_signed` program never suspends unless `instSig` says it may. -/
theorem wellSigned_query_sound {caller ho cb : Nat}
    (h : wellSignedOn (hoEnv ho cb) (hoSigs caller ho cb) [0, 1, 2] = true)
    {ctx : Option Nat} {tr : List Phase1.Event} (run : Phase1.Exec (hoEnv ho cb) ctx (.callHo 1 2) tr) :
    Phase1.Event.suspend ∈ tr → Phase1.maySuspend (Phase1.instSig (hoSigs caller ho cb) 1 2) :=
  (Phase1.higher_order_effect_soundness ((wellSignedOn_iff (hoEnv_skip ho cb)).mp h) run).2

/-- `none`, or comma-separated event names, as a mask. -/
def parseSigMask (csv : String) : Except String Nat :=
  let names := ["suspend", "io", "log", "net", "alloc"]
  let bit (s : String) := match names.idxOf? s with
    | some i => .ok (2 ^ i)
    | none => .error "invalidQuery"
  if csv == "none" then .ok 0 else (csv.splitOn ",").foldlM (fun m s => (m ||| ·) <$> bit s) 0

def instSigQuery : List String → Except String String
  | [ho, cb] => do
      let sigs := hoSigs 0 (← parseSigMask ho) (← parseSigMask cb)
      pure (toString (maskOfSig (Phase1.instSig sigs 1 2)))
  | _ => .error "invalidQuery"

def wellSignedQuery : List String → Except String String
  | [caller, ho, cb] => do
      let (c, h, k) := (← parseSigMask caller, ← parseSigMask ho, ← parseSigMask cb)
      let inst := Phase1.instSig (hoSigs c h k) 1 2
      if wellSignedOn (hoEnv h k) (hoSigs c h k) [0, 1, 2] then pure (toString (maskOfSig inst))
      else if Phase1.maySuspend inst && !Phase1.maySuspend (sigOfMask c) then
        throw "suspendViolation"
      else throw "effectViolation"
  | _ => .error "invalidQuery"

end SAL.Oracle.Batch
