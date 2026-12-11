/-!
# Phase 1.0.1: closure captures and linear `must` ownership under cancellation

Closures capture MVS locations by `read`, `edit`, or `take`. Linear `must` resources live in
an ownership ledger with one entry per minted resource. Every transition, including structured
cancellation of a task subtree, rewrites holders in place and never deletes or copies an entry.
Mirrors `models/sal_closures_*.qnt`.
-/

namespace SAL.Phase1

inductive CaptureMode where
  | read
  | edit
  | take
  deriving DecidableEq, Repr

/-- `edit` and `take` captures need exclusive access to their location. -/
def CaptureMode.writes : CaptureMode → Bool
  | .read => false
  | .edit => true
  | .take => true

structure Capture where
  closure : Nat
  loc : Nat
  mode : CaptureMode
  deriving DecidableEq, Repr

/-- MVS exclusivity of the live capture environment: an `edit`/`take` capture of a location
    is the only live capture of that location. -/
def Exclusive (env : List Capture) : Prop :=
  ∀ c₁ ∈ env, ∀ c₂ ∈ env, c₁.loc = c₂.loc → c₁.mode.writes = true → c₁ = c₂

/-- The checker's capture rule: shared `read`s, or one `edit`/`take`. -/
def canCapture (env : List Capture) (c : Capture) : Bool :=
  env.all fun d => d.loc != c.loc || (!c.mode.writes && !d.mode.writes)

def capture (env : List Capture) (c : Capture) : Option (List Capture) :=
  if canCapture env c then some (c :: env) else none

/-- Who is accountable for a linear `must` resource. -/
inductive Holder where
  | task (t : Nat)
  | closure (c : Nat)
  | transit (src dst : Nat)
  | consumed
  | finalized
  deriving DecidableEq, Repr

/-- One ledger entry per minted resource: `(resource id, holder)`. -/
abbrev Ledger := List (Nat × Holder)

structure MustState where
  minted : List Nat
  ledger : Ledger

/-- Exactly-one-owner conservation: the ledger's resources are exactly the minted ones,
    each minted once. -/
def Conserved (s : MustState) : Prop :=
  s.ledger.map Prod.fst = s.minted ∧ s.minted.Nodup

/-- Structured cancellation of a task subtree. `doomed`/`doomedClosure` mark the cancelled tasks
    and their closures, `live` marks still-running tasks, and `heir` receives orphaned resources
    (the parent scope, or `finalized` when no parent survives). -/
structure Cancel where
  doomed : Nat → Bool
  doomedClosure : Nat → Bool
  live : Nat → Bool
  heir : Holder

/-- Cancellation is a pure holder rewrite: deliver to a surviving receiver, return to a
    surviving sender, otherwise hand to the heir. Terminal holders are untouched. -/
def Cancel.retarget (k : Cancel) : Holder → Holder
  | .task t => if k.doomed t then k.heir else .task t
  | .closure c => if k.doomedClosure c then k.heir else .closure c
  | .transit s d =>
    if k.doomed s || k.doomed d then
      if !k.doomed d && k.live d then .task d
      else if !k.doomed s && k.live s then .task s
      else k.heir
    else .transit s d
  | .consumed => .consumed
  | .finalized => .finalized

inductive MustAction where
  | mint (r t : Nat)
  | send (r src dst : Nat)
  | deliver (r src dst : Nat)
  | captureMust (r t c : Nat)
  | consume (r t : Nat)
  | invoke (r c : Nat)
  | cancel (k : Cancel)

/-- Move resource `r` from holder `old` to `new`, provided it is currently held by `old`. -/
def moveEntry (l : Ledger) (r : Nat) (old new : Holder) : Option Ledger :=
  if (r, old) ∈ l then some (l.map fun e => if e = (r, old) then (r, new) else e) else none

def MustState.withLedger (s : MustState) : Option Ledger → Option MustState
  | some l => some { s with ledger := l }
  | none => none

def mustStep (s : MustState) : MustAction → Option MustState
  | .mint r t => if r ∈ s.minted then none
      else some { minted := s.minted ++ [r], ledger := s.ledger ++ [(r, .task t)] }
  | .send r src dst => s.withLedger (moveEntry s.ledger r (.task src) (.transit src dst))
  | .deliver r src dst => s.withLedger (moveEntry s.ledger r (.transit src dst) (.task dst))
  | .captureMust r t c => s.withLedger (moveEntry s.ledger r (.task t) (.closure c))
  | .consume r t => s.withLedger (moveEntry s.ledger r (.task t) .consumed)
  | .invoke r c => s.withLedger (moveEntry s.ledger r (.closure c) .consumed)
  | .cancel k => some { s with ledger := s.ledger.map fun e => (e.1, k.retarget e.2) }

end SAL.Phase1
