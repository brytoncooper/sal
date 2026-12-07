import Std.Data.TreeMap
import Std.Data.TreeSet

namespace SAL.Sace

abbrev SymId := Nat
abbrev TypeId := Nat
abbrev EffectId := Nat

inductive Mode where
  | read | edit | take
  deriving DecidableEq

structure Param where
  type : TypeId
  mode : Mode
  deriving DecidableEq

structure Contract where
  params : List Param
  result : TypeId
  effects : List EffectId
  deriving DecidableEq

structure Call where
  target : SymId
  params : List Param
  result : TypeId
  deriving DecidableEq

structure Body where
  result : TypeId
  effects : List EffectId
  calls : List Call
  code : List Nat
  deriving DecidableEq

def Body.refs (body : Body) : List SymId :=
  body.calls.map Call.target

structure Symbol where
  id : SymId
  contract : Contract
  body : Body
  refs : List SymId

abbrev ReverseIndex := Std.TreeMap SymId (Std.TreeSet SymId)

structure Repo where
  symbols : Std.TreeMap SymId Symbol
  reverseIndex : ReverseIndex

def Repo.lookup (repo : Repo) (id : SymId) : Option Symbol :=
  repo.symbols[id]?

def Repo.contracts (repo : Repo) (id : SymId) : Option Contract :=
  (repo.lookup id).bind fun sym => if sym.id = id then some sym.contract else none

def Repo.callers (repo : Repo) (target : SymId) : List SymId :=
  (repo.reverseIndex[target]?.getD ∅).toList

/-- The maintained index has exactly the incoming edges of live symbols. -/
def Repo.IndexExact (repo : Repo) : Prop :=
  ∀ caller target, caller ∈ repo.callers target ↔
    ∃ sym, repo.lookup caller = some sym ∧ target ∈ sym.refs

structure ContentKey where
  body : Body
  contract : Contract
  refContracts : List (Option Contract)
  deriving DecidableEq

def contentKey (contracts : SymId → Option Contract) (sym : Symbol) : ContentKey :=
  ⟨sym.body, sym.contract, sym.refs.map contracts⟩

private def withinBudget (actual budget : List EffectId) : Bool :=
  actual.all fun effect => decide (effect ∈ budget)

private def checkCalls (budget : List EffectId) :
    List Call → List (Option Contract) → Bool
  | [], [] => true
  | call :: calls, some callee :: contracts =>
      decide (call.params = callee.params ∧ call.result = callee.result) &&
        withinBudget callee.effects budget && checkCalls budget calls contracts
  | _, _ => false

/-- Boundary checker for annotated bodies. The code payload is available to the emitter. -/
def checkInput (input : ContentKey) : Bool :=
  decide (input.body.result = input.contract.result) &&
    withinBudget input.body.effects input.contract.effects &&
    checkCalls input.contract.effects input.body.calls input.refContracts

def checkSymbol (contracts : SymId → Option Contract) (sym : Symbol) : Bool :=
  decide (sym.refs = sym.body.refs) && checkInput (contentKey contracts sym)

def Repo.checkAt (repo : Repo) (id : SymId) : Bool :=
  match repo.lookup id with
  | none => true
  | some sym => decide (sym.id = id) && checkSymbol repo.contracts sym

def RepoSound (repo : Repo) : Prop :=
  ∀ id, repo.checkAt id = true

end SAL.Sace
