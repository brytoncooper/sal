import SAL.LedgerLemmas

namespace SAL

/-- One induction carries source invariants and the erased simulation together.
    In the simulation the erased store is immutable across an expression. -/
structure SoundResult (budget : Budget) (output : Context) (ty : Ty) (frame : Nat → Nat)
    (expr : Expr) (store : Store) (ledger : Ledger) (result : Result) : Prop where
  runs : eval expr store ledger = .ok result
  typed : result.value.type = ty
  valueValid : result.value.Valid
  context_eq : result.store.context = output
  storeValid : result.store.Valid
  balanced : result.ledger.Balanced result.store (hold frame result.value)
  audit : AuditSafe budget result.audit
  erasedStore : result.store.erase = store.erase
  erasedEval : evalErased (erase expr) store.erase = .ok (result.value.erase, result.trace)
  ledgerExtends : ledger.Extends result.ledger

/-- A compositional evaluation guarantee for one typing boundary. -/
def SoundStep (budget : Budget) (input : Context) (expr : Expr) (ty : Ty) (output : Context)
    (frame : Nat → Nat) : Prop :=
  ∀ {store ledger}, Store.context store = input → Store.Valid store →
    Ledger.Balanced ledger store frame →
    ∃ result, SoundResult budget output ty frame expr store ledger result

theorem bind_ok (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

theorem map_ok (value : α) (next : α → β) :
    (next <$> (Except.ok value : Except ε α)) = .ok (next value) := rfl

theorem pure_except (value : α) : (pure value : Except ε α) = .ok value := rfl

end SAL
