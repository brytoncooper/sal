import SAL.Semantics

namespace SAL

def Value.Valid (value : Value) : Prop :=
  value.type.copyable = true ∨ ∃ name id, value = .resource name id

def Store.Valid (store : Store) : Prop :=
  ∀ value, some value ∈ store → value.Valid

/-- The external frame represents ownership suspended by a surrounding evaluation.
    For every allocated ID, exactly one occurrence is owned or has been consumed. -/
def Ledger.Balanced (ledger : Ledger) (store : Store) (frame : Nat → Nat) : Prop :=
  ∀ id, Store.owns id store + frame id + ledger.spent.count id =
    if id < ledger.next then 1 else 0

/-- Allocations only advance the fresh-ID boundary. Consumption prepends to the journal. -/
def Ledger.Extends (earlier later : Ledger) : Prop :=
  earlier.next ≤ later.next ∧ ∃ events, later.spent = events ++ earlier.spent

theorem Ledger.Extends.refl (ledger : Ledger) : ledger.Extends ledger :=
  ⟨Nat.le_refl _, [], rfl⟩

theorem Ledger.Extends.trans {first second last : Ledger}
    (left : first.Extends second) (right : second.Extends last) : first.Extends last := by
  obtain ⟨before, firstEvents, recordedFirst⟩ := left
  obtain ⟨after, secondEvents, recordedSecond⟩ := right
  exact ⟨Nat.le_trans before after, secondEvents ++ firstEvents, by
    rw [recordedSecond, recordedFirst, List.append_assoc]⟩

def hold (frame : Nat → Nat) (value : Value) : Nat → Nat :=
  fun id => frame id + value.owns id

structure StateTyped (store : Store) (ledger : Ledger) (context : Context) : Prop where
  context_eq : store.context = context
  valid : Store.Valid store
  balanced : ledger.Balanced store (fun _ => 0)

theorem Value.owns_eq_zero (value : Value) (copy : value.type.copyable = true) (id : Nat) :
    value.owns id = 0 := by
  induction value with
  | number | bool | unit => rfl
  | resource => simp [Value.type, Ty.copyable] at copy
  | secret _ ih => exact ih copy

theorem Value.resource_of_type {value : Value} (h : value.type = .mustTy name) :
    ∃ id, value = .resource name id := by
  cases value <;> simp [Value.type, NumberKind.type] at h ⊢
  case number kind _ => cases kind <;> contradiction
  case resource => simp [h]

theorem Value.bool_of_type {value : Value} (h : value.type = .bool) :
    ∃ bit, value = .bool bit := by
  cases value <;> simp [Value.type, NumberKind.type] at h ⊢
  case number kind _ => cases kind <;> contradiction

theorem Value.number_of_type {value : Value} {kind : NumberKind} (h : value.type = kind.type) :
    ∃ number, value = .number kind number := by
  cases kind <;> cases value <;> simp [Value.type, NumberKind.type] at h ⊢
  all_goals
    first | (rename_i actual _; cases actual <;> simp_all)
          | contradiction

theorem NumberKind.copyable (kind : NumberKind) : kind.type.copyable = true := by
  cases kind <;> rfl

theorem hold_copy (copy : value.type.copyable = true) : hold frame value = frame := by
  funext id
  simp [hold, Value.owns_eq_zero value copy]

def AuditSafe (budget : Budget) (audit : List Observation) : Prop :=
  ∀ entry ∈ audit, entry.effect ∈ budget ∧ entry.effect.accepts entry.argument.type = true

theorem AuditSafe.append (first : AuditSafe budget left) (second : AuditSafe budget right) :
    AuditSafe budget (left ++ right) := by
  intro entry member
  exact (List.mem_append.mp member).elim (first entry) (second entry)

/-- A context with only copyable values and moved slots has no live obligations. -/
def Context.NoLiveMust (context : Context) : Prop :=
  ∀ slot ∈ context, slot.all Ty.copyable = true

theorem Store.closed_owns (closed : (Store.context store).NoLiveMust) (id : Nat) :
    Store.owns id store = 0 := by
  induction store with
  | nil => rfl
  | cons head rest ih =>
    have tailClosed : (Store.context rest).NoLiveMust :=
      fun slot member => closed slot (List.mem_cons_of_mem _ member)
    have headClosed := closed (head.map Value.type) List.mem_cons_self
    cases head with
    | none => simp [Store.owns, ih tailClosed]
    | some value =>
      have copy : value.type.copyable = true := by simpa using headClosed
      simp [Store.owns, value.owns_eq_zero copy, ih tailClosed]

end SAL
