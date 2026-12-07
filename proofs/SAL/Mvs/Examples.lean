import SAL.Mvs.Ownership

namespace SAL.Mvs

/-- Direct callers of `Backend.args` cannot bypass aliasing exclusivity:
    reading and editing the same root immediately raises `.aliasViolation`. -/
example (backend : Backend H α) (state : H × Store α) :
    backend.args [⟨0, .read⟩, ⟨0, .edit [1]⟩] state = .error .aliasViolation := rfl

/-- Two edits to the same root immediately raise `.aliasViolation`. -/
example (backend : Backend H α) (state : H × Store α) :
    backend.args [⟨0, .edit [1]⟩, ⟨0, .edit [2]⟩] state = .error .aliasViolation := rfl

/-- Reading and taking the same root immediately raises `.aliasViolation`. -/
example (backend : Backend H α) (state : H × Store α) :
    backend.args [⟨0, .read⟩, ⟨0, .take⟩] state = .error .aliasViolation := rfl

/-- Two shared reads of the same root are compatible. -/
example : exclusive [⟨0, .read⟩, ⟨0, .read⟩] = true := rfl

/-- Dropping a live `must` slot is rejected with `.unconsumedMust`. -/
example (h : Heap) (id : Nat) :
    heapDrop h (some (.must id)) = .error .unconsumedMust := rfl

/-- Copying a live `must` slot is rejected with `.wrongType`. -/
example (h : Heap) (id : Nat) :
    heapSlot .copy h (some (.must id)) = .error .wrongType := rfl

end SAL.Mvs
