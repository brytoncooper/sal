// Finite encoding of ../sal_allocator_budget.qnt for the shallow Apalache checks.
module sal_allocator_budget {
  import sal_allocator_types.* from "./sal_allocator_types"
  import sal_allocator_memory.* from "./sal_allocator_memory"
  import sal_allocator_machine.* from "./sal_allocator_machine"
  import sal_allocator_invariants.* from "./sal_allocator_invariants"

  action step = stepWithCleanup(false)

}
