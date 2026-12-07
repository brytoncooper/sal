// Finite encoding of ../sal_compiler_scheduler.qnt for the shallow Apalache checks.
module sal_compiler_scheduler {
  import sal_compiler_types.* from "./sal_compiler_types"
  import sal_compiler_machine.* from "./sal_compiler_machine"
  import sal_compiler_invariants.* from "./sal_compiler_invariants"

  import sal_compiler_graph.* from "./sal_compiler_graph"

  action step = stepSchedulerWith(false, false)

}
