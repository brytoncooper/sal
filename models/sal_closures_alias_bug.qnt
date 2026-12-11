module sal_closures_alias_bug {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"
  import sal_closures_step.* from "./sal_closures_step"
  import sal_closures_invariants.* from "./sal_closures_invariants"

  // Planted bug: an `edit` capture skips the MVS exclusivity check, aliasing live captures.
  action step = stepWith({ ...noBugs, aliasEdit: true })
}
