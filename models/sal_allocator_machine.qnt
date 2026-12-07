module sal_allocator_machine {
  import sal_allocator_types.* from "./sal_allocator_types"
  import sal_allocator_memory.* from "./sal_allocator_memory"

  var budget: Budget
  var before: Budget
  var outcome: Outcome

  action init = all { budget' = emptyBudget, before' = emptyBudget, outcome' = Ok }

  action record(updated: Budget, result: Outcome): bool =
    all { budget' = updated, before' = budget, outcome' = result }

  action update(updated: Budget): bool = record(updated, Ok)
  action disabled = all { false, update(budget) }
  action outOfMemory = record(budget.with("oomCount", budget.oomCount + 1), OutOfMemory)

  action enterScope = all {
    budget.scopeCount < MAX_SCOPES,
    update(budget.with("scopeCount", budget.scopeCount + 1)),
  }

  action allocBlock(mustConsume: bool): bool =
    if (liveSlots(budget).size() == MAX_BLOCKS) outOfMemory
    else if (budget.localCount == MAX_LOCALS) disabled
    else update(allocate(budget, firstFree(budget), mustConsume))

  action cloneHandle(slot: int): bool =
    if (budget.localCount == MAX_LOCALS or localAt(budget, slot).mustConsume) disabled
    else update(cloneIntoTop(budget, localAt(budget, slot)))

  action cowMutate(slot: int): bool = {
    val local = localAt(budget, slot)
    if (isReadBorrowed(budget, local.root)) disabled
    else if (budget.blocks.get(local.block).rc == 1) update(mutateUnique(budget, slot))
    else if (liveSlots(budget).size() == MAX_BLOCKS) outOfMemory
    else update(mutateShared(budget, slot, firstFree(budget)))
  }

  action takeMust(slot: int): bool = {
    val local = localAt(budget, slot)
    all {
      local.mustConsume and not(isBorrowed(budget, local.root)),
      update(release(removeLocal(budget, slot), local.block)),
    }
  }

  action exitScope = all { canUnwind(budget, 1, -1), update(unwind(budget, 1, -1)) }

  action earlyReturn(depth: int, omitFinalCleanup: bool): bool = all {
    canUnwind(budget, depth, -1),
    if (omitFinalCleanup and depth == budget.scopeCount)
      update(dropFrames(budget, 0))
    else update(unwind(budget, depth, -1)),
  }

  action returnValue(slot: int, depth: int): bool = {
    val local = localAt(budget, slot)
    val parent = budget.scopeCount - depth - 1
    if (parent < 0 or local.frame <= parent) disabled
    else all {
      canUnwind(budget, depth, slot),
      update(appendLocal(unwind(budget, depth, slot), local)),
    }
  }
  action moveToParent(slot: int): bool = returnValue(slot, 1)

  action callWithBorrowsChecked(first: Borrow, second: Borrow, skipBorrowDisjointnessBug: bool): bool =
    if (budget.borrowCount + 2 > MAX_BORROWS) disabled
    else if (skipBorrowDisjointnessBug or compatibleBorrows(budget, first, second))
      update(pushBorrows(budget, first, second))
    else record(budget, AliasedBorrow)
  action callWithBorrows(first: Borrow, second: Borrow): bool = callWithBorrowsChecked(first, second, false)

  action endCall =
    if (budget.borrowCount == 0) disabled else update(popBorrows(budget))

  action chooseBorrow(slot: int, slots: Set[int], skipBorrowDisjointnessBug: bool): bool = {
    nondet other = slots.oneOf()
    nondet firstMode = Set(Read, Edit).oneOf()
    nondet secondMode = Set(Read, Edit).oneOf()
    callWithBorrowsChecked({ root: localAt(budget, slot).root, mode: firstMode },
      { root: localAt(budget, other).root, mode: secondMode }, skipBorrowDisjointnessBug)
  }

  action chooseLocalAction(slots: Set[int], depth: int, skipBorrowDisjointnessBug: bool): bool = {
    nondet slot = slots.oneOf()
    any {
      cloneHandle(slot), cowMutate(slot), takeMust(slot),
      returnValue(slot, depth),
      if (budget.borrowCount + 2 <= MAX_BORROWS)
        chooseBorrow(slot, slots, skipBorrowDisjointnessBug)
      else disabled,
    }
  }

  action stepWith(omitFinalCleanup: bool, skipBorrowDisjointnessBug: bool): bool =
    if (budget.scopeCount == 0) enterScope
    else {
      val slots = visibleSlots(budget)
      nondet depth = Set(1, 2, 3, 4).filter(d => d <= budget.scopeCount).oneOf()
      nondet mustConsume = Set(false, true).oneOf()
      any {
        enterScope, allocBlock(mustConsume), exitScope, earlyReturn(depth, omitFinalCleanup),
        endCall,
        if (slots.size() > 0) chooseLocalAction(slots, depth, skipBorrowDisjointnessBug) else disabled,
      }
    }
  action stepWithCleanup(omitFinalCleanup: bool): bool = stepWith(omitFinalCleanup, false)
}
