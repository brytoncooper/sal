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
    budget.frames.length() < MAX_SCOPES,
    update(budget.with("frames", budget.frames.append([]))),
  }

  action allocBlock(mustConsume: bool): bool =
    if (budget.liveBlocks.keys().size() == MAX_BLOCKS) outOfMemory
    else update(allocate(budget, mustConsume))

  action cloneHandle(slot: Slot): bool = all {
    not(localAt(budget, slot).mustConsume),
    update(cloneIntoTop(budget, localAt(budget, slot))),
  }

  action cowMutate(slot: Slot): bool = {
    val local = localAt(budget, slot)
    val block = budget.liveBlocks.get(local.block)
    if (isReadBorrowed(budget, local.root)) disabled
    else if (block.rc > 1 and budget.liveBlocks.keys().size() == MAX_BLOCKS) outOfMemory
    else update(mutate(budget, slot))
  }

  action takeMust(slot: Slot): bool = {
    val local = localAt(budget, slot)
    all {
      local.mustConsume and not(local.root.in(borrowedRoots(budget))),
      update(release(removeLocal(budget, slot), local.block)),
    }
  }

  action exitScope = all { canUnwind(budget, 1), update(unwind(budget, 1)) }

  action earlyReturn(depth: int, omitFinalCleanup: bool): bool = all {
    canUnwind(budget, depth),
    if (omitFinalCleanup and depth == budget.frames.length())
      update(budget.with("frames", []))
    else update(unwind(budget, depth)),
  }

  action returnValue(slot: Slot, depth: int): bool = {
    val remaining = removeLocal(budget, slot)
    val parent = budget.frames.length() - depth - 1
    if (parent < 0 or slot.frame <= parent) disabled
    else all {
      canUnwind(remaining, depth),
      update(appendLocal(unwind(remaining, depth), localAt(budget, slot))),
    }
  }

  action moveToParent(slot: Slot): bool = returnValue(slot, 1)

  action callWithBorrowsChecked(first: Borrow, second: Borrow, skipBorrowDisjointnessBug: bool): bool = {
    val borrows = budget.borrows.concat([first, second])
    if (skipBorrowDisjointnessBug or disjointBorrows(borrows)) update(budget.with("borrows", borrows))
    else record(budget, AliasedBorrow)
  }
  action callWithBorrows(first: Borrow, second: Borrow): bool = callWithBorrowsChecked(first, second, false)

  action endCall =
    if (budget.borrows.length() == 0) disabled
    else {
      val keep = if (budget.borrows.length() >= 2) budget.borrows.length() - 2 else 0
      update(budget.with("borrows", budget.borrows.slice(0, keep)))
    }

  action chooseLocalAction(slots: Set[Slot], depth: int, skipBorrowDisjointnessBug: bool): bool = {
    nondet slot = slots.oneOf()
    nondet other = slots.oneOf()
    nondet firstMode = Set(Read, Edit).oneOf()
    nondet secondMode = Set(Read, Edit).oneOf()
    any {
      cloneHandle(slot), cowMutate(slot), takeMust(slot),
      moveToParent(slot), returnValue(slot, depth),
      if (budget.borrows.length() + 2 <= MAX_BORROWS)
        callWithBorrowsChecked({ root: localAt(budget, slot).root, mode: firstMode },
          { root: localAt(budget, other).root, mode: secondMode }, skipBorrowDisjointnessBug)
      else disabled,
    }
  }

  action stepWith(omitFinalCleanup: bool, skipBorrowDisjointnessBug: bool): bool =
    if (budget.frames.length() == 0) enterScope
    else {
      val slots = visibleSlots(budget)
      nondet depth = 1.to(MAX_SCOPES).filter(d => d <= budget.frames.length()).oneOf()
      nondet mustConsume = Set(false, true).oneOf()
      any {
        enterScope, allocBlock(mustConsume), exitScope, earlyReturn(depth, omitFinalCleanup),
        endCall,
        if (slots.size() > 0) chooseLocalAction(slots, depth, skipBorrowDisjointnessBug) else disabled,
      }
    }
  action stepWithCleanup(omitFinalCleanup: bool): bool = stepWith(omitFinalCleanup, false)
}
