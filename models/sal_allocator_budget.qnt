module sal_allocator_budget {
  import sal_allocator_types.* from "./sal_allocator_types"
  import sal_allocator_memory.* from "./sal_allocator_memory"
  import sal_allocator_machine.* from "./sal_allocator_machine"
  import sal_allocator_invariants.* from "./sal_allocator_invariants"

  action step = stepWithCleanup(false)

  pure val outer = 0
  pure val child = 1
  pure val inner = 1

  action check(condition: bool): bool = all {
    assert(condition), budget' = budget, before' = before, outcome' = outcome,
  }

  run fullBudgetTest =
    init.then(enterScope).then(allocBlock(false)).then(enterScope)
      .then(cloneHandle(outer)).then(allocBlock(true)).then(allocBlock(false))
      .then(allocBlock(false))
      .then(all {
        assert(InvAll and outcome == OutOfMemory and budget.oomCount == 1),
        cowMutate(child),
      })
      .then(all {
        assert(InvAll and outcome == OutOfMemory and budget.oomCount == 2),
        cowMutate(2),
      })
      .then(all {
        assert(and {
          InvAll, outcome == Ok, budget.nextBlockId == MAX_BLOCKS,
          budget.oomCount == 2, blockValue(budget, 1)._2 == 1,
        }),
        takeMust(2),
      })
      .then(exitScope).then(allocBlock(false))
      .then(check(and {
        InvAll, outcome == Ok, liveIds(budget) == Set(0, MAX_BLOCKS),
        budget.freedIds == Set(1, 2), budget.oomCount == 2,
      }))

  run copyOnWriteTest =
    init.then(enterScope).then(allocBlock(false)).then(enterScope)
      .then(cloneHandle(outer)).then(cowMutate(child))
      .then(all {
        assert(and {
          InvAll, budget.nextBlockId == 2, budget.blocks.get(localAt(budget, child).block).id == 1,
          blockValue(budget, 0) == (1, 0),
          blockValue(budget, 1) == (1, 1),
        }),
        exitScope,
      })
      .then(all { assert(InvAll and budget.freedIds == Set(1)), exitScope })
      .then(check(InvAll and budget.freedIds == Set(0, 1)))

  run unwindSharedLocalsTest =
    init.then(enterScope).then(allocBlock(false)).then(enterScope)
      .then(cloneHandle(outer)).then(enterScope).then(allocBlock(false))
      .then(earlyReturn(3, false))
      .then(check(InvAll and budget.scopeCount == 0 and budget.localCount == 0 and budget.freedIds == Set(0, 1)))

  run moveToParentTest =
    init.then(enterScope).then(enterScope).then(allocBlock(false))
      .then(cloneHandle(outer)).then(allocBlock(false)).then(moveToParent(outer))
      .then(check(and {
        InvAll, budget.scopeCount == 1 and budget.localCount == 1,
        localAt(budget, outer) == { frame: 0, root: 0, block: 0, mustConsume: false },
        budget.freedIds == Set(1), blockValue(budget, 0)._1 == 1,
      }))

  run returnMustTest =
    init.then(enterScope).then(enterScope).then(allocBlock(false))
      .then(enterScope).then(allocBlock(true)).then(allocBlock(false))
      .then(returnValue(inner, 2))
      .then(all {
        assert(and {
          InvAll, budget.scopeCount == 1 and budget.localCount == 1,
          localAt(budget, outer) == { frame: 0, root: 1, block: 1, mustConsume: true },
          budget.freedIds == Set(0, 2),
        }),
        takeMust(outer),
      })
      .then(exitScope)
      .then(check(InvAll and budget.scopeCount == 0 and budget.localCount == 0 and budget.freedIds == Set(0, 1, 2)))

  run mustCannotDropTest =
    init.then(enterScope).then(enterScope).then(allocBlock(true))
      .then(earlyReturn(2, false).fail())

  run borrowRootsTest =
    init.then(enterScope).then(allocBlock(false)).then(cloneHandle(outer))
      .then(callWithBorrows({ root: 0, mode: Edit }, { root: 0, mode: Edit }))
      .then(all { assert(InvAll and outcome == AliasedBorrow),
        callWithBorrows({ root: 0, mode: Read }, { root: 0, mode: Edit }) })
      .then(all { assert(InvAll and outcome == AliasedBorrow),
        callWithBorrows({ root: 0, mode: Read }, { root: 0, mode: Read }) })
      .then(all { assert(InvAll and budget.borrowCount == 2), endCall })
      .then(callWithBorrows({ root: 0, mode: Edit }, { root: 1, mode: Edit }))
      .then(check(InvAll and budget.borrowCount == 2))

  run activeCallNestedBorrowAndMutationTest =
    init.then(enterScope).then(allocBlock(false)).then(cloneHandle(outer))
      .then(callWithBorrows({ root: 0, mode: Read }, { root: 1, mode: Edit }))
      .then(all { assert(InvAll and budget.borrowCount == 2), cowMutate(1) })
      .then(all { assert(InvAll and blockValue(budget, 0)._2 == 0 and blockValue(budget, 1)._2 == 1),
        allocBlock(false) })
      .then(callWithBorrows({ root: 1, mode: Read }, { root: 2, mode: Read }))
      .then(all { assert(InvAll and outcome == AliasedBorrow and budget.borrowCount == 2),
        callWithBorrows({ root: 0, mode: Read }, { root: 2, mode: Edit }) })
      .then(all { assert(InvAll and outcome == Ok and budget.borrowCount == 4), endCall })
      .then(all { assert(InvAll and budget.borrowCount == 2), endCall })
      .then(exitScope).then(check(InvAll and budget.scopeCount == 0 and budget.localCount == 0 and liveIds(budget) == Set()))
}
