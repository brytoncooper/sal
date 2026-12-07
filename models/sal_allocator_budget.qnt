module sal_allocator_budget {
  import sal_allocator_types.* from "./sal_allocator_types"
  import sal_allocator_machine.* from "./sal_allocator_machine"
  import sal_allocator_invariants.* from "./sal_allocator_invariants"

  action step = stepWithCleanup(false)

  pure val outer = { frame: 0, index: 0 }
  pure val child = { frame: 1, index: 0 }
  pure val inner = { frame: 2, index: 0 }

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
        cowMutate({ frame: 1, index: 1 }),
      })
      .then(all {
        assert(and {
          InvAll, outcome == Ok, budget.nextBlockId == MAX_BLOCKS,
          budget.oomCount == 2, budget.liveBlocks.get(1).value == 1,
        }),
        takeMust({ frame: 1, index: 1 }),
      })
      .then(exitScope).then(allocBlock(false))
      .then(check(and {
        InvAll, outcome == Ok, budget.liveBlocks.keys() == Set(0, MAX_BLOCKS),
        budget.freedIds == Set(1, 2), budget.oomCount == 2,
      }))

  run copyOnWriteTest =
    init.then(enterScope).then(allocBlock(false)).then(enterScope)
      .then(cloneHandle(outer)).then(cowMutate(child))
      .then(all {
        assert(and {
          InvAll, budget.nextBlockId == 2, localAt(budget, child).block == 1,
          budget.liveBlocks.get(0) == { rc: 1, value: 0 },
          budget.liveBlocks.get(1) == { rc: 1, value: 1 },
        }),
        exitScope,
      })
      .then(all { assert(InvAll and budget.freedIds == Set(1)), exitScope })
      .then(check(InvAll and budget.freedIds == Set(0, 1)))

  run unwindSharedLocalsTest =
    init.then(enterScope).then(allocBlock(false)).then(enterScope)
      .then(cloneHandle(outer)).then(enterScope).then(allocBlock(false))
      .then(earlyReturn(3, false))
      .then(check(InvAll and budget.frames == [] and budget.freedIds == Set(0, 1)))

  run moveToParentTest =
    init.then(enterScope).then(enterScope).then(allocBlock(false))
      .then(cloneHandle(child)).then(allocBlock(false)).then(moveToParent(child))
      .then(check(and {
        InvAll, budget.frames == [[{ root: 0, block: 0, mustConsume: false }]],
        budget.freedIds == Set(1), budget.liveBlocks.get(0).rc == 1,
      }))

  run returnMustTest =
    init.then(enterScope).then(enterScope).then(allocBlock(false))
      .then(enterScope).then(allocBlock(true)).then(allocBlock(false))
      .then(returnValue(inner, 2))
      .then(all {
        assert(and {
          InvAll, budget.frames == [[{ root: 1, block: 1, mustConsume: true }]],
          budget.freedIds == Set(0, 2),
        }),
        takeMust(outer),
      })
      .then(exitScope)
      .then(check(InvAll and budget.frames == [] and budget.freedIds == Set(0, 1, 2)))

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
      .then(all { assert(InvAll and budget.borrows.length() == 2), endCall })
      .then(callWithBorrows({ root: 0, mode: Edit }, { root: 1, mode: Edit }))
      .then(check(InvAll and budget.borrows.length() == 2))

  run activeCallNestedBorrowAndMutationTest =
    init.then(enterScope).then(allocBlock(false)).then(cloneHandle(outer))
      .then(callWithBorrows({ root: 0, mode: Read }, { root: 1, mode: Edit }))
      .then(all { assert(InvAll and budget.borrows.length() == 2), cowMutate({ frame: 0, index: 1 }) })
      .then(all { assert(InvAll and budget.liveBlocks.get(0).value == 0 and budget.liveBlocks.get(1).value == 1),
        allocBlock(false) })
      .then(callWithBorrows({ root: 1, mode: Read }, { root: 2, mode: Read }))
      .then(all { assert(InvAll and outcome == AliasedBorrow and budget.borrows.length() == 2),
        callWithBorrows({ root: 0, mode: Read }, { root: 2, mode: Edit }) })
      .then(all { assert(InvAll and outcome == Ok and budget.borrows.length() == 4), endCall })
      .then(all { assert(InvAll and budget.borrows.length() == 2), endCall })
      .then(exitScope).then(check(InvAll and budget.frames == [] and budget.liveBlocks.keys() == Set()))
  run cloneBeyondBmcSlotsTest =
    init.then(enterScope).then(allocBlock(false))
      .then(cloneHandle(outer)).then(cloneHandle(outer)).then(cloneHandle(outer))
      .then(cloneHandle(outer)).then(cloneHandle(outer)).then(check(
        InvAll and budget.frames[0].length() == 6 and budget.liveBlocks.get(0).rc == 6))
}
