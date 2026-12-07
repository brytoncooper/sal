module sal_allocator_memory {
  import sal_allocator_types.* from "./sal_allocator_types"

  pure def newBlock(budget: Budget, slot: int, value: int): Budget = {
    // The physical slot can be reused; its logical generation is always fresh.
    { ...budget,
      blocks: budget.blocks.set(slot, { live: true, id: budget.nextBlockId, rc: 1, value: value }),
      nextBlockId: budget.nextBlockId + 1,
    }
  }

  pure def newLocal(budget: Budget, block: int, mustConsume: bool): Budget =
    appendLocal(budget.with("nextRoot", budget.nextRoot + 1),
      { frame: 0, root: budget.nextRoot, block: block, mustConsume: mustConsume })

  pure def allocate(budget: Budget, block: int, mustConsume: bool): Budget =
    newLocal(newBlock(budget, block, 0), block, mustConsume)

  pure def cloneIntoTop(budget: Budget, local: Local): Budget = {
    val shared = budget.blocks.setBy(local.block, block => block.with("rc", block.rc + 1))
    newLocal(budget.with("blocks", shared), local.block, false)
  }

  pure def release(budget: Budget, slot: int): Budget = {
    val block = budget.blocks.get(slot)
    if (not(block.live))
      budget.with("doubleFreeCount", budget.doubleFreeCount + 1)
    else if (block.rc > 1)
      budget.with("blocks", budget.blocks.set(slot, block.with("rc", block.rc - 1)))
    else
      { ...budget,
        blocks: budget.blocks.set(slot, emptyBlock),
        freedIds: budget.freedIds.union(Set(block.id)),
      }
  }

  pure def mutateUnique(budget: Budget, slot: int): Budget =
    budget.with("blocks", budget.blocks.setBy(localAt(budget, slot).block,
      block => block.with("value", block.value + 1)))

  pure def mutateShared(budget: Budget, slot: int, free: int): Budget = {
    val local = localAt(budget, slot)
    val copied = newBlock(budget, free, budget.blocks.get(local.block).value + 1)
    replaceLocal(release(copied, local.block), slot, local.with("block", free))
  }

  pure def exiting(budget: Budget, slot: int, keep: int): bool =
    slot < budget.localCount and localAt(budget, slot).frame >= keep

  pure def canUnwind(budget: Budget, depth: int, transferred: int): bool =
    LOCAL_SLOTS.forall(i => {
      val local = localAt(budget, i)
      (i != transferred and exiting(budget, i, budget.scopeCount - depth)) implies
        not(local.mustConsume or isBorrowed(budget, local.root))
    })

  pure def dropFrames(budget: Budget, keep: int): Budget = {
    ...budget,
    scopeCount: keep,
    localCount: LOCAL_SLOTS.filter(i => i < budget.localCount and not(exiting(budget, i, keep))).size(),
    locals: LOCAL_SLOTS.mapBy(i => if (exiting(budget, i, keep)) emptyLocal else localAt(budget, i)),
  }

  pure def unwind(budget: Budget, depth: int, transferred: int): Budget = {
    val keep = budget.scopeCount - depth
    // Visit the innermost frame and its last-declared local first.
    REVERSE_LOCAL_SLOTS.foldl(dropFrames(budget, keep), (remaining, slot) =>
      if (slot != transferred and exiting(budget, slot, keep)) release(remaining, localAt(budget, slot).block) else remaining
    )
  }
  // The physical slot is unobservable, so always reuse the first available one.
  pure def firstFree(budget: Budget): int =
    if (not(budget.blocks.get(0).live)) 0 else if (not(budget.blocks.get(1).live)) 1 else 2

  pure def blockValue(budget: Budget, id: int): (int, int) =
    BLOCK_SLOTS.fold((-1, -1), (result, slot) => {
      val block = budget.blocks.get(slot)
      if (block.live and block.id == id) (block.rc, block.value) else result
    })
}
