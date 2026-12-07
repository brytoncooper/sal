module sal_allocator_invariants {
  import sal_allocator_types.* from "./sal_allocator_types"
  import sal_allocator_machine.* from "./sal_allocator_machine"

  val InvBoundedCapacity = and {
    budget.liveBlocks.keys().size() <= MAX_BLOCKS,
    if (outcome == OutOfMemory) and {
      before.liveBlocks.keys().size() == MAX_BLOCKS,
      budget == before.with("oomCount", before.oomCount + 1),
    } else budget.oomCount == before.oomCount,
  }

  val InvExactRefcounts = {
    val locals = allLocals(budget)
    budget.liveBlocks.keys().forall(id => {
      val count = locals.select(local => local.block == id).length()
      count > 0 and budget.liveBlocks.get(id).rc == count
    })
  }

  val InvNoUseAfterFreeNoDoubleFree = {
    val live = budget.liveBlocks.keys()
    val issued = live.union(budget.freedIds)
    val locals = allLocals(budget)
    val roots = locals.foldl(Set(), (roots, local) => roots.union(Set(local.root)))
    and {
      locals.select(local => not(live.contains(local.block))).length() == 0,
      live.intersect(budget.freedIds).size() == 0,
      issued.size() == budget.nextBlockId,
      issued.forall(id => 0 <= id and id < budget.nextBlockId),
      roots.size() == locals.length(),
      roots.forall(root => 0 <= root and root < budget.nextRoot),
      budget.doubleFreeCount == 0,
    }
  }

  val InvZeroLeaksAtTopLevel =
    budget.frames.length() == 0 implies budget.liveBlocks.keys().size() == 0

  val InvNoAliasedEdit = {
    val roots = allLocals(budget).foldl(Set(), (roots, local) => roots.union(Set(local.root)))
    val editRoots = budget.borrows.select(borrow => borrow.mode == Edit)
      .foldl(Set(), (roots, borrow) => roots.union(Set(borrow.root)))
    and {
      editRoots.forall(root => budget.borrows.select(borrow => borrow.root == root).length() == 1),
      budget.borrows.select(borrow => not(roots.contains(borrow.root))).length() == 0,
      outcome == AliasedBorrow implies budget == before,
    }
  }

  val InvCowValueIsolation =
    before.liveBlocks.keys().intersect(budget.liveBlocks.keys()).forall(id =>
      before.liveBlocks.get(id).rc > 1 implies
        budget.liveBlocks.get(id).value == before.liveBlocks.get(id).value
    )

  val InvMustUnique = {
    val locals = allLocals(budget)
    locals.indices().forall(i => {
      val local = locals[i]
      local.mustConsume implies (
        budget.liveBlocks.keys().contains(local.block) and
        budget.liveBlocks.get(local.block).rc == 1
      )
    })
  }

  val InvAll = and {
    InvBoundedCapacity, InvExactRefcounts, InvNoUseAfterFreeNoDoubleFree,
    InvZeroLeaksAtTopLevel, InvNoAliasedEdit, InvCowValueIsolation, InvMustUnique,
  }
}
