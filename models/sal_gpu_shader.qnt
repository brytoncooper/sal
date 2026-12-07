module sal_gpu_shader_core {
  pure val NUM_INVOCATIONS = 4
  pure val BUF_LEN = 4
  pure val MAX_FUEL = 6
  pure val INVOC_IDS = 0.to(NUM_INVOCATIONS - 1)
  pure val BUF_SLOTS = 0.to(BUF_LEN - 1)

  type InvocId = int
  type InvocState = { fuelUsed: int, done: bool, outputSlot: int }
  type AccessEvent = NoAccess | BufRead({ invoc: InvocId, idx: int }) | BufWrite({ invoc: InvocId, idx: int, faultActive: bool })
  // Per-invocation private fault latch matching WGSL `var<private> sal_fault: u32 = 0u;`.
  type GpuState = { salFault: InvocId -> int, invocs: InvocId -> InvocState, writers: int -> Set[InvocId], outputBuf: int -> int, lastAccess: AccessEvent }

  pure val initGpu: GpuState = {
    salFault: INVOC_IDS.mapBy(_ => 0),
    invocs: INVOC_IDS.mapBy(id => { fuelUsed: 0, done: false, outputSlot: id }),
    writers: BUF_SLOTS.mapBy(_ => Set()),
    outputBuf: BUF_SLOTS.mapBy(_ => 0),
    lastAccess: NoAccess,
  }
  pure def latchFault(current: int, code: int): int = if (current != 0) current else code
  pure def anyFaulted(state: GpuState): bool = INVOC_IDS.exists(id => state.salFault.get(id) != 0)

  var gpu: GpuState
  var before: GpuState
  action init = all { gpu' = initGpu, before' = initGpu }
  action update(nextGpu: GpuState): bool = all { gpu' = nextGpu, before' = gpu }

  // Checked integer arithmetic or cast (0=ok, 1=overflow, 2=div0, 3=cast).
  action checkedArithOrCast(id: InvocId, faultCode: int): bool = {
    val inv = gpu.invocs.get(id)
    val curFault = gpu.salFault.get(id)
    all { id.in(INVOC_IDS), not(inv.done), inv.fuelUsed < MAX_FUEL, {
      val nextFault = if (faultCode == 0) curFault else latchFault(curFault, faultCode)
      update({ ...gpu, salFault: gpu.salFault.set(id, nextFault), invocs: gpu.invocs.set(id, { ...inv, fuelUsed: inv.fuelUsed + 1 }), lastAccess: NoAccess })
    }}
  }

  // Bounds-guarded storage buffer read.
  action guardedRead(id: InvocId, idx: int): bool = {
    val inv = gpu.invocs.get(id)
    all { id.in(INVOC_IDS), not(inv.done), inv.fuelUsed < MAX_FUEL,
      if (idx >= 0 and idx < BUF_LEN)
        update({ ...gpu, invocs: gpu.invocs.set(id, { ...inv, fuelUsed: inv.fuelUsed + 1 }), lastAccess: BufRead({ invoc: id, idx: idx }) })
      else
        update({ ...gpu, salFault: gpu.salFault.set(id, latchFault(gpu.salFault.get(id), 4)),
          invocs: gpu.invocs.set(id, { ...inv, fuelUsed: inv.fuelUsed + 1 }), lastAccess: NoAccess }),
    }
  }

  // Bounds- and per-invocation fault-guarded storage buffer write to disjoint invocation output slot.
  action guardedWrite(id: InvocId, idx: int, valOut: int, bugUncheckedWrite: bool): bool = {
    val inv = gpu.invocs.get(id)
    val bumped = { ...inv, fuelUsed: inv.fuelUsed + 1 }
    val invFault = gpu.salFault.get(id)
    all { id.in(INVOC_IDS), not(inv.done), inv.fuelUsed < MAX_FUEL,
      if (bugUncheckedWrite and (idx < 0 or idx >= BUF_LEN))
        update({ ...gpu, invocs: gpu.invocs.set(id, bumped), lastAccess: BufWrite({ invoc: id, idx: idx, faultActive: invFault != 0 }) })
      else if (invFault != 0)
        update({ ...gpu, invocs: gpu.invocs.set(id, bumped), lastAccess: NoAccess })
      else if (idx < 0 or idx >= BUF_LEN or idx != inv.outputSlot)
        update({ ...gpu, salFault: gpu.salFault.set(id, latchFault(invFault, 4)), invocs: gpu.invocs.set(id, bumped), lastAccess: NoAccess })
      else
        update({ ...gpu, invocs: gpu.invocs.set(id, bumped),
          writers: gpu.writers.set(idx, gpu.writers.get(idx).union(Set(id))),
          outputBuf: gpu.outputBuf.set(idx, valOut), lastAccess: BufWrite({ invoc: id, idx: idx, faultActive: false }) }),
    }
  }

  action finishInvocation(id: InvocId): bool = {
    val inv = gpu.invocs.get(id)
    all { id.in(INVOC_IDS), not(inv.done), update({ ...gpu, invocs: gpu.invocs.set(id, { ...inv, done: true }), lastAccess: NoAccess }) }
  }

  action dispatchComplete = all {
    INVOC_IDS.forall(id => gpu.invocs.get(id).done),
    update({ ...gpu, lastAccess: NoAccess }),
  }

  action stepWith(bugUncheckedWrite: bool): bool =
    if (INVOC_IDS.forall(id => gpu.invocs.get(id).done)) dispatchComplete
    else {
      nondet id = INVOC_IDS.oneOf()
      nondet faultCode = 0.to(3).oneOf()
      nondet idx = (-1).to(BUF_LEN).oneOf()
      nondet valOut = 1.to(3).oneOf()
      any { checkedArithOrCast(id, faultCode), guardedRead(id, idx), guardedWrite(id, idx, valOut, bugUncheckedWrite), finishInvocation(id) }
    }

  val InvFaultLatchMonotonic = INVOC_IDS.forall(id => (before.salFault.get(id) != 0) implies (gpu.salFault.get(id) == before.salFault.get(id)))
  val InvNoOutOfBoundsAccess = match gpu.lastAccess {
    | NoAccess => true
    | BufRead(acc) => acc.idx >= 0 and acc.idx < BUF_LEN
    | BufWrite(acc) => acc.idx >= 0 and acc.idx < BUF_LEN and not(acc.faultActive) and gpu.salFault.get(acc.invoc) == 0
  }
  val InvNoWriteRace = BUF_SLOTS.forall(slot => {
    val ws = gpu.writers.get(slot)
    ws.size() <= 1 and ws.forall(invId => gpu.invocs.get(invId).outputSlot == slot)
  })
  val InvBoundedFuel = INVOC_IDS.forall(invId => gpu.invocs.get(invId).fuelUsed >= 0 and gpu.invocs.get(invId).fuelUsed <= MAX_FUEL)
  val InvAll = and { InvFaultLatchMonotonic, InvNoOutOfBoundsAccess, InvNoWriteRace, InvBoundedFuel }
}

module sal_gpu_shader {
  import sal_gpu_shader_core.*
  action step = stepWith(false)
  run faultLatchSuppressesWritesTest = init
    .then(checkedArithOrCast(0, 1)).expect(InvAll and gpu.salFault.get(0) == 1 and gpu.salFault.get(1) == 0 and anyFaulted(gpu))
    .then(guardedWrite(0, 0, 2, false)).expect(InvAll and gpu.salFault.get(0) == 1 and gpu.writers.get(0) == Set() and gpu.lastAccess == NoAccess)
    .then(checkedArithOrCast(0, 2)).expect(InvAll and gpu.salFault.get(0) == 1)
    .then(checkedArithOrCast(1, 0)).expect(InvAll and gpu.salFault.get(0) == 1 and gpu.salFault.get(1) == 0)
    .then(guardedWrite(1, 1, 3, false)).expect(InvAll and gpu.salFault.get(0) == 1 and gpu.salFault.get(1) == 0 and gpu.writers.get(1) == Set(1) and gpu.outputBuf.get(1) == 3 and gpu.lastAccess == BufWrite({ invoc: 1, idx: 1, faultActive: false }))
  run outOfBoundsGuardTest = init
    .then(guardedRead(0, -1)).expect(InvAll and gpu.salFault.get(0) == 4 and gpu.salFault.get(2) == 0 and gpu.lastAccess == NoAccess)
    .then(guardedWrite(2, BUF_LEN, 3, false)).expect(InvAll and gpu.salFault.get(0) == 4 and gpu.salFault.get(2) == 4 and gpu.salFault.get(1) == 0 and gpu.lastAccess == NoAccess)
  run disjointWorkgroupWritesTest = init.then(guardedWrite(0, 0, 1, false)).then(guardedWrite(1, 1, 2, false))
    .then(guardedWrite(2, 2, 3, false)).then(guardedWrite(3, 3, 1, false))
    .then(finishInvocation(0)).then(finishInvocation(1)).then(finishInvocation(2)).then(finishInvocation(3)).then(dispatchComplete)
    .expect(InvAll and not(anyFaulted(gpu)) and gpu.writers.get(0) == Set(0) and gpu.writers.get(1) == Set(1) and gpu.writers.get(2) == Set(2) and gpu.writers.get(3) == Set(3))
}
