module sal_decimal_scope_core {
  pure val MAX_DEPTH = 4
  pure val MAX_LOCALS = 3
  pure val MAX_HANDLES = 10
  type DecFrame = { mark: int, locals: List[int], editSlot: int }
  type ReturnEvent = NoReturn | CalleeReturned({ editHandle: int, returned: Set[int], early: bool }) | TopLevelDone | Trapped
  type DecState = { nextId: int, liveHandles: Set[int], handleStack: List[int], keepSet: Set[int], frames: List[DecFrame], lastEvent: ReturnEvent }
  pure val emptyState: DecState = { nextId: 1, liveHandles: Set(), handleStack: [], keepSet: Set(), frames: [], lastEvent: NoReturn }
  pure def listToSet(xs: List[int]): Set[int] = xs.foldl(Set(), (acc, x) => acc.union(Set(x)))
  pure def dropLast(fs: List[DecFrame]): List[DecFrame] = if (fs.length() <= 1) [] else fs.slice(0, fs.length() - 1)

  // Mirrors THREAD_DEC_KEEP + sal_rt_dec_release_from(mark, retKeep).
  pure def releaseFrom(st: DecState, mark: int, extraKeep: Set[int]): DecState = {
    val eff = st.keepSet.union(extraKeep)
    val len = st.handleStack.length()
    val m = if (mark < 0) 0 else if (mark > len) len else mark
    val prefix = if (m == 0) [] else st.handleStack.slice(0, m)
    val drained = if (m >= len) [] else st.handleStack.slice(m, len)
    val survived = drained.foldl([], (acc, id) => if (id.in(eff)) acc.append(id) else acc)
    val freed = drained.foldl(Set(), (acc, id) => if (id.in(eff)) acc else acc.union(Set(id)))
    { ...st, liveHandles: st.liveHandles.exclude(freed), handleStack: prefix.concat(survived), keepSet: Set() }
  }

  var state: DecState
  var before: DecState
  action init = all { state' = emptyState, before' = emptyState }
  action update(updated: DecState): bool = all { state' = updated, before' = state }
  action disabled = all { false, update(state) }

  action enterTopLevel = all { state.frames.length() == 0,
    update({ ...state, nextId: if (state.liveHandles == Set()) 1 else state.nextId,
      frames: [{ mark: state.handleStack.length(), locals: [], editSlot: -1 }], lastEvent: NoReturn }) }
  action allocDecimal = {
    val d = state.frames.length()
    all { d > 0, state.frames[d - 1].locals.length() < MAX_LOCALS, state.nextId <= MAX_HANDLES, {
      val id = state.nextId
      val top = state.frames[d - 1]
      update({ ...state, nextId: id + 1, liveHandles: state.liveHandles.union(Set(id)), handleStack: state.handleStack.append(id),
        frames: state.frames.replaceAt(d - 1, { ...top, locals: top.locals.append(id) }), lastEvent: NoReturn })
    }}
  }
  action allocTempDecimal = all { state.frames.length() > 0, state.nextId <= MAX_HANDLES,
    update({ ...state, nextId: state.nextId + 1, liveHandles: state.liveHandles.union(Set(state.nextId)),
      handleStack: state.handleStack.append(state.nextId), lastEvent: NoReturn }) }
  action callCallee(editSlot: int): bool = {
    val d = state.frames.length()
    all { d > 0, d < MAX_DEPTH, editSlot == -1 or (editSlot >= 0 and editSlot < state.frames[d - 1].locals.length()),
      update({ ...state, frames: state.frames.append({ mark: state.handleStack.length(), locals: [], editSlot: editSlot }), lastEvent: NoReturn }) }
  }
  action writeEditParam = {
    val d = state.frames.length()
    all { d >= 2, state.frames[d - 1].editSlot >= 0, state.nextId <= MAX_HANDLES, {
      val id = state.nextId
      val slot = state.frames[d - 1].editSlot
      val caller = state.frames[d - 2]
      update({ ...state, nextId: id + 1, liveHandles: state.liveHandles.union(Set(id)), handleStack: state.handleStack.append(id),
        frames: state.frames.replaceAt(d - 2, { ...caller, locals: caller.locals.replaceAt(slot, id) }), lastEvent: NoReturn })
    }}
  }
  action returnFromCallee(retHandles: List[int], isEarly: bool, bugForgetEditKeep: bool): bool = {
    val d = state.frames.length()
    all { d >= 2, {
      val callee = state.frames[d - 1]
      val caller = state.frames[d - 2]
      val retSet = listToSet(retHandles)
      val editH = if (callee.editSlot >= 0) caller.locals[callee.editSlot] else -1
      val kept = if (bugForgetEditKeep or editH <= 0) retSet else retSet.union(Set(editH))
      val rel = releaseFrom(state, callee.mark, kept)
      val nextCaller = { ...caller, locals: caller.locals.concat(retHandles) }
      all { retHandles.length() <= 2, retSet.subseteq(listToSet(callee.locals)), caller.locals.length() + retHandles.length() <= MAX_LOCALS,
        update({ ...rel, frames: dropLast(rel.frames).replaceAt(d - 2, nextCaller),
          lastEvent: CalleeReturned({ editHandle: editH, returned: retSet, early: isEarly }) }) }
    }}
  }
  action topLevelReturn = all { state.frames.length() == 1, update({ ...releaseFrom(state, 0, Set()), frames: [], lastEvent: TopLevelDone }) }
  action trapUnwind = all { state.frames.length() > 0, update({ ...releaseFrom(state, 0, Set()), frames: [], lastEvent: Trapped }) }
  action stepCalleeReturn(bugForgetEditKeep: bool): bool = {
    val d = state.frames.length()
    all { d >= 2, {
      val ls = state.frames[d - 1].locals
      nondet isEarly = Set(false, true).oneOf()
      any {
        returnFromCallee([], isEarly, bugForgetEditKeep),
        if (ls.length() >= 1) { nondet i = 0.to(ls.length() - 1).oneOf() returnFromCallee([ls[i]], isEarly, bugForgetEditKeep) } else disabled,
        if (ls.length() >= 2) { nondet i = 0.to(ls.length() - 1).oneOf() nondet j = 0.to(ls.length() - 1).oneOf()
          all { i != j, returnFromCallee([ls[i], ls[j]], isEarly, bugForgetEditKeep) } } else disabled,
      }
    }}
  }
  action stepWith(bugForgetEditKeep: bool): bool =
    if (state.frames.length() == 0) enterTopLevel
    else {
      nondet editSlot = (-1).to(state.frames[state.frames.length() - 1].locals.length() - 1).oneOf()
      any { allocDecimal, allocTempDecimal, callCallee(editSlot), writeEditParam, stepCalleeReturn(bugForgetEditKeep), topLevelReturn, trapUnwind }
    }

  val handleSet = listToSet(state.handleStack)
  val allFrameHandles = state.frames.foldl(Set(), (acc, f) => acc.union(listToSet(f.locals)))
  val InvNoUseAfterFree = and {
    allFrameHandles.subseteq(state.liveHandles), allFrameHandles.subseteq(handleSet),
    match state.lastEvent { | CalleeReturned(ev) => ev.returned.subseteq(state.liveHandles) and (ev.editHandle == -1 or ev.editHandle.in(state.liveHandles)) | _ => true },
  }
  val InvZeroLeaksAtTopLevel = (state.frames.length() == 0) implies (state.liveHandles == Set() and state.handleStack == [] and state.keepSet == Set())
  val InvEditParamPreserved = match state.lastEvent { | CalleeReturned(ev) => ev.editHandle == -1 or (ev.editHandle.in(state.liveHandles) and ev.editHandle.in(handleSet)) | _ => true }
  val InvHandleStackConsistent = and {
    handleSet == state.liveHandles, state.handleStack.length() == state.liveHandles.size(),
    state.frames.indices().forall(i => state.frames[i].mark >= 0 and state.frames[i].mark <= state.handleStack.length() and (i == 0 or state.frames[i - 1].mark <= state.frames[i].mark)),
  }
  val InvAll = and { InvNoUseAfterFree, InvZeroLeaksAtTopLevel, InvEditParamPreserved, InvHandleStackConsistent }
}

module sal_decimal_scope {
  import sal_decimal_scope_core.*
  action step = stepWith(false)
  run nestedAggregateReturnTest = init.then(enterTopLevel).then(allocDecimal).then(callCallee(-1)).then(allocDecimal).then(allocTempDecimal).then(allocDecimal).then(returnFromCallee([2, 4], false, false)).expect(InvAll and state.frames[0].locals == [1, 2, 4] and state.liveHandles == Set(1, 2, 4)).then(topLevelReturn).expect(InvAll and state.frames == [] and state.liveHandles == Set())
  run editParamEarlyReturnTest = init.then(enterTopLevel).then(allocDecimal).then(callCallee(0)).then(allocTempDecimal).then(writeEditParam).then(returnFromCallee([], true, false)).expect(InvAll and state.frames[0].locals == [3] and 3.in(state.liveHandles) and not(2.in(state.liveHandles))).then(topLevelReturn).expect(InvAll and state.frames == [] and state.liveHandles == Set())
  run trapUnwindZeroLeaksTest = init.then(enterTopLevel).then(allocDecimal).then(callCallee(0)).then(allocDecimal).then(writeEditParam).then(callCallee(-1)).then(allocTempDecimal).then(trapUnwind).expect(InvAll and state.frames == [] and state.liveHandles == Set() and state.handleStack == [])
}
