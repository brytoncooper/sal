import SAL.HotSwap.Safety

namespace SAL.HotSwap.Examples

def contract : Contract := ⟨10, 20, 30⟩
private def mismatch : Contract := { contract with abiLayoutHash := 21 }

def initial : RuntimeState := {
  dispatch := (∅ : Std.TreeMap SymId Entry).insert 1 ⟨contract, 10, 0⟩
  codePages := (∅ : Std.TreeMap CodeId CodePage).insert 10 ⟨0, 1, contract⟩
  nextEpoch := 1
  mustStore := [100, 101] }

theorem initial_wellFormed : WellFormed initial := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, List.nodup_nil⟩
  · intro symId entry lookup
    by_cases h : symId = 1
    · subst h
      have eqEntry : entry = ⟨contract, 10, 0⟩ := by simpa [initial] using lookup.symm
      subst eqEntry
      simp [initial, Entry.page]
    · simp [initial, Ne.symm h] at lookup
  · intro call member
    cases member
  · intro codeId page _ freed
    simp [initial] at freed
  · intro epoch
    rfl
  · intro codeId page live
    by_cases h : codeId = 10
    · subst h
      have eqPage : page = ⟨0, 1, contract⟩ := by simpa [initial] using live.symm
      subst eqPage
      exact Nat.zero_lt_one
    · simp [initial, Ne.symm h] at live
  · show ([100, 101] : List Nat).Nodup
    simp

private def firstCall := enterCall initial 1 40 [100]
private def swapped := firstCall >>= fun state => applySwap state 1 11 contract true
private def overlap := swapped >>= fun state => enterCall state 1 41 [101]
private def finished := overlap >>= fun state => finishCall state 40 [100]
private def retired := finished >>= fun state => retireCode state 10
private def stagedBad := stageSwap initial 1 11 mismatch true
private def rolledBack := stagedBad.map rollbackSwap
private def stagedGood := stageSwap initial 1 11 contract true

example : firstCall.map (fun state => state.activeCalls.map ActiveCall.epoch) = .ok [0] := rfl
example : swapped.map (fun state => (state.dispatch[1]?.map Entry.epoch, state.swapWork)) =
    .ok (some 1, ⟨1, 1⟩) := rfl
example : overlap.map (fun state =>
    (state.activeCalls.map ActiveCall.codeId, state.activeCalls.map ActiveCall.epoch,
      state.epochPinCount 0, state.epochPinCount 1)) = .ok ([11, 10], [1, 0], 1, 1) := rfl
example : retired.map (fun state =>
    (state.codePages[10]?, state.freedCodes.contains 10, state.epochPinCount 0,
      state.epochPinCount 1, state.activeCalls.flatMap ActiveCall.ownedMust, state.consumedMust)) =
    .ok (none, true, 0, 1, [101], [100]) := rfl
example : (retired >>= fun state => finishCallReturning state 41 [] [101]).map
    (fun state => (state.mustStore, state.consumedMust, state.epochPinCount 1)) =
    .ok ([101], [100], 0) := rfl
example : (firstCall >>= fun state => applySwap state 1 11 mismatch true) =
    .error .abiMismatch := rfl
example : firstCall.map (fun state => applySwapState state 1 11 mismatch true) = firstCall := rfl
example : (firstCall >>= fun state => applySwap state 1 11 contract false) =
    .error .oomCodeAlloc := rfl
example : firstCall.map (fun state => applySwapState state 1 11 contract false) = firstCall := rfl
example : applySwap initial 2 11 contract true = .error .unknownSymbol := rfl
example : applySwapState initial 2 11 contract true = initial := rfl
example : retireCode initial 10 = .error .prematureRetire := rfl
example : (overlap >>= fun state => retireCode state 10) = .error .prematureRetire := rfl
example : (retired >>= fun state => retireCode state 10) = .error .doubleFreeCode := rfl
example : (retired >>= fun state => executeCode state 10) = .error .codeUseAfterFree := rfl
example : (retired >>= fun state => applySwap state 1 10 contract true) = .error .codeIdInUse := rfl
example : (stagedBad >>= tryCommitStagedSwap) = .error .abiMismatch := rfl
example : stagedBad.map (fun s => (s.stagedState.codePages[11]?.isSome, s.stagedState.nextEpoch,
    s.stagedState.swapWork)) = .ok (true, 2, ⟨1, 0⟩) := rfl
example : rolledBack.map (fun s => (s.codePages[11]?, s.codePages[10]?, s.nextEpoch, s.swapWork)) =
    .ok (none, some ⟨0, 1, contract⟩, 1, ⟨0, 0⟩) := rfl
example : (stagedGood >>= tryCommitStagedSwap).map
    (fun s => (s.dispatch[1]?.map Entry.codeId, s.nextEpoch, s.swapWork)) =
    .ok (some 11, 2, ⟨1, 1⟩) := rfl
example : enterCall initial 1 40 [100, 100] = .error .duplicateMust := rfl
example : (firstCall >>= fun state => enterCall state 1 41 [100]) = .error .unknownMust := rfl
example : (firstCall >>= fun state => finishCall state 40 []) = .error .leakedMustOnReturn := rfl
example : (firstCall >>= fun state => finishCallReturning state 40 [100] [100]) =
    .error .duplicateMust := rfl

end SAL.HotSwap.Examples
