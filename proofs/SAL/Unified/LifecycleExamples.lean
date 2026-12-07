import SAL.Unified.Examples

namespace SAL.Unified.Examples

private def call40 : HotSwap.ActiveCall :=
  ⟨40, 0, 10, 0, runtimeContract sym0Contract, [100]⟩

private def rtEntered : HotSwap.RuntimeState := { initialRuntime with
  activeCalls := [call40]
  epochPinCount := fun epoch => initialRuntime.epochPinCount epoch + if 0 = epoch then 1 else 0
  mustStore := [101] }

private def sysEntered : UnifiedSystem := { initialUnified with runtime := rtEntered }

private def repoV2 : Sace.Repo := initialRepo.applyEdit 0 (some sym0V2)

private def rtSwapped : HotSwap.RuntimeState :=
  HotSwap.applySwapState rtEntered 0 20 (runtimeContract sym0V2.contract) true

private def sysSwapped : UnifiedSystem :=
  ⟨repoV2, initialCache.insert (Sace.contentKey repoV2.contracts sym0V2) (some (some art0V2)),
    rtSwapped, initialCodeStore.insert 20 art0V2⟩

private def rtFinished : HotSwap.RuntimeState := { rtSwapped with
  activeCalls := []
  epochPinCount := fun epoch => rtSwapped.epochPinCount epoch - if 0 = epoch then 1 else 0
  mustStore := [101]
  consumedMust := [100] }

private def sysFinished : UnifiedSystem := { sysSwapped with runtime := rtFinished }

private def rtRetired : HotSwap.RuntimeState := { rtFinished with
  codePages := rtFinished.codePages.erase 10
  freedCodes := rtFinished.freedCodes.insert 10 }

private def sysRetired : UnifiedSystem :=
  { sysFinished with runtime := rtRetired, codeStore := sysFinished.codeStore.erase 10 }

/-- Full non-vacuous pinned-call lifecycle witness:
    `enterCall` (sym 0, page 10, `must` token 100) → live `applyBodyEditSwap` (page 20) →
    pinned call still retrieves `art0V1` (`42`) while dispatch serves `art0V2` →
    `retireUnified 10` rejects `.prematureRetire` → `finishCall` → `retireUnified 10`
    succeeds, preserves `UnifiedWellFormed`, and erases `10` from `codeStore`. -/
theorem unified_pinned_call_lifecycle_witness :
    ∃ rtE sysS rtF sysR,
      HotSwap.enterCall initialRuntime 0 40 [100] = .ok rtE ∧
      UnifiedWellFormed sampleCodec sampleExprOf { initialUnified with runtime := rtE } ∧
      applyBodyEditSwap sampleCodec sampleExprOf
        { initialUnified with runtime := rtE } 0 sym0V2 20 true = .ok sysS ∧
      UnifiedWellFormed sampleCodec sampleExprOf sysS ∧
      (∃ call ∈ sysS.runtime.activeCalls,
        call.codeId = 10 ∧ sysS.codeStore[call.codeId]? = some art0V1 ∧
        Codegen.Wasm.execWasm art0V1.wasm { memory := [], sp := 0 } =
          .ok { stack := [.i64 42], memory := [], sp := 0, trace := [] }) ∧
      sysS.runtime.dispatch[0]?.map HotSwap.Entry.codeId = some 20 ∧
      sysS.codeStore[20]? = some art0V2 ∧
      retireUnified sysS 10 = .error .prematureRetire ∧
      HotSwap.finishCall sysS.runtime 40 [100] = .ok rtF ∧
      UnifiedWellFormed sampleCodec sampleExprOf { sysS with runtime := rtF } ∧
      retireUnified { sysS with runtime := rtF } 10 = .ok sysR ∧
      UnifiedWellFormed sampleCodec sampleExprOf sysR ∧
      sysR.codeStore[10]? = none ∧ sysR.runtime.codePages[10]? = none ∧
      10 ∈ sysR.runtime.freedCodes ∧ sysR.codeStore[20]? = some art0V2 := by
  have hEnter : HotSwap.enterCall initialRuntime 0 40 [100] = .ok rtEntered := rfl
  have hEnteredWF : UnifiedWellFormed sampleCodec sampleExprOf sysEntered :=
    enterCall_preserves_unifiedWF initialUnified_wellFormed hEnter
  obtain ⟨_, _, _, _, _, _, _, hPipe, _, _, _, hSwappedWF, _, _, _, _, _, _,
    _, _, _, _, _, _⟩ :=
    unified_body_edit_hotswap_sound (codec := sampleCodec) (exprOf := sampleExprOf)
      (sys := sysEntered) (id := 0) (entry := entry0) (before := sym0V1) (body := sym0BodyV2)
      (budget := []) (expr := expr0V2) (ty := .unitTy "Psi" .i64) (erased := SAL.erase expr0V2)
      (candidateCode := 20) hEnteredWF rfl rfl rfl rfl expr0V2_compiled
      ⟨rfl, rfl⟩ rfl (by simp [sysEntered, rtEntered, initialRuntime])
  have hFinish : HotSwap.finishCall sysSwapped.runtime 40 [100] = .ok rtFinished := rfl
  have hFinishedWF : UnifiedWellFormed sampleCodec sampleExprOf sysFinished :=
    finishCall_preserves_unifiedWF hSwappedWF hFinish
  have hRetOk : HotSwap.retireCode sysFinished.runtime 10 = .ok rtRetired := rfl
  obtain ⟨hRetWF, _, _, hPageNone, hCodeNone, hFreed10⟩ :=
    retireCode_preserves_unifiedWF hFinishedWF hRetOk
  refine ⟨rtEntered, sysSwapped, rtFinished, sysRetired, hEnter, hEnteredWF, hPipe, hSwappedWF,
    ⟨call40, show call40 ∈ [call40] from List.mem_cons_self, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, hFinish, hFinishedWF, rfl, hRetWF, hCodeNone, hPageNone, hFreed10, rfl⟩

end SAL.Unified.Examples
