import SAL.Calls.Runtime
import SAL.LedgerLemmas

namespace SAL.Calls

theorem _root_.SAL.Value.mustIds_nodup (v : Value) : v.mustIds.Nodup := by
  induction v with
  | number _ _ | bool _ | unit => exact List.nodup_nil
  | resource _ _ => simp [Value.mustIds]
  | secret _ ih => exact ih

theorem _root_.SAL.Value.mem_mustIds_iff (v : Value) (id : Nat) : id ∈ v.mustIds ↔ v.owns id = 1 := by
  induction v with
  | number _ _ | bool _ | unit => simp [Value.mustIds, Value.owns]
  | resource _ tid =>
    simp only [Value.mustIds, Value.owns, List.mem_singleton]
    by_cases h : id = tid
    · subst h; simp
    · simp [h]
  | secret _ ih => exact ih

theorem RuntimeFrameEq.refl (rt : HotSwap.RuntimeState) : RuntimeFrameEq rt rt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RuntimeFrameEq.trans {a b c : HotSwap.RuntimeState}
    (h1 : RuntimeFrameEq a b) (h2 : RuntimeFrameEq b c) : RuntimeFrameEq a c :=
  ⟨h2.dispatch.trans h1.dispatch, h2.codePages.trans h1.codePages,
   h2.activeCalls.trans h1.activeCalls, h2.epochPinCount.trans h1.epochPinCount,
   h2.freedCodes.trans h1.freedCodes, h2.nextEpoch.trans h1.nextEpoch,
   h2.swapWork.trans h1.swapWork⟩

theorem _root_.SAL.Ledger.spent_lt_of_balanced {ledger : Ledger} {store : Store} {frame : Nat → Nat}
    (hBal : ledger.Balanced store frame) {id : Nat} (hSp : id ∈ ledger.spent) : id < ledger.next := by
  have h := hBal id; have hPos := List.count_pos_iff.mpr hSp
  by_cases hLt : id < ledger.next
  · exact hLt
  · simp [hLt] at h; omega

theorem LedgerSynced.live_tracked {rt : HotSwap.RuntimeState} {ledger : Ledger}
    (h : LedgerSynced rt ledger) {id : Nat} (hLt : id < ledger.next) (hLive : id ∉ ledger.spent) :
    id ∈ rt.mustStore ∨ id ∈ activeOwnedMust rt := by
  have hc := h.ledgerCount id; simp [hLt] at hc
  have hMem : id ∈ HotSwap.mustLedger rt := List.count_pos_iff.mp (by omega)
  simp only [HotSwap.mustLedger, List.mem_append] at hMem
  rcases hMem with (hStore | hAct) | hCon
  · exact .inl hStore
  · exact .inr hAct
  · exact False.elim (hLive ((h.consumedEq id).mp hCon))

theorem LedgerSynced.spent_not_in_mustStore {rt : HotSwap.RuntimeState} {ledger : Ledger}
    (h : LedgerSynced rt ledger) {id : Nat} (hSp : id ∈ ledger.spent) : id ∉ rt.mustStore := by
  intro hStore
  have hc := h.ledgerCount id; simp only [HotSwap.mustLedger, List.count_append] at hc
  have h1 := List.count_pos_iff.mpr hStore
  have h2 := List.count_pos_iff.mpr ((h.consumedEq id).mpr hSp)
  by_cases hLt : id < ledger.next
  · simp [hLt] at hc; omega
  · simp [hLt] at hc; omega

theorem LedgerSynced.toCallSync {rt : HotSwap.RuntimeState} {ledger : Ledger}
    (h : LedgerSynced rt ledger) : CallLedgerSync rt ledger :=
  ⟨h.ledgerCount, fun id hCon => (h.consumedEq id).mp hCon, fun _ hSp => h.spent_not_in_mustStore hSp⟩

theorem CallLedgerSync.toLedgerSynced {rt : HotSwap.RuntimeState} {ledger : Ledger}
    (hSync : CallLedgerSync rt ledger) (hSpentLt : ∀ id ∈ ledger.spent, id < ledger.next)
    (hActiveClean : ∀ id ∈ activeOwnedMust rt, id ∉ ledger.spent) : LedgerSynced rt ledger := by
  refine ⟨hSync.ledgerCount, fun id => ⟨hSync.consumedSub id, fun hSp => ?_⟩⟩
  have hc := hSync.ledgerCount id; simp [hSpentLt id hSp] at hc
  have hMem : id ∈ HotSwap.mustLedger rt := List.count_pos_iff.mp (by omega)
  simp only [HotSwap.mustLedger, List.mem_append] at hMem
  rcases hMem with (hStore | hAct) | hCon
  · exact False.elim (hSync.spentNotStored id hSp hStore)
  · exact False.elim (hActiveClean id hAct hSp)
  · exact hCon

/-- A spent ID in any `LedgerSynced` runtime is rejected by `HotSwap.enterCall` with `.unknownMust`. -/
theorem LedgerSynced.spent_enterCall_unknownMust {rt : HotSwap.RuntimeState} {ledger : Ledger}
    {symId : HotSwap.SymId} {callId id : Nat} {entry : HotSwap.Entry} {page : HotSwap.CodePage}
    (hSync : LedgerSynced rt ledger) (hDisp : rt.dispatch[symId]? = some entry)
    (hExec : HotSwap.executeCode rt entry.codeId = .ok page)
    (hUnused : rt.activeCalls.any (fun c => c.callId == callId) = false) (hSp : id ∈ ledger.spent) :
    HotSwap.enterCall rt symId callId [id] = .error .unknownMust := by
  have hNot : id ∉ rt.mustStore := hSync.spent_not_in_mustStore hSp
  have hNodup : ([id] : List Nat).Nodup := by simp
  have hNoPerm : ([id] ++ rt.mustStore.filter (fun x => !([id]).contains x)).isPerm rt.mustStore = false := by
    cases hP : ([id] ++ rt.mustStore.filter (fun x => !([id]).contains x)).isPerm rt.mustStore with
    | false => rfl
    | true =>
      have hCnt := (List.isPerm_iff.mp hP).count_eq id
      have hZero : rt.mustStore.count id = 0 := List.count_eq_zero.mpr hNot
      simp only [List.count_append, List.count_singleton_self] at hCnt; omega
  unfold HotSwap.enterCall
  simp only [hDisp, hExec, hUnused, Bool.false_eq_true, ↓reduceIte, hNodup,
    not_true_eq_false, hNoPerm]

end SAL.Calls
