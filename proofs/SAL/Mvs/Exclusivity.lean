import SAL.Mvs.Observation

namespace SAL.Mvs

def Arg.separate (left right : Arg) : Prop :=
  left.root ≠ right.root ∨ (left.action.shared = true ∧ right.action.shared = true)

theorem exclusive_pairwise (args : List Arg) :
    exclusive args = true ↔ args.Pairwise Arg.separate := by
  induction args with
  | nil => simp [exclusive]
  | cons head tail ih =>
    simp [exclusive, List.all_eq_true, List.pairwise_cons, ih, Arg.compatible, Arg.separate]

def ExclusiveCalls : Program → Prop
  | .done | .ret _ => True
  | .bind _ body => ExclusiveCalls body
  | .call args next => args.Pairwise Arg.separate ∧ ExclusiveCalls next
  | .branch _ yes no => ExclusiveCalls yes ∧ ExclusiveCalls no

theorem WellTyped.exclusive (typed : WellTyped context program post) :
    ExclusiveCalls program := by
  induction program generalizing context post with
  | done | ret => trivial
  | bind initial body ih =>
    obtain ⟨_, _, bodyType⟩ := typed
    exact ih bodyType
  | call args next ih =>
    obtain ⟨legal, _, _, nextType⟩ := typed
    exact ⟨(exclusive_pairwise args).mp legal, ih nextType⟩
  | branch root yes no ihYes ihNo =>
    obtain ⟨_, yesType, noType⟩ := typed
    exact ⟨ihYes yesType, ihNo noType⟩

theorem isolate_frame {id : Nat}
    (h : Accounts heap (before ++ .buffer id payload :: after)) :
    ∃ isolated target, heap.isolate id = .ok (isolated, target) ∧
      isolated.blocks[target]? = some (.buffer 0 payload) ∧
      liveReferences ((before ++ after).map Cell.ref) target = 0 ∧
      Accounts isolated (before ++ .buffer target payload :: after) ∧
      IsolateSpec heap isolated id target payload
        (liveReferences ((before ++ after).map Cell.ref) id) := by
  obtain ⟨isolated, target, step, account, found, onlyOwner, spec⟩ :=
    (h.perm List.perm_middle).isolate
  rw [claims_length] at spec
  exact ⟨isolated, target, step, found, by rw [← claims_length, onlyOwner]; rfl,
    account.perm List.perm_middle.symm, spec⟩

end SAL.Mvs
