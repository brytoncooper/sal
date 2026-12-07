import SAL.Check.Algorithm
import SAL.Check.GuardProofs
import SAL.SoundResult

namespace SAL

attribute [local simp] bind_ok pure_except

open Check in
theorem check_complete (typing : HasType budget input expr ty output) :
    check budget input expr = .ok (ty, output) := by
  induction typing with
  | number | bool | unit | newMust => rfl
  | read found copy =>
    simp [check, lookupType_ok.mpr found, require, copy]
  | take found =>
    simp [check, lookupType_ok.mpr found, requireMust]
  | consume _ ih =>
    simp [check, ih, requireMust]
  | letIn _ _ leave ihInit ihBody =>
    simp [check, ihInit, ihBody, closeScope, require, leave]
  | ite _ _ _ ihCondition ihYes ihNo =>
    simp [check, ihCondition, ihYes, ihNo, require]
  | add _ _ ihLeft ihRight =>
    simp [check, ihLeft, ihRight, require]
  | secret _ copy ih =>
    simp [check, ih, require, copy]
  | @emit budget input arg actual output effect _ allowed safe ih =>
    have permitted : requireEffect budget effect actual = .ok () :=
      requireEffect_ok.mpr ⟨allowed, safe⟩
    simp [check, ih, permitted]
  | budget _ subset ih =>
    simp [check, require, budgetWithin_true.mpr subset, ih]

end SAL
