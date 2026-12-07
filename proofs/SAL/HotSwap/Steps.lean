import SAL.HotSwap.Calls
import SAL.HotSwap.Swap

namespace SAL.HotSwap

inductive SwapStep : RuntimeState → RuntimeState → Prop where
  | enter : enterCall state symId callId mustIds = .ok next → SwapStep state next
  | finish : finishCallReturning state callId consumed returned = .ok next → SwapStep state next
  | swap : applySwap state symId candidateCode candidateContract allocOk = .ok next →
      SwapStep state next
  | retire : retireCode state codeId = .ok next → SwapStep state next

/-- A failed operation leaves the state unchanged and so is represented by stuttering. -/
inductive SwapSteps : RuntimeState → RuntimeState → Prop where
  | refl : SwapSteps state state
  | tail : SwapSteps start state → SwapStep state next → SwapSteps start next

end SAL.HotSwap
