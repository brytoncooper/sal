import SAL.Calls.Syntax
import SAL.Calls.Typing
import SAL.Calls.TypingInv
import SAL.Calls.System
import SAL.Calls.RuntimeTypes
import SAL.Calls.Runtime
import SAL.Calls.MustSync
import SAL.Calls.MustStep
import SAL.Calls.MustTransfer
import SAL.Calls.PinLemmas
import SAL.Calls.FinishLemmas
import SAL.Calls.SoundnessAux
import SAL.Calls.SoundnessStep
import SAL.Calls.SoundnessCall
import SAL.Calls.SoundnessEval
import SAL.Calls.Soundness
import SAL.Calls.HotSwapBridge
import SAL.Calls.ImpactBridge
import SAL.Calls.ExampleFixture
import SAL.Calls.ExampleWF
import SAL.Calls.ExampleEval
import SAL.Calls.ExampleMust
import SAL.Calls.Examples

/-!
# SAL Inter-Symbol Live Calls (`SAL.InterSymbolCalls`)

Proves end-to-end soundness of live multi-symbol `.callSym` dispatch through
`HotSwap.RuntimeState.dispatch`, coupled to SACE's exact static reverse-dependency call graph:

1. `SAL.Calls.inter_symbol_call_sound` & `SAL.Calls.evalSymbol_sound`: type preservation,
   transitive effect-budget containment, zero `Secret` values at sinks across all callees,
   exact linear `must` ownership conservation reconciled with `HotSwap.RuntimeState`
   (`LedgerSynced`), and clean epoch-pin release.
2. `SAL.Calls.hotswap_preserves_caller_soundness`: contract-preserving O(1) body hot-swap on a
   callee has `workSet = [callee]`, preserves `CallSystemWellFormed`, and routes unmodified callers
   to the new callee artifact with full soundness.
3. `SAL.Calls.contract_change_forces_caller_impact`: changing a callee's contract forces every
   calling symbol into `Sace.workSet` (via `IndexExact`) and rejects live swap with `.abiMismatch`.
-/
