import SAL.Phase1.ClosuresCancel
import SAL.Phase1.CancelSafety
import SAL.Phase1.SuspendPoly
import SAL.Phase1.SymbolicRegions
import SAL.Phase1.CryptoSecret

/-!
# Phase 1.0.1 formal models

* `ClosuresCancel` / `CancelSafety`: closure capture exclusivity, linear `must` conservation
  across structured cancellation, no orphaned obligation, no double-consume.
* `SuspendPoly`: transitive `may_suspend` and higher-order effect polymorphism.
* `SymbolicRegions`: task-scoped region non-escape and O(1) collective reclamation.
* `CryptoSecret`: `Secret<T>` scrub-on-drop and `PostQuantumStrict` non-downgrade.
-/
