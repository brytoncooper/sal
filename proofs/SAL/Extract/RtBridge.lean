import SAL.Extract.RtBridge.Core
import SAL.Extract.RtBridge.Signed
import SAL.Extract.RtBridge.Unsigned
import SAL.Extract.RtBridge.CastSigned
import SAL.Extract.RtBridge.CastUnsigned

/-!
# `SalRt` agrees with `SAL.Numeric`

For all eight integer widths: `add`, `sub`, `mul`, `div`, `rem` of `SalRt` agree with
`SAL.Numeric.checkedAdd` … `checkedRem`, and all 56 checked casts agree with
`SAL.Numeric.narrow` — the same exact integer, or the corresponding fault (`faultOf`).
So a property kernel-checked against extracted code is a property of SAL's semantics.
-/
