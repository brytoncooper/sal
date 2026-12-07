namespace SAL.GpuShader

/-- SAL effect tags forbidden on GPU compute shaders. -/
inductive GpuEffect where
  | alloc | io | log | net | hw | ffi
  deriving DecidableEq, Repr

/-- Model of SAL types partitioned into GPU-legal and host-only types. -/
inductive SalTy where
  | float32 | int32 | uint32 | bool | unit
  | struct (fields : List SalTy)
  | array (elem : SalTy) (len : Nat)
  | int64 | uint64 | int8 | int16 | uint8 | uint16 | float64
  | decimal | string | bytes
  | list (elem : SalTy) | map (k v : SalTy) | pool (elem : SalTy)
  | idTy | secret (inner : SalTy) | option (inner : SalTy)
  | result (ok err : SalTy) | mustRecord (fields : List SalTy) | choice
  deriving Repr

/-- Inductive predicate characterizing WGSL GPU-admissible SAL types. -/
inductive GpuAdmissibleTy : SalTy → Prop where
  | float32 : GpuAdmissibleTy .float32
  | int32 : GpuAdmissibleTy .int32
  | uint32 : GpuAdmissibleTy .uint32
  | bool : GpuAdmissibleTy .bool
  | unit : GpuAdmissibleTy .unit
  | struct {fs : List SalTy} :
      (∀ t, t ∈ fs → GpuAdmissibleTy t) → GpuAdmissibleTy (.struct fs)
  | array {elem : SalTy} {len : Nat} :
      0 < len → GpuAdmissibleTy elem → GpuAdmissibleTy (.array elem len)

/-- Types forbidden on GPU: heap/dynamic, 64-bit, sub-32-bit, decimal, secret, linear, choice, or empty arrays. -/
def IsHeapOrIllegal64 : SalTy → Prop
  | .int64 | .uint64 | .int8 | .int16 | .uint8 | .uint16 | .float64
  | .decimal | .string | .bytes | .list _ | .map _ _ | .pool _
  | .idTy | .secret _ | .option _ | .result _ _ | .mustRecord _ | .choice => True
  | .array _ 0 => True
  | _ => False

theorem gpu_excludes_heap_and_64bit {ty : SalTy} (h : GpuAdmissibleTy ty) :
    ¬ IsHeapOrIllegal64 ty := by
  cases h with
  | float32 | int32 | uint32 | bool | unit | struct _ =>
    intro hf
    exact hf
  | @array elem len hpos _ =>
    cases len with
    | zero => exact False.elim (Nat.lt_irrefl 0 hpos)
    | succ _ =>
      intro hf
      exact hf

/-- Parameter passing mode matching SAL MVS (`read`, `edit`, `take`). -/
inductive ParamMode where
  | read | edit | take
  deriving DecidableEq, Repr

/-- Pairwise distinct `edit` parameter slot bindings (no aliasing). -/
def NoAliasEdit : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoAliasEdit xs

/-- Static call graph of a SAL shader module. -/
structure CallGraph where
  callees : Nat → List Nat

/-- Acyclicity witnessed by a strictly decreasing topological rank function. -/
def CallGraphAcyclic (cg : CallGraph) (rank : Nat → Nat) : Prop :=
  ∀ f g, g ∈ cg.callees f → rank g < rank f

/-- Signature metadata for a GPU shader function. -/
structure GpuFnSpec where
  fnId : Nat
  effects : List GpuEffect
  params : List (ParamMode × SalTy)
  retTy : SalTy
  editSlots : List Nat

/-- Full static admissibility contract enforced by the WGSL emitter. -/
structure GpuAdmissibleFn (cg : CallGraph) (rank : Nat → Nat) (fn : GpuFnSpec) : Prop where
  pure : fn.effects = []
  paramsOk : ∀ p, p ∈ fn.params → GpuAdmissibleTy p.2 ∧ p.2 ≠ .unit
  retOk : GpuAdmissibleTy fn.retTy
  noAlias : NoAliasEdit fn.editSlots
  acyclic : CallGraphAcyclic cg rank

end SAL.GpuShader
