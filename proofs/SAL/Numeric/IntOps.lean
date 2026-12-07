import SAL.Numeric.IntWidth

namespace SAL.Numeric

def FixedInt.mkChecked (w : IntWidth) (n : Int) (err : ArithError) :
    Except ArithError (FixedInt w) :=
  if h : inRange w n then .ok ⟨n, h⟩ else .error err

def FixedInt.ofInt (w : IntWidth) (n : Int) : Except ArithError (FixedInt w) :=
  FixedInt.mkChecked w n .outOfRange

def checkedAdd {w : IntWidth} (a b : FixedInt w) : Except ArithError (FixedInt w) :=
  FixedInt.mkChecked w (a.val + b.val) .overflow

def checkedSub {w : IntWidth} (a b : FixedInt w) : Except ArithError (FixedInt w) :=
  FixedInt.mkChecked w (a.val - b.val) .overflow

def checkedMul {w : IntWidth} (a b : FixedInt w) : Except ArithError (FixedInt w) :=
  FixedInt.mkChecked w (a.val * b.val) .overflow

def checkedDiv {w : IntWidth} (a b : FixedInt w) : Except ArithError (FixedInt w) :=
  if b.val = 0 then
    .error .divByZero
  else
    FixedInt.mkChecked w (Int.tdiv a.val b.val) .overflow

def checkedRem {w : IntWidth} (a b : FixedInt w) : Except ArithError (FixedInt w) :=
  if b.val = 0 then
    .error .divByZero
  else if w.isSigned && decide (a.val = w.minVal) && decide (b.val = -1) then
    .error .overflow
  else
    FixedInt.mkChecked w (Int.tmod a.val b.val) .overflow

def widen {src dst : IntWidth} (h : CanWiden src dst) (x : FixedInt src) : FixedInt dst :=
  ⟨x.val, canWiden_inRange h x.valid⟩

def narrow {src : IntWidth} (dst : IntWidth) (x : FixedInt src) :
    Except ArithError (FixedInt dst) :=
  FixedInt.mkChecked dst x.val .outOfRange

end SAL.Numeric
