import SAL.Extract.Rt.Signed
import SAL.Extract.Rt.Unsigned
/-!
# `SalRt` conversions from unsigned integers

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). `cvtAB` is the total
conversion `FIR` uses after a `CastOk` check (exact whenever the value fits `B`; each form is
one `grind` reasons about); `castAB` is the checked SAL cast (`.cast` out of range).
-/
set_option autoImplicit false

namespace SalRt

def cvtU8I8 (a : UInt8) : Int8 := Int8.ofInt (a.toNat : Int)
def castU8I8 (a : UInt8) : Except SalFault Int8 := if inRangeI8 (valU8 a) then .ok (cvtU8I8 a) else .error .cast
def cvtU8I16 (a : UInt8) : Int16 := Int16.ofInt (a.toNat : Int)
def castU8I16 (a : UInt8) : Except SalFault Int16 := if inRangeI16 (valU8 a) then .ok (cvtU8I16 a) else .error .cast
def cvtU8I32 (a : UInt8) : Int32 := Int32.ofInt (a.toNat : Int)
def castU8I32 (a : UInt8) : Except SalFault Int32 := if inRangeI32 (valU8 a) then .ok (cvtU8I32 a) else .error .cast
def cvtU8I64 (a : UInt8) : Int64 := Int64.ofInt (a.toNat : Int)
def castU8I64 (a : UInt8) : Except SalFault Int64 := if inRangeI64 (valU8 a) then .ok (cvtU8I64 a) else .error .cast
def cvtU8U16 (a : UInt8) : UInt16 := UInt16.ofNat a.toNat
def castU8U16 (a : UInt8) : Except SalFault UInt16 := if inRangeU16 (valU8 a) then .ok (cvtU8U16 a) else .error .cast
def cvtU8U32 (a : UInt8) : UInt32 := UInt32.ofNat a.toNat
def castU8U32 (a : UInt8) : Except SalFault UInt32 := if inRangeU32 (valU8 a) then .ok (cvtU8U32 a) else .error .cast
def cvtU8U64 (a : UInt8) : UInt64 := UInt64.ofNat a.toNat
def castU8U64 (a : UInt8) : Except SalFault UInt64 := if inRangeU64 (valU8 a) then .ok (cvtU8U64 a) else .error .cast
def cvtU16I8 (a : UInt16) : Int8 := Int8.ofInt (a.toNat : Int)
def castU16I8 (a : UInt16) : Except SalFault Int8 := if inRangeI8 (valU16 a) then .ok (cvtU16I8 a) else .error .cast
def cvtU16I16 (a : UInt16) : Int16 := Int16.ofInt (a.toNat : Int)
def castU16I16 (a : UInt16) : Except SalFault Int16 := if inRangeI16 (valU16 a) then .ok (cvtU16I16 a) else .error .cast
def cvtU16I32 (a : UInt16) : Int32 := Int32.ofInt (a.toNat : Int)
def castU16I32 (a : UInt16) : Except SalFault Int32 := if inRangeI32 (valU16 a) then .ok (cvtU16I32 a) else .error .cast
def cvtU16I64 (a : UInt16) : Int64 := Int64.ofInt (a.toNat : Int)
def castU16I64 (a : UInt16) : Except SalFault Int64 := if inRangeI64 (valU16 a) then .ok (cvtU16I64 a) else .error .cast
def cvtU16U8 (a : UInt16) : UInt8 := UInt8.ofNat a.toNat
def castU16U8 (a : UInt16) : Except SalFault UInt8 := if inRangeU8 (valU16 a) then .ok (cvtU16U8 a) else .error .cast
def cvtU16U32 (a : UInt16) : UInt32 := UInt32.ofNat a.toNat
def castU16U32 (a : UInt16) : Except SalFault UInt32 := if inRangeU32 (valU16 a) then .ok (cvtU16U32 a) else .error .cast
def cvtU16U64 (a : UInt16) : UInt64 := UInt64.ofNat a.toNat
def castU16U64 (a : UInt16) : Except SalFault UInt64 := if inRangeU64 (valU16 a) then .ok (cvtU16U64 a) else .error .cast
def cvtU32I8 (a : UInt32) : Int8 := Int8.ofInt (a.toNat : Int)
def castU32I8 (a : UInt32) : Except SalFault Int8 := if inRangeI8 (valU32 a) then .ok (cvtU32I8 a) else .error .cast
def cvtU32I16 (a : UInt32) : Int16 := Int16.ofInt (a.toNat : Int)
def castU32I16 (a : UInt32) : Except SalFault Int16 := if inRangeI16 (valU32 a) then .ok (cvtU32I16 a) else .error .cast
def cvtU32I32 (a : UInt32) : Int32 := Int32.ofInt (a.toNat : Int)
def castU32I32 (a : UInt32) : Except SalFault Int32 := if inRangeI32 (valU32 a) then .ok (cvtU32I32 a) else .error .cast
def cvtU32I64 (a : UInt32) : Int64 := Int64.ofInt (a.toNat : Int)
def castU32I64 (a : UInt32) : Except SalFault Int64 := if inRangeI64 (valU32 a) then .ok (cvtU32I64 a) else .error .cast
def cvtU32U8 (a : UInt32) : UInt8 := UInt8.ofNat a.toNat
def castU32U8 (a : UInt32) : Except SalFault UInt8 := if inRangeU8 (valU32 a) then .ok (cvtU32U8 a) else .error .cast
def cvtU32U16 (a : UInt32) : UInt16 := UInt16.ofNat a.toNat
def castU32U16 (a : UInt32) : Except SalFault UInt16 := if inRangeU16 (valU32 a) then .ok (cvtU32U16 a) else .error .cast
def cvtU32U64 (a : UInt32) : UInt64 := UInt64.ofNat a.toNat
def castU32U64 (a : UInt32) : Except SalFault UInt64 := if inRangeU64 (valU32 a) then .ok (cvtU32U64 a) else .error .cast
def cvtU64I8 (a : UInt64) : Int8 := Int8.ofInt (a.toNat : Int)
def castU64I8 (a : UInt64) : Except SalFault Int8 := if inRangeI8 (valU64 a) then .ok (cvtU64I8 a) else .error .cast
def cvtU64I16 (a : UInt64) : Int16 := Int16.ofInt (a.toNat : Int)
def castU64I16 (a : UInt64) : Except SalFault Int16 := if inRangeI16 (valU64 a) then .ok (cvtU64I16 a) else .error .cast
def cvtU64I32 (a : UInt64) : Int32 := Int32.ofInt (a.toNat : Int)
def castU64I32 (a : UInt64) : Except SalFault Int32 := if inRangeI32 (valU64 a) then .ok (cvtU64I32 a) else .error .cast
def cvtU64I64 (a : UInt64) : Int64 := Int64.ofInt (a.toNat : Int)
def castU64I64 (a : UInt64) : Except SalFault Int64 := if inRangeI64 (valU64 a) then .ok (cvtU64I64 a) else .error .cast
def cvtU64U8 (a : UInt64) : UInt8 := UInt8.ofNat a.toNat
def castU64U8 (a : UInt64) : Except SalFault UInt8 := if inRangeU8 (valU64 a) then .ok (cvtU64U8 a) else .error .cast
def cvtU64U16 (a : UInt64) : UInt16 := UInt16.ofNat a.toNat
def castU64U16 (a : UInt64) : Except SalFault UInt16 := if inRangeU16 (valU64 a) then .ok (cvtU64U16 a) else .error .cast
def cvtU64U32 (a : UInt64) : UInt32 := UInt32.ofNat a.toNat
def castU64U32 (a : UInt64) : Except SalFault UInt32 := if inRangeU32 (valU64 a) then .ok (cvtU64U32 a) else .error .cast

end SalRt
