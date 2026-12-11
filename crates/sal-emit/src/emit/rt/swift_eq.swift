protocol SalEq { func salEq(_ other: Self) -> Bool }
protocol SalEqScalar: SalEq, Equatable {}
extension SalEqScalar { func salEq(_ other: Self) -> Bool { self == other } }
extension Int8: SalEqScalar {}
extension Int16: SalEqScalar {}
extension Int32: SalEqScalar {}
extension Int64: SalEqScalar {}
extension UInt8: SalEqScalar {}
extension UInt16: SalEqScalar {}
extension UInt32: SalEqScalar {}
extension UInt64: SalEqScalar {}
extension Double: SalEqScalar {}
extension Float: SalEqScalar {}
extension Bool: SalEqScalar {}
extension String: SalEq { func salEq(_ other: String) -> Bool { self.utf8.elementsEqual(other.utf8) } }
extension Array: SalEq where Element: SalEq {
    func salEq(_ other: [Element]) -> Bool { count == other.count && zip(self, other).allSatisfy { $0.salEq($1) } }
}
extension ArraySlice: SalEq where Element: SalEq {
    func salEq(_ other: ArraySlice<Element>) -> Bool { count == other.count && zip(self, other).allSatisfy { $0.salEq($1) } }
}
