private func salCheckDec(_ input: Decimal) -> Decimal {
    var v = input
    if v.isNaN || !v.isFinite { preconditionFailure("SAL Decimal overflow") }
    if v.isZero { return Decimal(0) }
    NSDecimalCompact(&v)
    let scale = v.exponent < 0 ? -v.exponent : 0
    if scale > 28 { preconditionFailure("SAL Decimal scale overflow") }
    let mag = v < 0 ? -v : v
    let scaled = mag * Decimal(sign: .plus, exponent: scale, significand: 1)
    let maxCoeff = Decimal(string: "9999999999999999999999999999999999")!
    if scaled.isNaN || scaled > maxCoeff { preconditionFailure("SAL Decimal overflow") }
    return v
}
private func salDecLit(_ s: String) -> Decimal {
    guard let d = Decimal(string: s) else { preconditionFailure("invalid SAL Decimal literal") }
    return salCheckDec(d)
}
private func salDecAdd(_ a: Decimal, _ b: Decimal) -> Decimal {
    var x = a; var y = b; var out = Decimal()
    if NSDecimalAdd(&out, &x, &y, .plain) != .noError { preconditionFailure("SAL Decimal add overflow") }
    return salCheckDec(out)
}
private func salDecSub(_ a: Decimal, _ b: Decimal) -> Decimal {
    var x = a; var y = b; var out = Decimal()
    if NSDecimalSubtract(&out, &x, &y, .plain) != .noError { preconditionFailure("SAL Decimal sub overflow") }
    return salCheckDec(out)
}
private func salDecMul(_ a: Decimal, _ b: Decimal) -> Decimal {
    var x = a; var y = b; var out = Decimal()
    if NSDecimalMultiply(&out, &x, &y, .plain) != .noError { preconditionFailure("SAL Decimal mul overflow") }
    return salCheckDec(out)
}
private func salDecFromScaled(_ m: Int64, _ s: Int64) -> Decimal {
    if s < 0 || s > 28 { preconditionFailure("SAL Decimal scale out of range") }
    let d = Decimal(sign: m < 0 ? .minus : .plus, exponent: -Int(s), significand: Decimal(m.magnitude))
    return salCheckDec(d)
}
private func salDecScale(_ input: Decimal) -> Int64 {
    let v = salCheckDec(input)
    if v.isZero { return 0 }
    return Int64(v.exponent < 0 ? -v.exponent : 0)
}
private func salDecMantissa(_ input: Decimal) -> Int64 {
    let v = salCheckDec(input)
    if v.isZero { return 0 }
    let s = v.exponent < 0 ? -v.exponent : 0
    let scaled = v * Decimal(sign: .plus, exponent: s, significand: 1)
    guard let res = Int64(scaled.description) else { preconditionFailure("SAL Decimal mantissa out of Int64") }
    return res
}
private func salDecToInt<T: FixedWidthInteger>(_ input: Decimal, _ ty: T.Type) -> T {
    var src = salCheckDec(input); var out = Decimal()
    NSDecimalRound(&out, &src, 0, src < 0 ? .up : .down)
    guard let res = T(out.description) else { preconditionFailure("SAL Decimal cast out of range") }
    return res
}
private func salFloatToDec(_ v: Double) -> Decimal {
    guard v.isFinite else { preconditionFailure("SAL non-finite float to Decimal") }
    return salCheckDec(Decimal(v))
}
