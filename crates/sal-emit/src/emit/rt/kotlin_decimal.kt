private val SAL_DEC_MAX_COEFF = BigInteger("9999999999999999999999999999999999")
private val SAL_U64_MAX_BI = BigInteger("18446744073709551615")
private fun salCheckDec(v: BigDecimal): BigDecimal {
    if (v.compareTo(BigDecimal.ZERO) == 0) return BigDecimal.ZERO
    val n = v.stripTrailingZeros()
    val norm = if (n.scale() < 0) n.setScale(0) else n
    if (norm.scale() > 28) throw ArithmeticException("SAL Decimal scale overflow")
    if (norm.unscaledValue().abs() > SAL_DEC_MAX_COEFF) throw ArithmeticException("SAL Decimal overflow")
    return norm
}
private fun salDecLit(s: String): BigDecimal = salCheckDec(BigDecimal(s))
private fun salDecAdd(a: BigDecimal, b: BigDecimal): BigDecimal = salCheckDec(a.add(b))
private fun salDecSub(a: BigDecimal, b: BigDecimal): BigDecimal = salCheckDec(a.subtract(b))
private fun salDecMul(a: BigDecimal, b: BigDecimal): BigDecimal = salCheckDec(a.multiply(b))
private fun salDecNeg(a: BigDecimal): BigDecimal = salCheckDec(a.negate())
private fun salDecFromScaled(m: Long, s: Long): BigDecimal {
    if (s < 0L || s > 28L) throw ArithmeticException("SAL Decimal scale out of range")
    return salCheckDec(BigDecimal.valueOf(m, s.toInt()))
}
private fun salDecMantissa(v: BigDecimal): Long = salCheckDec(v).unscaledValue().longValueExact()
private fun salDecScale(v: BigDecimal): Long = salCheckDec(v).scale().toLong()
private fun salDecToSigned(v: BigDecimal, min: Long, max: Long): Long {
    val bi = salCheckDec(v).setScale(0, RoundingMode.DOWN).toBigInteger()
    if (bi < BigInteger.valueOf(min) || bi > BigInteger.valueOf(max)) throw ArithmeticException("SAL Decimal cast out of range")
    return bi.longValueExact()
}
private fun salDecToU64(v: BigDecimal): ULong {
    val bi = salCheckDec(v).setScale(0, RoundingMode.DOWN).toBigInteger()
    if (bi < BigInteger.ZERO || bi > SAL_U64_MAX_BI) throw ArithmeticException("SAL Decimal cast out of range")
    return bi.toString().toULong()
}
private fun salFloatToDec(v: Double): BigDecimal {
    if (v.isNaN() || v.isInfinite()) throw ArithmeticException("SAL non-finite float to Decimal")
    return salCheckDec(BigDecimal.valueOf(v))
}
