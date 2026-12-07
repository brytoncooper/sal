module sal_decimal_scope_bug {
  import sal_decimal_scope_core.* from "./sal_decimal_scope"

  // Planted bug: callee forgets sal_rt_dec_keep on an updated edit Decimal param before frame release.
  action step = stepWith(true)
}
