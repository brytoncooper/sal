static inline SalDecimal sal_dec_from_f64(double v) {
    if (!(v == v) || !((v - v) == 0.0)) SAL_DEC_TRAP(3);
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.17g", v);
    if (n <= 0 || n >= (int)sizeof(buf)) SAL_DEC_TRAP(3);
    const char *p = buf;
    bool neg = false;
    if (*p == '-') { neg = true; p++; } else if (*p == '+') { p++; }
    SalU256 mag = { { 0, 0, 0, 0 } };
    int32_t scale = 0;
    bool dot = false;
    while (*p && *p != 'e' && *p != 'E') {
        if (*p == '.') { dot = true; p++; continue; }
        if (*p < '0' || *p > '9') SAL_DEC_TRAP(3);
        mag = sal_u256_add(sal_u256_mul_u64(mag, 10ULL), sal_u256_from_u128((sal_u128)(*p - '0')));
        if (dot) scale++;
        p++;
    }
    if (*p == 'e' || *p == 'E') {
        p++;
        bool eneg = false;
        if (*p == '-') { eneg = true; p++; } else if (*p == '+') { p++; }
        int32_t ev = 0;
        while (*p >= '0' && *p <= '9') { ev = ev * 10 + (*p - '0'); p++; }
        scale += eneg ? ev : -ev;
    }
    if (scale < 0) {
        if (-scale > 38) SAL_DEC_TRAP(1);
        mag = sal_u256_mul_pow10(mag, (uint32_t)(-scale));
        scale = 0;
    }
    return sal_dec_mk_wide(neg, mag, (uint32_t)scale);
}
