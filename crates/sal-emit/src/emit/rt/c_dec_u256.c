__extension__ typedef __int128 sal_i128;
__extension__ typedef unsigned __int128 sal_u128;
typedef struct { sal_i128 mantissa; uint8_t scale; } SalDecimal;
typedef struct { uint64_t w[4]; } SalU256;

static inline sal_u128 sal_dec_abs(sal_i128 m) {
    return m < 0 ? (sal_u128)(-(m + 1)) + 1U : (sal_u128)m;
}
static inline SalU256 sal_u256_from_u128(sal_u128 v) {
    return (SalU256){ { (uint64_t)v, (uint64_t)(v >> 64), 0ULL, 0ULL } };
}
static inline int sal_u256_cmp(SalU256 a, SalU256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}
static inline SalU256 sal_u256_add(SalU256 a, SalU256 b) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 c = 0;
    for (int i = 0; i < 4; i++) { sal_u128 s = (sal_u128)a.w[i] + b.w[i] + c; r.w[i] = (uint64_t)s; c = s >> 64; }
    return r;
}
static inline SalU256 sal_u256_sub(SalU256 a, SalU256 b) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 br = 0;
    for (int i = 0; i < 4; i++) {
        sal_u128 av = a.w[i], bv = (sal_u128)b.w[i] + br;
        if (av >= bv) { r.w[i] = (uint64_t)(av - bv); br = 0; }
        else { r.w[i] = (uint64_t)(((sal_u128)1U << 64) + av - bv); br = 1; }
    }
    return r;
}
static inline SalU256 sal_u256_mul_u64(SalU256 a, uint64_t rhs) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 c = 0;
    for (int i = 0; i < 4; i++) { sal_u128 p = (sal_u128)a.w[i] * rhs + c; r.w[i] = (uint64_t)p; c = p >> 64; }
    return r;
}
static inline SalU256 sal_u256_mul_u128(sal_u128 a, sal_u128 b) {
    uint64_t al = (uint64_t)a, ah = (uint64_t)(a >> 64), bl = (uint64_t)b, bh = (uint64_t)(b >> 64);
    sal_u128 p00 = (sal_u128)al * bl, p01 = (sal_u128)al * bh, p10 = (sal_u128)ah * bl, p11 = (sal_u128)ah * bh;
    sal_u128 m1 = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    sal_u128 m2 = (m1 >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    return (SalU256){ { (uint64_t)p00, (uint64_t)m1, (uint64_t)m2, (uint64_t)((m2 >> 64) + (p11 >> 64)) } };
}
static inline SalU256 sal_u256_mul_pow10(SalU256 v, uint32_t exp) {
    while (exp >= 18U) { v = sal_u256_mul_u64(v, 1000000000000000000ULL); exp -= 18U; }
    uint64_t p = 1ULL;
    while (exp > 0U) { p *= 10ULL; exp--; }
    return p > 1ULL ? sal_u256_mul_u64(v, p) : v;
}
static inline SalU256 sal_u256_div_rem_10(SalU256 v, uint64_t *rem_out) {
    SalU256 r = { { 0, 0, 0, 0 } }; sal_u128 rem = 0;
    for (int i = 3; i >= 0; i--) { sal_u128 cur = (rem << 64) | v.w[i]; r.w[i] = (uint64_t)(cur / 10U); rem = cur % 10U; }
    *rem_out = (uint64_t)rem;
    return r;
}
