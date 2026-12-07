//! Deterministic SplitMix64 + Xoshiro256** PRNG for zero-dependency burn-in fuzzing.

/// Fast deterministic SplitMix64 mixer used to seed independent worker streams.
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ z.wrapping_shr(30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ z.wrapping_shr(27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ z.wrapping_shr(31)
    }
}

/// Fast, statistically strong Xoshiro256** generator with deterministic sub-stream forking.
#[derive(Debug, Clone)]
pub struct Rng {
    s: [u64; 4],
}

impl Rng {
    #[must_use]
    pub fn new(seed: u64) -> Self {
        let mut sm = SplitMix64::new(seed ^ 0x5A1B_0226_CAFE_BABE);
        let mut s = [sm.next_u64(), sm.next_u64(), sm.next_u64(), sm.next_u64()];
        if s == [0, 0, 0, 0] {
            s[0] = 1;
        }
        Self { s }
    }

    #[must_use]
    pub fn fork(&mut self, tag: u64) -> Self {
        let mixed = self.next_u64() ^ tag.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        Self::new(mixed)
    }

    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1].wrapping_shl(17);
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    pub fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    pub fn range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        let b = u64::try_from(bound).unwrap_or(u64::MAX);
        usize::try_from(self.next_u64() % b).unwrap_or(0)
    }

    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if lo >= hi {
            return lo;
        }
        let span = hi.abs_diff(lo).saturating_add(1);
        let offset = self.next_u64() % span;
        lo.wrapping_add_unsigned(offset)
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        if items.is_empty() {
            return None;
        }
        let idx = self.range(items.len());
        items.get(idx)
    }

    pub fn gen_edge_i64(&mut self) -> i64 {
        const EDGES: [i64; 14] = [
            0,
            1,
            -1,
            2,
            -2,
            7,
            -13,
            127,
            -128,
            32_767,
            1_000_000_007,
            i64::MAX,
            i64::MAX - 3,
            i64::MIN + 1,
        ];
        match self.range(4) {
            0 => EDGES[self.range(EDGES.len())],
            1 => self.range_i64(-32, 32),
            _ => self.range_i64(-2_000, 2_000),
        }
    }

    pub fn gen_small_i64(&mut self) -> i64 {
        self.range_i64(-250, 250)
    }
}
