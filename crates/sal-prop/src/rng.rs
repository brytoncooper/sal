//! Deterministic randomness: the [`SplitMix64`] generator and the Hypothesis-style
//! [`ChoiceTape`] that records every raw choice a generator makes.

/// `SplitMix64` (Steele, Lea & Flood, 2014): a tiny, fast, well-mixed 64-bit generator whose
/// whole state is one `u64`, so a seed fully determines every draw on every platform.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// The next 64 uniformly distributed bits.
    pub const fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    // @sace-calls next_u64
    /// A draw in `0..n` (`0` when `n == 0`), by multiply-high reduction.
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            return 0;
        }
        let wide = u128::from(self.next_u64()) * u128::from(n);
        u64::try_from(wide >> 64).unwrap_or(0)
    }
}

/// Every raw choice made while generating one test case, in order.
///
/// Values are a pure function of their tape ([`crate::decode_tape`]): replaying a tape
/// reproduces the case exactly, and draws past the end of a tape read as `0` (the simplest
/// choice), so truncated or hand-written tapes still decode.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct ChoiceTape {
    pub draws: Vec<u64>,
}

impl ChoiceTape {
    #[must_use]
    pub const fn new() -> Self {
        Self { draws: Vec::new() }
    }

    #[must_use]
    pub const fn from_draws(draws: Vec<u64>) -> Self {
        Self { draws }
    }

    pub fn push(&mut self, draw: u64) {
        self.draws.push(draw);
    }

    /// A cursor over the draws (yielding `0` past the end).
    #[must_use]
    pub fn reader(&self) -> TapeReader<'_> {
        TapeReader { draws: &self.draws, pos: 0 }
    }

    /// Comma-separated decimal draws (`""` for an empty tape).
    #[must_use]
    pub fn to_text(&self) -> String {
        self.draws.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
    }

    /// Parses [`Self::to_text`] output; `None` on any malformed draw.
    #[must_use]
    pub fn parse_text(text: &str) -> Option<Self> {
        let text = text.trim();
        if text.is_empty() {
            return Some(Self::new());
        }
        text.split(',').map(|d| d.trim().parse::<u64>().ok()).collect::<Option<Vec<_>>>().map(Self::from_draws)
    }
}

/// Sequential reader over a [`ChoiceTape`].
#[derive(Debug, Clone)]
pub struct TapeReader<'a> {
    draws: &'a [u64],
    pos: usize,
}

impl TapeReader<'_> {
    /// The next draw, or `0` once the tape is exhausted.
    pub fn next_draw(&mut self) -> u64 {
        let draw = self.draws.get(self.pos).copied().unwrap_or(0);
        self.pos = self.pos.saturating_add(1);
        draw
    }
}
