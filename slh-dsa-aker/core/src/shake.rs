//! Pure SHAKE256 sponge (FIPS 202).
use crate::keccak::permute;

pub const RATE: usize = 136;

#[derive(Clone)]
pub struct Sponge {
    pub lanes: [u64; 25],
    pub pos: usize,
}

impl Sponge {
    pub fn new() -> Sponge {
        Sponge {
            lanes: [0; 25],
            pos: 0,
        }
    }

    pub fn absorb(&mut self, data: &[u8]) {
        let mut i: usize = 0;
        while i < data.len() {
            self.lanes[self.pos / 8] ^= (data[i] as u64) << (8 * (self.pos % 8));
            self.pos += 1;
            if self.pos == RATE {
                permute(&mut self.lanes);
                self.pos = 0;
            }
            i += 1;
        }
    }

    pub fn padded_lanes(&self) -> [u64; 25] {
        let mut l = self.lanes;
        l[self.pos / 8] ^= 0x1fu64 << (8 * (self.pos % 8));
        l[RATE / 8 - 1] ^= 1u64 << 63;
        l
    }

    pub fn finish(mut self, out: &mut [u8]) {
        self.lanes[self.pos / 8] ^= 0x1fu64 << (8 * (self.pos % 8));
        self.lanes[RATE / 8 - 1] ^= 1u64 << 63;
        permute(&mut self.lanes);
        let mut pos: usize = 0;
        let mut i: usize = 0;
        while i < out.len() {
            if pos == RATE {
                permute(&mut self.lanes);
                pos = 0;
            }
            out[i] = (self.lanes[pos / 8] >> (8 * (pos % 8))) as u8;
            pos += 1;
            i += 1;
        }
    }
}

impl Default for Sponge {
    fn default() -> Self {
        Self::new()
    }
}

pub fn shake256(input: &[u8], output: &mut [u8]) {
    let mut sponge = Sponge::new();
    sponge.absorb(input);
    sponge.finish(output);
}

pub fn shake256_3(a: &[u8], b: &[u8], c: &[u8], output: &mut [u8]) {
    let mut sponge = Sponge::new();
    sponge.absorb(a);
    sponge.absorb(b);
    sponge.absorb(c);
    sponge.finish(output);
}

pub fn shake256_4(a: &[u8], b: &[u8], c: &[u8], e: &[u8], output: &mut [u8]) {
    let mut sponge = Sponge::new();
    sponge.absorb(a);
    sponge.absorb(b);
    sponge.absorb(c);
    sponge.absorb(e);
    sponge.finish(output);
}
