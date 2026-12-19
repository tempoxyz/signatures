//! Zeroizing CSPRNG wrapper (`Zeroize` + `ZeroizeOnDrop`).

use rand::{RngCore, TryRngCore};
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use zeroize::{Zeroize, ZeroizeOnDrop};

/// Counter-mode SHAKE256 DRBG whose entire internal state is zeroized on drop.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct ZeroizingRng {
    key: [u8; 32],
    counter: u64,
    buf: [u8; 64],
    pos: usize,
}

impl ZeroizingRng {
    pub fn from_seed(seed: [u8; 32]) -> Self {
        Self {
            key: seed,
            counter: 0,
            buf: [0u8; 64],
            pos: 64,
        }
    }

    pub fn from_os_rng() -> Result<Self, &'static str> {
        let mut seed = [0u8; 32];
        rand::rngs::OsRng
            .try_fill_bytes(&mut seed)
            .map_err(|_| "OS randomness unavailable")?;
        let rng = Self::from_seed(seed);
        seed.zeroize();
        Ok(rng)
    }

    /// Mix additional entropy (e.g. monotonic epoch + OS entropy) into the generator state.
    pub fn mix(&mut self, domain: &[u8], material: &[&[u8]]) {
        let mut shake = Shake256::default();
        shake.update(b"pebble/rng-mix/v1");
        shake.update(&(domain.len() as u64).to_le_bytes());
        shake.update(domain);
        shake.update(&self.key);
        shake.update(&self.counter.to_le_bytes());
        for m in material {
            shake.update(&(m.len() as u64).to_le_bytes());
            shake.update(m);
        }
        let mut next_key = [0u8; 32];
        shake.finalize_xof().read(&mut next_key);
        self.key.zeroize();
        self.buf.zeroize();
        self.key = next_key;
        self.counter = 0;
        self.pos = 64;
        next_key.zeroize();
    }

    fn refill(&mut self) {
        let mut shake = Shake256::default();
        shake.update(b"pebble/rng-block/v1");
        shake.update(&self.key);
        shake.update(&self.counter.to_le_bytes());
        shake.finalize_xof().read(&mut self.buf);
        self.counter = self.counter.wrapping_add(1);
        self.pos = 0;
    }

    #[cfg(feature = "test-utils")]
    pub fn from_u64(seed: u64) -> Self {
        let mut shake = Shake256::default();
        shake.update(b"pebble/test-seed/v1");
        shake.update(&seed.to_le_bytes());
        let mut key = [0u8; 32];
        shake.finalize_xof().read(&mut key);
        Self::from_seed(key)
    }
}

impl RngCore for ZeroizingRng {
    fn next_u32(&mut self) -> u32 {
        let mut b = [0u8; 4];
        self.fill_bytes(&mut b);
        u32::from_le_bytes(b)
    }

    fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.fill_bytes(&mut b);
        u64::from_le_bytes(b)
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        let mut off = 0usize;
        while off < dest.len() {
            if self.pos >= self.buf.len() {
                self.refill();
            }
            let take = (self.buf.len() - self.pos).min(dest.len() - off);
            dest[off..off + take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            off += take;
        }
    }
}
