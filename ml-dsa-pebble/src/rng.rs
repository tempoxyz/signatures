//! Zeroizing CSPRNG wrapper (`Zeroize` + `ZeroizeOnDrop`) backed by `rand_chacha::ChaCha20Rng`.

use rand::{CryptoRng, RngCore, SeedableRng, TryRngCore};
use rand_chacha::ChaCha20Rng;
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

/// ChaCha20 CSPRNG wrapper whose seed buffers are zeroized and whose internal
/// generator state is overwritten with an all-zero seed on drop.
#[derive(Clone)]
pub struct ZeroizingRng {
    inner: ChaCha20Rng,
}

impl Zeroize for ZeroizingRng {
    fn zeroize(&mut self) {
        self.inner = ChaCha20Rng::from_seed([0u8; 32]);
        std::hint::black_box(&mut self.inner);
    }
}

impl Drop for ZeroizingRng {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for ZeroizingRng {}

impl ZeroizingRng {
    pub fn from_seed(seed: [u8; 32]) -> Self {
        let seed = Zeroizing::new(seed);
        Self {
            inner: ChaCha20Rng::from_seed(*seed),
        }
    }

    pub fn from_os_rng() -> Result<Self, &'static str> {
        let mut seed = Zeroizing::new([0u8; 32]);
        rand::rngs::OsRng
            .try_fill_bytes(&mut *seed)
            .map_err(|_| "OS randomness unavailable")?;
        Ok(Self {
            inner: ChaCha20Rng::from_seed(*seed),
        })
    }

    /// Mix additional entropy (e.g. monotonic epoch + OS entropy) into the generator state.
    pub fn mix(&mut self, domain: &[u8], material: &[&[u8]]) {
        let mut current = Zeroizing::new([0u8; 32]);
        self.inner.fill_bytes(&mut *current);

        let mut shake = Shake256::default();
        shake.update(b"pebble/rng-mix/v1");
        shake.update(&(domain.len() as u64).to_le_bytes());
        shake.update(domain);
        shake.update(&*current);
        for m in material {
            shake.update(&(m.len() as u64).to_le_bytes());
            shake.update(m);
        }

        let mut next_seed = Zeroizing::new([0u8; 32]);
        shake.finalize_xof().read(&mut *next_seed);
        self.inner = ChaCha20Rng::from_seed(*next_seed);
    }

    #[cfg(feature = "test-utils")]
    pub fn from_u64(seed: u64) -> Self {
        let mut shake = Shake256::default();
        shake.update(b"pebble/test-seed/v1");
        shake.update(&seed.to_le_bytes());
        let mut key = Zeroizing::new([0u8; 32]);
        shake.finalize_xof().read(&mut *key);
        Self {
            inner: ChaCha20Rng::from_seed(*key),
        }
    }
}

impl RngCore for ZeroizingRng {
    fn next_u32(&mut self) -> u32 {
        self.inner.next_u32()
    }

    fn next_u64(&mut self) -> u64 {
        self.inner.next_u64()
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.inner.fill_bytes(dest);
    }
}

impl CryptoRng for ZeroizingRng {}
