//! SIMD-accelerated ChaCha20 PRG seeded with 256 bits of OS entropy and zeroized on drop.
use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};
use chacha20::ChaCha20;
use zeroize::{Zeroize, Zeroizing};

/// Cryptographic PRG with fast random-access block generation and zeroization on drop.
pub struct Prg {
    seed: Zeroizing<[u8; 32]>,
    nonce: u64,
    ctr: u64,
}

impl Drop for Prg {
    fn drop(&mut self) {
        self.nonce.zeroize();
        self.ctr.zeroize();
    }
}

/// Read 32 bytes of OS entropy via `getrandom::fill`; panics if unavailable.
pub fn os_entropy() -> [u8; 32] {
    let mut b = [0u8; 32];
    getrandom::fill(&mut b).expect("OS entropy unavailable");
    b
}

impl Prg {
    pub fn new(seed: &[u8; 32], nonce: u64) -> Prg {
        Prg {
            seed: Zeroizing::new(*seed),
            nonce,
            ctr: 0,
        }
    }

    /// A PRG keyed with fresh 256-bit OS entropy.
    pub fn from_os(nonce: u64) -> Prg {
        let s = Zeroizing::new(os_entropy());
        Prg::new(&s, nonce)
    }

    /// Deterministic PRG for unit tests only (gated behind cfg(test)).
    #[cfg(test)]
    pub fn test_from_u64(seed: u64, nonce: u64) -> Prg {
        let mut k = Zeroizing::new([0u8; 32]);
        k[..8].copy_from_slice(&seed.to_le_bytes());
        k[8..16].copy_from_slice(b"AkerTest");
        Prg::new(&k, nonce)
    }

    /// Fill `out` deterministically from logical block offset `block` using ChaCha20.
    pub fn fill_at(&self, block: u64, out: &mut [u64]) {
        let mut iv = Zeroizing::new([0u8; 12]);
        iv[0..4].copy_from_slice(&(self.nonce as u32).to_le_bytes());
        iv[4..12].copy_from_slice(&block.to_le_bytes());
        let mut cipher = ChaCha20::new((&*self.seed).into(), (&*iv).into());
        cipher.seek(0u32);
        let mut buf = Zeroizing::new(vec![0u8; out.len() * 8]);
        cipher.apply_keystream(&mut buf);
        for (i, w) in out.iter_mut().enumerate() {
            *w = u64::from_le_bytes(buf[8 * i..8 * i + 8].try_into().unwrap());
        }
    }

    pub fn fill(&mut self, out: &mut [u64]) {
        self.fill_at(self.ctr, out);
        self.ctr = self.ctr.wrapping_add(1);
    }

    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> u64 {
        let mut w = Zeroizing::new([0u64; 1]);
        self.fill(&mut *w);
        w[0]
    }

    pub fn seed32(&mut self) -> [u8; 32] {
        let mut w = Zeroizing::new([0u64; 4]);
        self.fill(&mut *w);
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&w[i].to_le_bytes());
        }
        out
    }
}
