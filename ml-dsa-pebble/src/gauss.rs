//! Fallible discrete Gaussian polynomial sampler driving `ml_dsa_pebble_core::gauss`.

use crate::fips204::IPoly;
use crate::rng::ZeroizingRng;
use ml_dsa_pebble_core::gauss::{bits_for, coef_q96, trial_extended};
use ml_dsa_pebble_core::params::valid_sigma;
use rand::RngCore;
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use zeroize::{Zeroize, Zeroizing};

/// Constant-time discrete Gaussian sampler for a validated width `sigma in [2, 2^20)`.
#[derive(Clone, Copy, Debug)]
pub struct Gauss {
    pub sigma: u64,
    coef: u128,
    bits: u32,
}

impl Gauss {
    /// Fallible constructor enforcing the verified precondition `2 <= sigma < 2^20`.
    pub fn new(sigma: u64) -> Option<Self> {
        if !valid_sigma(sigma) {
            return None;
        }
        Some(Self {
            sigma,
            coef: coef_q96(sigma),
            bits: bits_for(sigma),
        })
    }

    pub fn sample<R: RngCore + ?Sized>(&self, rng: &mut R) -> (i32, u32) {
        let mut n = 0u32;
        loop {
            n += 1;
            let mut cand = rng.next_u64();
            let mut u0 = rng.next_u64();
            let mut u1 = rng.next_u64();
            let mut u2 = rng.next_u64();
            let mut u3 = rng.next_u64();
            let (ok, mut x) = trial_extended(self.coef, self.bits, cand, u0, u1, u2, u3);
            cand.zeroize();
            u0.zeroize();
            u1.zeroize();
            u2.zeroize();
            u3.zeroize();
            if ok {
                let val = x as i32;
                x.zeroize();
                return (val, n);
            }
            x.zeroize();
        }
    }

    pub fn poly<R: RngCore + ?Sized>(&self, rng: &mut R) -> IPoly {
        let mut p = [0i32; 256];
        for c in p.iter_mut() {
            *c = self.sample(rng).0;
        }
        p
    }

    pub fn vec<R: RngCore + ?Sized>(&self, rng: &mut R, len: usize) -> Vec<IPoly> {
        (0..len).map(|_| self.poly(rng)).collect()
    }
}

/// Deterministic SHAKE256-seeded `ZeroizingRng` for `Sample-AD` and DKG subset share derivation.
pub fn seeded_shake_rng(domain: &[u8], seed: &[u8]) -> ZeroizingRng {
    let mut shake = Shake256::default();
    shake.update(&(domain.len() as u64).to_le_bytes());
    shake.update(domain);
    shake.update(&(seed.len() as u64).to_le_bytes());
    shake.update(seed);
    let mut key = Zeroizing::new([0u8; 32]);
    shake.finalize_xof().read(&mut *key);
    ZeroizingRng::from_seed(*key)
}

/// `Sample-AD_{sigma_ad}(coins)`: `l` polynomials from `D_{sigma_ad}`.
pub fn sample_ad(sigma_ad: u64, coins: &[u8; 64], l: usize) -> Option<Vec<IPoly>> {
    let g = Gauss::new(sigma_ad)?;
    let mut rng = seeded_shake_rng(b"pebble/sample-ad/v1", coins);
    Some(g.vec(&mut rng, l))
}
