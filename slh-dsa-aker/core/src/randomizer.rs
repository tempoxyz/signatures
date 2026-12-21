//! Randomizer agreement primitives.
//!
//! The joint randomizer seed is ALWAYS 32 bytes (256 bits) regardless of parameter set p.n,
//! ensuring the ROM seed-programming / collision loss is strictly < 2^-155 across all parameter sets.
//! Each candidate binds PK.seed and uses domain tag "Aker/R/v2".
use crate::encode::zeros;
use crate::shake::Sponge;

/// Mandatory joint seed length in bytes (256 bits) for ALL SLH-DSA parameter sets.
pub const JOINT_SEED_LEN: usize = 32;

/// Returns the mandatory joint seed length (always 32 bytes).
pub fn joint_seed_len() -> usize {
    JOINT_SEED_LEN
}

/// Candidate randomizer R_ctr = SHAKE256("Aker/R/v2" || PK.seed || seed || le64(ctr), n).
pub fn candidate(n: usize, pk_seed: &[u8], seed: &[u8], ctr: u64) -> Vec<u8> {
    let mut s = Sponge::new();
    s.absorb(b"Aker/R/v2");
    s.absorb(pk_seed);
    s.absorb(seed);
    let ctr_bytes = ctr.to_le_bytes();
    s.absorb(&ctr_bytes);
    let mut out = zeros(n);
    s.finish(&mut out);
    out
}

/// Largest candidate counter accepted for one joint seed: 2^(l * hp + 8).
/// Returns 0 if l == 0, hp == 0, or l * hp + 8 >= 64.
pub fn max_counter(l: usize, hp: usize) -> u64 {
    if l == 0 || hp == 0 {
        return 0;
    }
    let bits = match l.checked_mul(hp) {
        Some(v) => v,
        None => return 0,
    };
    let shift = match bits.checked_add(8) {
        Some(v) => v,
        None => return 0,
    };
    if shift >= 64 {
        0
    } else {
        1u64 << shift
    }
}
