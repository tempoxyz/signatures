//! Parallel GF(2^64) MAC combination with x86_64 PCLMULQDQ acceleration,
//! falling back to the formally verified branchless `slh_dsa_aker_core::gf::gf_inner`.
use crate::driver::prg::Prg;
use rayon::prelude::*;
use slh_dsa_aker_core::gf::{gf_inner, reduce};
use zeroize::Zeroizing;

pub const BLOCK: usize = 4096;

#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[target_feature(enable = "pclmulqdq,sse2,sse4.1")]
unsafe fn inner_clmul(coef: &[u64], tag: &[u64]) -> u64 {
    use core::arch::x86_64::*;
    let mut lo = _mm_setzero_si128();
    let mut hi = _mm_setzero_si128();
    let n = tag.len();
    let mut i = 0;
    while i + 1 < n {
        let a = _mm_set_epi64x(coef[i + 1] as i64, coef[i] as i64);
        let b = _mm_set_epi64x(tag[i + 1] as i64, tag[i] as i64);
        let p0 = _mm_clmulepi64_si128(a, b, 0x00);
        let p1 = _mm_clmulepi64_si128(a, b, 0x11);
        lo = _mm_xor_si128(lo, p0);
        hi = _mm_xor_si128(hi, p1);
        i += 2;
    }
    let mut acc = _mm_xor_si128(lo, hi);
    if i < n {
        let a = _mm_set_epi64x(0, coef[i] as i64);
        let b = _mm_set_epi64x(0, tag[i] as i64);
        acc = _mm_xor_si128(acc, _mm_clmulepi64_si128(a, b, 0x00));
    }
    let l = _mm_cvtsi128_si64(acc) as u64;
    let h = _mm_extract_epi64(acc, 1) as u64;
    reduce(h, l)
}

pub fn inner(coef: &[u64], tag: &[u64]) -> u64 {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("pclmulqdq") && std::is_x86_feature_detected!("sse4.1") {
            #[allow(unsafe_code)]
            // SAFETY: CPU feature detection above verifies pclmulqdq, sse2, and sse4.1 support,
            // and all slice accesses are bounds-checked by `i + 1 < n` / `i < n` with `coef.len() == tag.len()`.
            return unsafe { inner_clmul(coef, tag) };
        }
    }
    gf_inner(coef, tag)
}

/// Seeded random linear combination `sum_l chi_l * tags[l]` over `GF(2^64)`.
pub fn combine_seeded(s: u64, t: u64, tags: &[u64]) -> u64 {
    let mut k = Zeroizing::new([0u8; 32]);
    k[..8].copy_from_slice(&s.to_le_bytes());
    k[8..16].copy_from_slice(&t.to_le_bytes());
    k[16..].copy_from_slice(b"Aker/MAC-chk/v2!");
    let prg = Prg::new(&k, 0x4d41_4332);
    tags.par_chunks(BLOCK)
        .enumerate()
        .map(|(q, chunk)| {
            let mut c = Zeroizing::new(vec![0u64; chunk.len()]);
            prg.fill_at(q as u64, &mut c);
            inner(&c, chunk)
        })
        .reduce(|| 0u64, |a, b| a ^ b)
}
