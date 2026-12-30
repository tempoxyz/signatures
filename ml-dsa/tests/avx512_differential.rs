//! Differential AVX-512 vs pure-scalar reference test suite for `ml-dsa`.
//!
//! Covers all three FIPS 204 parameter sets (`MlDsa44`, `MlDsa65`, `MlDsa87`) across:
//! - Direct AVX-512 primitive differential checks via `proof_harness` (on `x86_64` with
//!   `--features proof-harness`), including explicit adversarial inputs targeting the `[q, 2q)`
//!   range after `mul_splat` and verifying `canonical` reduction into `[0, q)`.
//! - Full `avx512_ntt`, `avx512_ntt_inverse`, `avx512_ntt_256_regs`,
//!   `avx512_ntt_inverse_256_regs`, and `avx512_transpose_8x8` differential checks against
//!   pure-scalar FIPS 204 Algorithm 41/42 references and schoolbook negacyclic multiplication.
//! - End-to-end differential checks of `verify_internal`, `verify_with_context`,
//!   `verify_encoded_with_context`, and `verify_encoded_batch` against an independent pure-scalar
//!   FIPS 204 Algorithm 8 verifier across randomized valid signatures, zero-hint and max-hint
//!   (`omega`) signatures, extreme `z`/`t1` boundaries, and tampered / malformed inputs.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    clippy::integer_division_remainder_used,
    clippy::unwrap_used,
    reason = "differential integration tests"
)]

use ml_dsa::{
    EncodedSignature, EncodedVerifyingKey, Keypair, MlDsa44, MlDsa65, MlDsa87, MlDsaParams, Seed,
    Signature, SigningKey, VerifyingKey,
};
use shake::{
    Shake128, Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};

const Q_U32: u32 = 8_380_417;
#[cfg(all(target_arch = "x86_64", feature = "proof-harness"))]
const Q_I32: i32 = 8_380_417;
const Q_I64: i64 = 8_380_417;
const ZETA: i64 = 1753;
const INV_256: i64 = 8_347_681;

/// Deterministic SplitMix64 PRNG so every test vector is reproducible.
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    #[cfg(all(target_arch = "x86_64", feature = "proof-harness"))]
    fn next_elem(&mut self) -> u32 {
        self.next_u32() % Q_U32
    }

    fn next_bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        for chunk in out.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
        out
    }
}

// ============================================================================
// Independent pure-scalar FIPS 204 reference implementation (no SIMD)
// ============================================================================

#[derive(Clone, Copy)]
struct RefParams {
    k: usize,
    l: usize,
    tau: usize,
    lambda: usize,
    gamma1: u32,
    two_gamma2: u32,
    beta: u32,
    omega: usize,
    z_bits: usize,
    w1_bits: usize,
}

const REF_44: RefParams = RefParams {
    k: 4,
    l: 4,
    tau: 39,
    lambda: 32,
    gamma1: 1 << 17,
    two_gamma2: 190_464,
    beta: 78,
    omega: 80,
    z_bits: 18,
    w1_bits: 6,
};

const REF_65: RefParams = RefParams {
    k: 6,
    l: 5,
    tau: 49,
    lambda: 48,
    gamma1: 1 << 19,
    two_gamma2: 523_776,
    beta: 196,
    omega: 55,
    z_bits: 20,
    w1_bits: 4,
};

const REF_87: RefParams = RefParams {
    k: 8,
    l: 7,
    tau: 60,
    lambda: 64,
    gamma1: 1 << 19,
    two_gamma2: 523_776,
    beta: 120,
    omega: 75,
    z_bits: 20,
    w1_bits: 4,
};

fn mod_q(x: i64) -> u32 {
    x.rem_euclid(Q_I64) as u32
}

fn pow_mod_q(mut base: i64, mut exp: usize) -> i64 {
    let mut acc = 1i64;
    base = base.rem_euclid(Q_I64);
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % Q_I64;
        }
        base = (base * base) % Q_I64;
        exp >>= 1;
    }
    acc
}

fn zeta_brv_table() -> [i64; 256] {
    core::array::from_fn(|k| {
        let brv = usize::from((k as u8).reverse_bits());
        pow_mod_q(ZETA, brv)
    })
}

/// Pure-scalar FIPS 204 Algorithm 41 (NTT) using exact 64-bit modular arithmetic.
fn scalar_ntt(input: &[u32; 256]) -> [u32; 256] {
    let zetas = zeta_brv_table();
    let mut w: [i64; 256] = core::array::from_fn(|i| i64::from(input[i]).rem_euclid(Q_I64));
    let mut k = 0usize;
    let mut len = 128usize;
    while len >= 1 {
        let mut start = 0usize;
        while start < 256 {
            k += 1;
            let z = zetas[k];
            for j in start..start + len {
                let t = (z * w[j + len]) % Q_I64;
                w[j + len] = (w[j] - t).rem_euclid(Q_I64);
                w[j] = (w[j] + t) % Q_I64;
            }
            start += 2 * len;
        }
        len >>= 1;
    }
    core::array::from_fn(|i| w[i] as u32)
}

/// Pure-scalar FIPS 204 Algorithm 42 (NTT^-1) using exact 64-bit modular arithmetic.
fn scalar_ntt_inverse(input: &[u32; 256]) -> [u32; 256] {
    let zetas = zeta_brv_table();
    let mut w: [i64; 256] = core::array::from_fn(|i| i64::from(input[i]).rem_euclid(Q_I64));
    let mut k = 256usize;
    let mut len = 1usize;
    while len < 256 {
        let mut start = 0usize;
        while start < 256 {
            k -= 1;
            let z = (-zetas[k]).rem_euclid(Q_I64);
            for j in start..start + len {
                let t = w[j];
                w[j] = (t + w[j + len]) % Q_I64;
                w[j + len] = (z * (t - w[j + len]).rem_euclid(Q_I64)) % Q_I64;
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    core::array::from_fn(|i| ((w[i] * INV_256) % Q_I64) as u32)
}

/// Schoolbook negacyclic polynomial multiplication in `Z_q[X] / (X^256 + 1)`.
#[cfg(all(target_arch = "x86_64", feature = "proof-harness"))]
fn scalar_poly_mul_negacyclic(a: &[u32; 256], b: &[u32; 256]) -> [u32; 256] {
    let mut acc = [0i64; 256];
    for i in 0..256 {
        let ai = i64::from(a[i]);
        for j in 0..256 {
            let prod = (ai * i64::from(b[j])) % Q_I64;
            if i + j < 256 {
                acc[i + j] = (acc[i + j] + prod) % Q_I64;
            } else {
                acc[i + j - 256] = (acc[i + j - 256] - prod).rem_euclid(Q_I64);
            }
        }
    }
    core::array::from_fn(|i| mod_q(acc[i]))
}

fn scalar_rej_ntt_poly(rho: &[u8], r: u8, s: u8) -> [u32; 256] {
    let mut xof = Shake128::default();
    xof.update(rho);
    xof.update(&[s, r]);
    let mut reader = xof.finalize_xof();
    let mut out = [0u32; 256];
    let mut idx = 0usize;
    let mut buf = [0u8; 3];
    while idx < 256 {
        reader.read(&mut buf);
        let val = u32::from(buf[0]) | (u32::from(buf[1]) << 8) | (u32::from(buf[2] & 0x7f) << 16);
        if val < Q_U32 {
            out[idx] = val;
            idx += 1;
        }
    }
    out
}

fn scalar_sample_in_ball(c_tilde: &[u8], tau: usize) -> [u32; 256] {
    let mut xof = Shake256::default();
    xof.update(c_tilde);
    let mut reader = xof.finalize_xof();
    let mut sign_bytes = [0u8; 8];
    reader.read(&mut sign_bytes);
    let mut signs = u64::from_le_bytes(sign_bytes);
    let mut c = [0u32; 256];
    let mut b = [0u8; 1];
    for i in (256 - tau)..256 {
        let j = loop {
            reader.read(&mut b);
            let candidate = usize::from(b[0]);
            if candidate <= i {
                break candidate;
            }
        };
        c[i] = c[j];
        c[j] = if (signs & 1) == 1 { Q_U32 - 1 } else { 1 };
        signs >>= 1;
    }
    c
}

fn scalar_decode_t1(t1_bytes: &[u8], k: usize) -> Vec<[u32; 256]> {
    assert_eq!(t1_bytes.len(), k * 320);
    let mut polys = Vec::with_capacity(k);
    for poly_bytes in t1_bytes.as_chunks::<320>().0 {
        let mut p = [0u32; 256];
        for (g, chunk) in poly_bytes.as_chunks::<5>().0.iter().enumerate() {
            let v = u64::from(chunk[0])
                | (u64::from(chunk[1]) << 8)
                | (u64::from(chunk[2]) << 16)
                | (u64::from(chunk[3]) << 24)
                | (u64::from(chunk[4]) << 32);
            p[4 * g] = (v & 0x3ff) as u32;
            p[4 * g + 1] = ((v >> 10) & 0x3ff) as u32;
            p[4 * g + 2] = ((v >> 20) & 0x3ff) as u32;
            p[4 * g + 3] = ((v >> 30) & 0x3ff) as u32;
        }
        polys.push(p);
    }
    polys
}

fn scalar_decode_z(z_bytes: &[u8], p: RefParams) -> Vec<[u32; 256]> {
    let poly_bytes = 32 * p.z_bits;
    let group_bytes = p.z_bits / 2;
    let mask = (1u128 << p.z_bits) - 1;
    assert_eq!(z_bytes.len(), p.l * poly_bytes);
    let mut polys = Vec::with_capacity(p.l);
    for pb in z_bytes.chunks_exact(poly_bytes) {
        let mut out = [0u32; 256];
        for (g, chunk) in pb.chunks_exact(group_bytes).enumerate() {
            let mut acc = 0u128;
            for (bi, &byte) in chunk.iter().enumerate() {
                acc |= u128::from(byte) << (8 * bi);
            }
            for lane in 0..4 {
                let raw = ((acc >> (lane * p.z_bits)) & mask) as i64;
                out[4 * g + lane] = mod_q(i64::from(p.gamma1) - raw);
            }
        }
        polys.push(out);
    }
    polys
}

fn scalar_decode_hint(h_bytes: &[u8], p: RefParams) -> Option<Vec<[bool; 256]>> {
    if h_bytes.len() != p.omega + p.k {
        return None;
    }
    let indices = &h_bytes[..p.omega];
    let cuts = &h_bytes[p.omega..];
    let mut prev_cut = 0usize;
    let mut out = vec![[false; 256]; p.k];
    for i in 0..p.k {
        let cut = usize::from(cuts[i]);
        if cut < prev_cut || cut > p.omega {
            return None;
        }
        for pos in prev_cut..cut {
            if pos > prev_cut && indices[pos] <= indices[pos - 1] {
                return None;
            }
            out[i][usize::from(indices[pos])] = true;
        }
        prev_cut = cut;
    }
    if indices[prev_cut..].iter().any(|&b| b != 0) {
        return None;
    }
    Some(out)
}

fn scalar_mod_pm(x: i64, m: i64) -> i64 {
    let r = x.rem_euclid(m);
    if r > m / 2 { r - m } else { r }
}

fn scalar_decompose(r: u32, two_gamma2: u32) -> (u32, i64) {
    let r_i = i64::from(r);
    let m = i64::from(two_gamma2);
    let r0 = scalar_mod_pm(r_i, m);
    if r_i - r0 == Q_I64 - 1 {
        (0, r0 - 1)
    } else {
        (((r_i - r0) / m) as u32, r0)
    }
}

fn scalar_use_hint(h: bool, r: u32, two_gamma2: u32) -> u32 {
    let m = (Q_U32 - 1) / two_gamma2;
    let (r1, r0) = scalar_decompose(r, two_gamma2);
    if !h {
        r1
    } else if r0 > 0 {
        (r1 + 1) % m
    } else {
        (r1 + m - 1) % m
    }
}

fn scalar_w1_encode(w1: &[[u32; 256]], w1_bits: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(w1.len() * 32 * w1_bits);
    if w1_bits == 6 {
        for poly in w1 {
            for quad in poly.as_chunks::<4>().0 {
                let packed = quad[0] | (quad[1] << 6) | (quad[2] << 12) | (quad[3] << 18);
                let b = packed.to_le_bytes();
                out.extend_from_slice(&b[..3]);
            }
        }
    } else {
        assert_eq!(w1_bits, 4);
        for poly in w1 {
            for pair in poly.as_chunks::<2>().0 {
                out.push((pair[0] as u8) | ((pair[1] as u8) << 4));
            }
        }
    }
    out
}

/// Independent pure-scalar FIPS 204 verifier (both `internal` and `with_context` modes).
fn scalar_verify(
    p: RefParams,
    enc_vk: &[u8],
    msg: &[u8],
    ctx: Option<&[u8]>,
    enc_sig: &[u8],
) -> bool {
    if let Some(c) = ctx
        && c.len() > 255
    {
        return false;
    }
    let z_len = p.l * 32 * p.z_bits;
    if enc_vk.len() != 32 + p.k * 320 || enc_sig.len() != p.lambda + z_len + p.omega + p.k {
        return false;
    }
    let c_tilde = &enc_sig[..p.lambda];
    let z_bytes = &enc_sig[p.lambda..p.lambda + z_len];
    let h_bytes = &enc_sig[p.lambda + z_len..];

    let Some(h) = scalar_decode_hint(h_bytes, p) else {
        return false;
    };
    let z = scalar_decode_z(z_bytes, p);
    let bound = p.gamma1 - p.beta;
    for poly in &z {
        for &coeff in poly {
            let norm = coeff.min(Q_U32 - coeff);
            if norm >= bound {
                return false;
            }
        }
    }

    let rho = &enc_vk[..32];
    let t1 = scalar_decode_t1(&enc_vk[32..], p.k);

    let mut tr = [0u8; 64];
    {
        let mut h_tr = Shake256::default();
        h_tr.update(enc_vk);
        h_tr.finalize_xof().read(&mut tr);
    }

    let mut mu = [0u8; 64];
    {
        let mut h_mu = Shake256::default();
        h_mu.update(&tr);
        if let Some(c) = ctx {
            h_mu.update(&[0u8, c.len() as u8]);
            h_mu.update(c);
        }
        h_mu.update(msg);
        h_mu.finalize_xof().read(&mut mu);
    }

    let c = scalar_sample_in_ball(c_tilde, p.tau);
    let c_hat = scalar_ntt(&c);
    let z_hat: Vec<[u32; 256]> = z.iter().map(scalar_ntt).collect();

    let mut w1_prime = Vec::with_capacity(p.k);
    for r in 0..p.k {
        let mut t1_2d = [0u32; 256];
        for j in 0..256 {
            t1_2d[j] = t1[r][j] << 13;
        }
        let t1_hat = scalar_ntt(&t1_2d);
        let mut row_hat = [0u32; 256];
        for s in 0..p.l {
            let a_rs = scalar_rej_ntt_poly(rho, r as u8, s as u8);
            for j in 0..256 {
                let prod = (i64::from(a_rs[j]) * i64::from(z_hat[s][j])) % Q_I64;
                row_hat[j] = ((i64::from(row_hat[j]) + prod) % Q_I64) as u32;
            }
        }
        for j in 0..256 {
            let sub = (i64::from(c_hat[j]) * i64::from(t1_hat[j])) % Q_I64;
            row_hat[j] = (i64::from(row_hat[j]) - sub).rem_euclid(Q_I64) as u32;
        }
        let w_approx = scalar_ntt_inverse(&row_hat);
        let w1_r: [u32; 256] =
            core::array::from_fn(|j| scalar_use_hint(h[r][j], w_approx[j], p.two_gamma2));
        w1_prime.push(w1_r);
    }

    let w1_encoded = scalar_w1_encode(&w1_prime, p.w1_bits);
    let mut cp_tilde = vec![0u8; p.lambda];
    {
        let mut h_cp = Shake256::default();
        h_cp.update(&mu);
        h_cp.update(&w1_encoded);
        h_cp.finalize_xof().read(&mut cp_tilde);
    }
    cp_tilde.as_slice() == c_tilde
}

// ============================================================================
// Helpers for constructing zero-hint, max-hint (omega), and boundary signatures
// ============================================================================

fn pack_z_group(vals: [u32; 4], bits: usize, out: &mut [u8]) {
    let mask = (1u128 << bits) - 1;
    let mut acc = 0u128;
    for (i, &v) in vals.iter().enumerate() {
        acc |= (u128::from(v) & mask) << (i * bits);
    }
    let le = acc.to_le_bytes();
    out.copy_from_slice(&le[..bits / 2]);
}

fn overwrite_z_uniform<P: MlDsaParams>(enc: &mut EncodedSignature<P>, p: RefParams, raw_val: u32) {
    let group_bytes = p.z_bits / 2;
    let mut group = vec![0u8; group_bytes];
    pack_z_group([raw_val; 4], p.z_bits, &mut group);
    let z_len = p.l * 32 * p.z_bits;
    for chunk in enc[p.lambda..p.lambda + z_len].chunks_exact_mut(group_bytes) {
        chunk.copy_from_slice(&group);
    }
}

fn overwrite_hints<P: MlDsaParams>(
    enc: &mut EncodedSignature<P>,
    p: RefParams,
    indices: &[u8],
    cuts: &[u8],
) {
    assert_eq!(cuts.len(), p.k);
    assert!(indices.len() <= p.omega);
    let off = enc.len() - (p.omega + p.k);
    for b in &mut enc[off..] {
        *b = 0;
    }
    enc[off..off + indices.len()].copy_from_slice(indices);
    enc[off + p.omega..off + p.omega + p.k].copy_from_slice(cuts);
}

fn overwrite_t1_uniform<P: MlDsaParams>(enc_vk: &mut EncodedVerifyingKey<P>, val_10bit: u16) {
    let v = u64::from(val_10bit & 0x3ff);
    let packed = v | (v << 10) | (v << 20) | (v << 30);
    let bytes = packed.to_le_bytes();
    for chunk in enc_vk[32..].as_chunks_mut::<5>().0 {
        chunk.copy_from_slice(&bytes[..5]);
    }
}

// ============================================================================
// Section 1: Direct AVX-512 vs scalar differential tests via `proof_harness`
// ============================================================================

#[cfg(all(target_arch = "x86_64", feature = "proof-harness"))]
mod avx512_primitives {
    use super::*;
    use core::arch::x86_64::{__m512i, _mm512_loadu_si512, _mm512_storeu_si512};
    use ml_dsa::proof_harness;

    const QINV: i32 = 58_728_449;

    fn require_or_has_avx512() -> bool {
        let has = std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw")
            && std::is_x86_feature_detected!("avx512dq")
            && std::is_x86_feature_detected!("avx512vl");
        if std::env::var_os("ML_DSA_REQUIRE_AVX512").is_some() {
            assert!(
                has,
                "ML_DSA_REQUIRE_AVX512 is set, but CPU lacks AVX-512F/BW/DQ/VL"
            );
        }
        has
    }

    const fn center_mod_q(x: i32) -> i32 {
        let mut r = x % Q_I32;
        if r > (Q_I32 - 1) / 2 {
            r -= Q_I32;
        } else if r < -(Q_I32 - 1) / 2 {
            r += Q_I32;
        }
        r
    }

    const fn shoup_bar(z: i32) -> i32 {
        let q64 = Q_I64;
        let res = if z >= 0 {
            (((z as i64) << 32) + (q64 / 2)) / q64
        } else {
            -((((-(z as i64)) << 32) + (q64 / 2)) / q64)
        };
        res as i32
    }

    #[allow(unsafe_code, reason = "valid 64-byte stack array load")]
    #[target_feature(enable = "avx512f")]
    fn load16(arr: &[i32; 16]) -> __m512i {
        // SAFETY: `arr` holds 16 initialized `i32` values (64 bytes).
        unsafe { _mm512_loadu_si512(arr.as_ptr().cast()) }
    }

    #[allow(unsafe_code, reason = "valid 64-byte stack array store")]
    #[target_feature(enable = "avx512f")]
    fn store16(v: __m512i) -> [i32; 16] {
        let mut out = [0i32; 16];
        // SAFETY: `out` holds 16 writable `i32` slots (64 bytes).
        unsafe { _mm512_storeu_si512(out.as_mut_ptr().cast(), v) };
        out
    }

    /// Targets the `[q, 2q)` range directly on `avx512_canonical` and after `avx512_mul_splat`
    /// with the exact FIPS 204 twiddles and inverse-NTT scaling constants used in the fused
    /// AVX-512 verify kernel (`SCALING` and `SCALING_R`).
    #[test]
    fn avx512_mul_splat_and_canonical_q_to_2q_boundary() {
        if !require_or_has_avx512() {
            return;
        }

        #[target_feature(enable = "avx512f")]
        fn run() {
            // 1. Direct boundary checks on `avx512_canonical` across (-q, 2q), explicitly
            //    covering [q, 2q) where `canonical_centered` alone would fail to reduce.
            let boundary_vecs: [[i32; 16]; 3] = [
                [
                    -Q_I32 + 1,
                    -Q_I32 + 2,
                    -2,
                    -1,
                    0,
                    1,
                    Q_I32 - 2,
                    Q_I32 - 1,
                    Q_I32,
                    Q_I32 + 1,
                    Q_I32 + 2,
                    Q_I32 + 4096,
                    2 * Q_I32 - 4096,
                    2 * Q_I32 - 3,
                    2 * Q_I32 - 2,
                    2 * Q_I32 - 1,
                ],
                core::array::from_fn(|i| Q_I32 + (i as i32) * 523_776),
                core::array::from_fn(|i| 2 * Q_I32 - 1 - (i as i32) * 190_464),
            ];
            for lanes in boundary_vecs {
                let got = store16(proof_harness::avx512_canonical(load16(&lanes)));
                for (lane, (&inp, &out)) in lanes.iter().zip(&got).enumerate() {
                    let expected = i64::from(inp).rem_euclid(Q_I64) as i32;
                    assert_eq!(out, expected, "canonical({inp}) lane {lane}");
                    assert!((0..Q_I32).contains(&out));
                }
            }

            // 2. Test `avx512_mul_splat` + `avx512_canonical` using the exact `SCALING` and
            //    `SCALING_R` factors and FIPS 204 twiddles, explicitly verifying we hit raw
            //    `mul_splat` outputs in BOTH `(-q, 0)` and `[q, 2q)` and that `canonical`
            //    maps every single one to exact `(x * z) mod q`.
            let r_mod_q = (1i64 << 32) % Q_I64;
            let zeta_inv_last = Q_I64 - pow_mod_q(ZETA, 1);
            let scale_std = center_mod_q((INV_256 % Q_I64) as i32);
            let last_std = center_mod_q(((zeta_inv_last * INV_256) % Q_I64) as i32);
            let scale_r_raw = (INV_256 * r_mod_q) % Q_I64;
            let scale_r = center_mod_q(scale_r_raw as i32);
            let last_r = center_mod_q(((zeta_inv_last * scale_r_raw) % Q_I64) as i32);
            let zetas = zeta_brv_table();

            let mut factors: Vec<(i32, i32)> = vec![
                (scale_std, shoup_bar(scale_std)),
                (last_std, shoup_bar(last_std)),
                (scale_r, shoup_bar(scale_r)),
                (last_r, shoup_bar(last_r)),
            ];
            for &z_raw in &zetas[1..32] {
                let zc = center_mod_q(z_raw as i32);
                factors.push((zc, shoup_bar(zc)));
                factors.push((-zc, shoup_bar(-zc)));
            }

            let mut hit_q_to_2q = 0usize;
            let mut hit_neg = 0usize;
            let mut rng = Rng::new(0x5120_0001);

            for &(z, z_bar) in &factors {
                // Adversarial large-magnitude inputs matching Layer-0 inverse NTT sums (|x| up to 128q)
                // plus crafted values where (x * z_bar) mod 2^32 approaches 2^32 - 1.
                let mut candidates = Vec::with_capacity(64);
                for mult in [-128i32, -64, -16, -9, -2, -1, 0, 1, 2, 9, 16, 64, 128] {
                    candidates.push(mult.saturating_mul(Q_I32).saturating_sub(1));
                    candidates.push(mult.saturating_mul(Q_I32));
                    candidates.push(mult.saturating_mul(Q_I32).saturating_add(1));
                }
                while candidates.len() % 16 != 0 || candidates.len() < 128 {
                    let mag = (rng.next_u32() % (128 * Q_U32)) as i32;
                    let signed = if (rng.next_u32() & 1) == 0 { mag } else { -mag };
                    candidates.push(signed);
                }

                for &lanes in candidates.as_chunks::<16>().0 {
                    let prod = proof_harness::avx512_mul_splat(load16(&lanes), z, z_bar);
                    let raw = store16(prod);
                    let reduced = store16(proof_harness::avx512_canonical(prod));
                    for lane in 0..16 {
                        if raw[lane] >= Q_I32 {
                            assert!(
                                raw[lane] < 2 * Q_I32,
                                "mul_splat exceeded [q, 2q): raw={}, x={}, z={}",
                                raw[lane],
                                lanes[lane],
                                z
                            );
                            hit_q_to_2q += 1;
                        } else if raw[lane] < 0 {
                            assert!(
                                raw[lane] > -Q_I32,
                                "mul_splat below (-q, 0): raw={}, x={}, z={}",
                                raw[lane],
                                lanes[lane],
                                z
                            );
                            hit_neg += 1;
                        }
                        let expected =
                            (i64::from(lanes[lane]) * i64::from(z)).rem_euclid(Q_I64) as i32;
                        assert_eq!(
                            reduced[lane], expected,
                            "canonical(mul_splat({}, {}, {})) raw={}",
                            lanes[lane], z, z_bar, raw[lane]
                        );
                    }
                }
            }

            assert!(
                hit_q_to_2q > 0,
                "expected adversarial mul_splat inputs to hit [q, 2q) range"
            );
            assert!(
                hit_neg > 0,
                "expected adversarial mul_splat inputs to hit (-q, 0) range"
            );
        }

        #[allow(unsafe_code, reason = "AVX-512F detected above")]
        // SAFETY: `require_or_has_avx512` confirmed AVX-512F/BW/DQ/VL support.
        unsafe {
            run();
        }
    }

    #[test]
    fn avx512_reduce_and_montgomery_match_scalar() {
        if !require_or_has_avx512() {
            return;
        }

        #[target_feature(enable = "avx512f")]
        fn run() {
            let mut rng = Rng::new(0x5120_0002);

            // Check `avx512_reduce` + `avx512_canonical` on (-9q, 9q)
            for round in 0..64 {
                let lanes: [i32; 16] = core::array::from_fn(|i| {
                    if round == 0 {
                        match i {
                            0 => -9 * Q_I32 + 1,
                            1 => -8 * Q_I32,
                            2 => -Q_I32,
                            3 => -1,
                            4 => 0,
                            5 => 1,
                            6 => Q_I32 - 1,
                            7 => Q_I32,
                            8 => 2 * Q_I32 - 1,
                            9 => 8 * Q_I32,
                            10 => 9 * Q_I32 - 1,
                            _ => ((i as i32) - 12) * Q_I32 / 2,
                        }
                    } else {
                        let mag = (rng.next_u32() % (9 * Q_U32 - 1)) as i32;
                        if (rng.next_u32() & 1) == 0 { mag } else { -mag }
                    }
                });
                let red = proof_harness::avx512_reduce(load16(&lanes));
                let red_arr = store16(red);
                let canon_arr = store16(proof_harness::avx512_canonical(red));
                for lane in 0..16 {
                    assert!(
                        red_arr[lane] > -Q_I32 && red_arr[lane] < Q_I32,
                        "reduce({}) = {} out of (-q, q)",
                        lanes[lane],
                        red_arr[lane]
                    );
                    let expected = i64::from(lanes[lane]).rem_euclid(Q_I64) as i32;
                    assert_eq!(canon_arr[lane], expected);
                }
            }

            // Check `avx512_montgomery_reduce` on 64-bit signed products up to `±7 * (q-1)^2`
            let mut even_buf = [0i64; 8];
            let mut odd_buf = [0i64; 8];
            for round in 0..64 {
                for j in 0..8 {
                    let (e, o) = if round == 0 {
                        let qm1 = i64::from(Q_I32 - 1);
                        let extremes = [
                            0,
                            1,
                            -1,
                            qm1 * qm1,
                            -(qm1 * qm1),
                            7 * qm1 * qm1,
                            -7 * qm1 * qm1,
                            Q_I64 * 12345,
                        ];
                        (extremes[j], extremes[7 - j])
                    } else {
                        let bound = 7 * (Q_I64 - 1) * (Q_I64 - 1);
                        let e = ((rng.next_u64() % (bound as u64)) as i64)
                            * if (rng.next_u32() & 1) == 0 { 1 } else { -1 };
                        let o = ((rng.next_u64() % (bound as u64)) as i64)
                            * if (rng.next_u32() & 1) == 0 { 1 } else { -1 };
                        (e, o)
                    };
                    even_buf[j] = e;
                    odd_buf[j] = o;
                }
                #[allow(unsafe_code, reason = "valid 64-byte i64 array loads")]
                // SAFETY: `even_buf` and `odd_buf` are 64-byte initialized arrays.
                let (ev, od) = unsafe {
                    (
                        _mm512_loadu_si512(even_buf.as_ptr().cast()),
                        _mm512_loadu_si512(odd_buf.as_ptr().cast()),
                    )
                };
                let got = store16(proof_harness::avx512_montgomery_reduce(ev, od));
                for j in 0..8 {
                    for (lane, val) in [(2 * j, even_buf[j]), (2 * j + 1, odd_buf[j])] {
                        let m = i64::from((val as i32).wrapping_mul(QINV));
                        let expected = ((val - m * Q_I64) >> 32) as i32;
                        assert_eq!(
                            got[lane], expected,
                            "montgomery_reduce round={round} lane={lane}"
                        );
                        assert!(got[lane] > -Q_I32 && got[lane] < Q_I32);
                    }
                }
            }
        }

        #[allow(unsafe_code, reason = "AVX-512F detected above")]
        // SAFETY: `require_or_has_avx512` confirmed AVX-512F/BW/DQ/VL support.
        unsafe {
            run();
        }
    }

    #[test]
    fn avx512_ntt_and_inverse_match_scalar_reference() {
        if !require_or_has_avx512() {
            return;
        }

        #[target_feature(enable = "avx512f")]
        fn run() {
            let mut rng = Rng::new(0x5120_0003);
            let mut polys: Vec<[u32; 256]> = Vec::new();

            // Adversarial boundary polynomials
            polys.push([0u32; 256]);
            polys.push([1u32; 256]);
            polys.push([Q_U32 - 1; 256]);
            polys.push(core::array::from_fn(
                |i| if i & 1 == 0 { Q_U32 - 1 } else { 0 },
            ));
            polys.push(core::array::from_fn(
                |i| if i & 1 == 0 { 1 } else { Q_U32 - 1 },
            ));
            polys.push([1023u32 << 13; 256]); // max t1 * 2^13
            polys.push([(1u32 << 19) - 1; 256]); // gamma1 - 1
            polys.push([Q_U32 - ((1u32 << 19) - 1); 256]); // -(gamma1 - 1) mod q
            for pos in [0usize, 1, 15, 16, 31, 64, 127, 128, 254, 255] {
                let mut imp = [0u32; 256];
                imp[pos] = Q_U32 - 1;
                polys.push(imp);
            }
            // Randomized polynomials across [0, q)
            for _ in 0..128 {
                polys.push(core::array::from_fn(|_| rng.next_elem()));
            }

            for (idx, poly) in polys.iter().enumerate() {
                let inp_i32: [i32; 256] = core::array::from_fn(|i| poly[i] as i32);
                let mut fwd_out = [0i32; 256];
                #[allow(unsafe_code, reason = "valid 256-i32 non-aliasing stack buffers")]
                // SAFETY: `inp_i32` and `fwd_out` are disjoint 256-i32 arrays; AVX-512F active.
                unsafe {
                    proof_harness::avx512_ntt(inp_i32.as_ptr(), fwd_out.as_mut_ptr());
                }
                let expected_fwd = scalar_ntt(poly);
                for j in 0..256 {
                    assert!(
                        fwd_out[j] >= 0 && fwd_out[j] < Q_I32,
                        "avx512_ntt output out of [0, q) at poly {idx} coeff {j}: {}",
                        fwd_out[j]
                    );
                    assert_eq!(
                        fwd_out[j] as u32, expected_fwd[j],
                        "avx512_ntt mismatch at poly {idx} coeff {j}"
                    );
                }

                // Inverse NTT on forward NTT output must recover original polynomial
                let mut inv_out = [0i32; 256];
                #[allow(unsafe_code, reason = "valid 256-i32 non-aliasing stack buffers")]
                // SAFETY: `fwd_out` and `inv_out` are disjoint 256-i32 arrays; AVX-512F active.
                unsafe {
                    proof_harness::avx512_ntt_inverse(fwd_out.as_ptr(), inv_out.as_mut_ptr());
                }
                for j in 0..256 {
                    assert_eq!(
                        inv_out[j] as u32, poly[j],
                        "avx512_ntt_inverse(avx512_ntt) roundtrip mismatch at poly {idx} coeff {j}"
                    );
                }

                // Inverse NTT directly on arbitrary/adversarial input polynomial (including coherent
                // all-(q-1) and signed (-q, q) inputs that stress Layer-0 mul_splat [q, 2q))
                let mut inv_direct = [0i32; 256];
                #[allow(unsafe_code, reason = "valid 256-i32 non-aliasing stack buffers")]
                // SAFETY: `inp_i32` and `inv_direct` are disjoint 256-i32 arrays; AVX-512F active.
                unsafe {
                    proof_harness::avx512_ntt_inverse(inp_i32.as_ptr(), inv_direct.as_mut_ptr());
                }
                let expected_inv = scalar_ntt_inverse(poly);
                for j in 0..256 {
                    assert!(
                        inv_direct[j] >= 0 && inv_direct[j] < Q_I32,
                        "avx512_ntt_inverse out of [0, q) at poly {idx} coeff {j}: {}",
                        inv_direct[j]
                    );
                    assert_eq!(
                        inv_direct[j] as u32, expected_inv[j],
                        "avx512_ntt_inverse mismatch at poly {idx} coeff {j}"
                    );
                }

                // Also test centered (-q, q) input directly into avx512_ntt_inverse (matching
                // the output range of `dot_minus_montgomery16` in the fused verify kernel!)
                let signed_inp: [i32; 256] = core::array::from_fn(|i| {
                    let v = poly[i] as i32;
                    if v > Q_I32 / 2 { v - Q_I32 } else { v }
                });
                let mut inv_signed = [0i32; 256];
                #[allow(unsafe_code, reason = "valid 256-i32 non-aliasing stack buffers")]
                // SAFETY: `signed_inp` and `inv_signed` are disjoint 256-i32 arrays.
                unsafe {
                    proof_harness::avx512_ntt_inverse(signed_inp.as_ptr(), inv_signed.as_mut_ptr());
                }
                for j in 0..256 {
                    assert_eq!(
                        inv_signed[j] as u32, expected_inv[j],
                        "avx512_ntt_inverse(signed) mismatch at poly {idx} coeff {j}"
                    );
                }
            }

            // Negacyclic multiplication via AVX-512 NTT vs schoolbook scalar convolution
            for _ in 0..16 {
                let a: [u32; 256] = core::array::from_fn(|_| rng.next_elem());
                let b: [u32; 256] = core::array::from_fn(|_| rng.next_elem());
                let a_i32: [i32; 256] = core::array::from_fn(|i| a[i] as i32);
                let b_i32: [i32; 256] = core::array::from_fn(|i| b[i] as i32);
                let mut a_hat = [0i32; 256];
                let mut b_hat = [0i32; 256];
                let mut prod_hat = [0i32; 256];
                let mut prod = [0i32; 256];
                #[allow(unsafe_code, reason = "valid disjoint 256-i32 stack arrays")]
                // SAFETY: all pointers reference valid disjoint 256-i32 arrays; AVX-512F active.
                unsafe {
                    proof_harness::avx512_ntt(a_i32.as_ptr(), a_hat.as_mut_ptr());
                    proof_harness::avx512_ntt(b_i32.as_ptr(), b_hat.as_mut_ptr());
                    for j in 0..256 {
                        prod_hat[j] = ((i64::from(a_hat[j]) * i64::from(b_hat[j])) % Q_I64) as i32;
                    }
                    proof_harness::avx512_ntt_inverse(prod_hat.as_ptr(), prod.as_mut_ptr());
                }
                let expected = scalar_poly_mul_negacyclic(&a, &b);
                for j in 0..256 {
                    assert_eq!(prod[j] as u32, expected[j], "negacyclic mul coeff {j}");
                }
            }
        }

        #[allow(unsafe_code, reason = "AVX-512F detected above")]
        // SAFETY: `require_or_has_avx512` confirmed AVX-512F/BW/DQ/VL support.
        unsafe {
            run();
        }
    }

    #[test]
    fn avx512_transpose_8x8_and_parallel_shake128_match_scalar() {
        if !require_or_has_avx512() {
            return;
        }

        #[target_feature(enable = "avx512f")]
        fn run() {
            let mut rng = Rng::new(0x5120_0004);
            for round in 0..32 {
                let input: [u64; 64] = core::array::from_fn(|i| {
                    if round == 0 {
                        ((i as u64) << 56) | (0x0102_0304_0506_0708u64 ^ (i as u64))
                    } else {
                        rng.next_u64()
                    }
                });
                let mut out = [0u64; 64];
                #[allow(unsafe_code, reason = "valid 64-u64 stack buffers")]
                // SAFETY: `input` and `out` are valid 64-u64 buffers; AVX-512F active.
                unsafe {
                    proof_harness::avx512_transpose_8x8(input.as_ptr(), out.as_mut_ptr());
                }
                for r in 0..8 {
                    for c in 0..8 {
                        assert_eq!(
                            out[c * 8 + r],
                            input[r * 8 + c],
                            "transpose round {round} ({r}, {c})"
                        );
                    }
                }
            }
        }

        #[allow(unsafe_code, reason = "AVX-512F detected above")]
        // SAFETY: `require_or_has_avx512` confirmed AVX-512F/BW/DQ/VL support.
        unsafe {
            run();
        }

        // Parallel 8-lane vs serial 1-lane SHAKE128 ExpandA absorb equivalence
        let mut rng = Rng::new(0x5120_0005);
        for _ in 0..32 {
            let rho = rng.next_bytes::<32>();
            let nonces: [[u8; 2]; 8] = core::array::from_fn(|_| rng.next_bytes::<2>());
            let par = proof_harness::parallel_shake128_init_8_lanes(&rho, &nonces);
            for (lane, &nonce) in nonces.iter().enumerate() {
                let ser = proof_harness::parallel_shake128_init_1_serial(&rho, nonce);
                for w in 0..25 {
                    assert_eq!(par[w][lane], ser[w], "shake128 init lane {lane} word {w}");
                }
            }
        }
    }

    #[test]
    fn proof_harness_decompose_and_norm_match_scalar() {
        let boundaries = [
            0u32,
            1,
            2,
            4095,
            4096,
            4097,
            95_231,
            95_232,
            95_233,
            190_463,
            190_464,
            190_465,
            261_887,
            261_888,
            261_889,
            523_775,
            523_776,
            523_777,
            Q_U32 / 2,
            Q_U32 / 2 + 1,
            Q_U32 - 261_889,
            Q_U32 - 261_888,
            Q_U32 - 95_232,
            Q_U32 - 2,
            Q_U32 - 1,
        ];
        let mut rng = Rng::new(0x5120_0006);
        let mut xs: Vec<u32> = boundaries.to_vec();
        for _ in 0..512 {
            xs.push(rng.next_elem());
        }
        for x in xs {
            assert_eq!(proof_harness::elem_infinity_norm(x), x.min(Q_U32 - x));
            let (d44_r1, d44_r0) = scalar_decompose(x, REF_44.two_gamma2);
            let d44_r0_u = mod_q(d44_r0);
            assert_eq!(proof_harness::elem_decompose_44(x), (d44_r1, d44_r0_u));
            assert_eq!(proof_harness::elem_high_bits_44(x), d44_r1);
            assert_eq!(proof_harness::elem_low_bits_44(x), d44_r0_u);

            let (d65_r1, d65_r0) = scalar_decompose(x, REF_65.two_gamma2);
            let d65_r0_u = mod_q(d65_r0);
            assert_eq!(proof_harness::elem_decompose_65_87(x), (d65_r1, d65_r0_u));
            assert_eq!(proof_harness::elem_high_bits_65_87(x), d65_r1);
            assert_eq!(proof_harness::elem_low_bits_65_87(x), d65_r0_u);
        }
    }
}

// ============================================================================
// Section 2: End-to-end verification differential tests across MlDsa44/65/87
// ============================================================================

fn assert_all_verify_paths_match_scalar<P: MlDsaParams>(
    p: RefParams,
    enc_vk: &EncodedVerifyingKey<P>,
    msg: &[u8],
    ctx: &[u8],
    enc_sig: &EncodedSignature<P>,
    expected_valid: Option<bool>,
    label: &str,
) {
    let ref_ctx = scalar_verify(p, enc_vk.as_slice(), msg, Some(ctx), enc_sig.as_slice());
    if let Some(exp) = expected_valid {
        assert_eq!(
            ref_ctx, exp,
            "{label}: scalar_verify(with_context) != expected"
        );
    }

    let got_encoded = VerifyingKey::<P>::verify_encoded_with_context(enc_vk, msg, ctx, enc_sig);
    assert_eq!(
        got_encoded, ref_ctx,
        "{label}: verify_encoded_with_context diverged from scalar"
    );

    let mut batch_res = [false];
    VerifyingKey::<P>::verify_encoded_batch(&[(enc_vk, msg, enc_sig)], ctx, &mut batch_res);
    assert_eq!(
        batch_res[0], ref_ctx,
        "{label}: verify_encoded_batch(len=1) diverged from scalar"
    );

    let vk = VerifyingKey::<P>::decode(enc_vk);
    if let Some(sig) = Signature::<P>::decode(enc_sig) {
        let got_cached = vk.verify_with_context(msg, ctx, &sig);
        assert_eq!(
            got_cached, ref_ctx,
            "{label}: verify_with_context diverged from scalar"
        );

        let ref_int = scalar_verify(p, enc_vk.as_slice(), msg, None, enc_sig.as_slice());
        let got_int = vk.verify_internal(msg, &sig);
        assert_eq!(
            got_int, ref_int,
            "{label}: verify_internal diverged from scalar"
        );
    } else {
        assert!(
            !ref_ctx,
            "{label}: Signature::decode rejected a signature scalar_verify accepted"
        );
    }
}

fn assert_avx512_if_required() {
    if std::env::var_os("ML_DSA_REQUIRE_AVX512").is_some() {
        #[cfg(target_arch = "x86_64")]
        let has = std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw")
            && std::is_x86_feature_detected!("avx512dq")
            && std::is_x86_feature_detected!("avx512vl");
        #[cfg(not(target_arch = "x86_64"))]
        let has = false;
        assert!(
            has,
            "ML_DSA_REQUIRE_AVX512 is set, but CPU lacks AVX-512F/BW/DQ/VL"
        );
    }
}

fn run_param_differential_suite<P: MlDsaParams>(p: RefParams, seed_tag: u64, name: &str) {
    assert_avx512_if_required();
    let mut rng = Rng::new(seed_tag);
    let contexts: [&[u8]; 4] = [b"", b"x", b"avx512-diff-context", &[0xA5u8; 255]];
    let msg_lens = [0usize, 1, 31, 64, 135, 136, 137, 256, 513];

    let mut valid_pks: Vec<EncodedVerifyingKey<P>> = Vec::new();
    let mut valid_msgs: Vec<Vec<u8>> = Vec::new();
    let mut valid_sigs: Vec<EncodedSignature<P>> = Vec::new();

    // 1. Randomized valid signatures across diverse message/context lengths + verify_internal
    for i in 0..12usize {
        let seed: Seed = rng.next_bytes::<32>().into();
        let sk = SigningKey::<P>::from_seed(&seed);
        let esk = sk.expanded_key();
        let vk = sk.verifying_key();
        let enc_vk = vk.encode();

        let mlen = msg_lens[i % msg_lens.len()];
        let msg: Vec<u8> = (0..mlen).map(|_| rng.next_u32() as u8).collect();
        let ctx = contexts[i % contexts.len()];

        // Pure-ML-DSA context signature
        let sig = esk.sign_deterministic(&msg, ctx).unwrap();
        let enc_sig = sig.encode();
        assert_all_verify_paths_match_scalar::<P>(
            p,
            &enc_vk,
            &msg,
            ctx,
            &enc_sig,
            Some(true),
            &format!("{name}/valid_ctx_{i}"),
        );

        // Internal signature (verify_internal)
        let rnd = rng.next_bytes::<32>().into();
        let sig_int = esk.sign_internal(&[msg.as_slice()], &rnd);
        let enc_sig_int = sig_int.encode();
        let ref_int = scalar_verify(p, enc_vk.as_slice(), &msg, None, enc_sig_int.as_slice());
        assert!(
            ref_int,
            "{name}/valid_internal_{i}: scalar rejected valid internal sig"
        );
        assert!(
            vk.verify_internal(&msg, &sig_int),
            "{name}/valid_internal_{i}: verify_internal rejected valid internal sig"
        );

        // Oversized 256-byte context must reject everywhere
        let over_ctx = [0x33u8; 256];
        assert_all_verify_paths_match_scalar::<P>(
            p,
            &enc_vk,
            &msg,
            &over_ctx,
            &enc_sig,
            Some(false),
            &format!("{name}/oversized_ctx_{i}"),
        );

        // Save items under shared context b"batch-ctx" for batch testing below
        let batch_sig = esk.sign_deterministic(&msg, b"batch-ctx").unwrap();
        valid_pks.push(enc_vk);
        valid_msgs.push(msg);
        valid_sigs.push(batch_sig.encode());
    }

    // 2. Adversarial boundary inputs: zero hints, max (omega) hints, extreme z & t1, tampered fields
    let base_vk = valid_pks[0].clone();
    let base_msg = valid_msgs[0].as_slice();
    let base_sig = valid_sigs[0].clone();

    // 2a. Zero hints (all cuts = 0, all indices = 0)
    let mut zero_hint_sig = base_sig.clone();
    overwrite_hints::<P>(&mut zero_hint_sig, p, &[], &vec![0u8; p.k]);
    assert!(
        Signature::<P>::decode(&zero_hint_sig).is_some(),
        "{name}: zero-hint signature should decode"
    );
    assert_all_verify_paths_match_scalar::<P>(
        p,
        &base_vk,
        base_msg,
        b"batch-ctx",
        &zero_hint_sig,
        None,
        &format!("{name}/zero_hints"),
    );

    // 2b. Max hints (exact omega hints concentrated in polynomial 0)
    let mut max_hint_poly0 = base_sig.clone();
    let all_omega_indices: Vec<u8> = (0..p.omega).map(|j| j as u8).collect();
    overwrite_hints::<P>(
        &mut max_hint_poly0,
        p,
        &all_omega_indices,
        &vec![p.omega as u8; p.k],
    );
    assert!(
        Signature::<P>::decode(&max_hint_poly0).is_some(),
        "{name}: max-hint poly0 signature should decode"
    );
    assert_all_verify_paths_match_scalar::<P>(
        p,
        &base_vk,
        base_msg,
        b"batch-ctx",
        &max_hint_poly0,
        None,
        &format!("{name}/max_hints_poly0"),
    );

    // 2c. Max hints (exact omega hints distributed across all k polynomials, hitting high indices)
    let mut max_hint_dist = base_sig.clone();
    let mut dist_indices = Vec::with_capacity(p.omega);
    let mut dist_cuts = Vec::with_capacity(p.k);
    let mut placed = 0usize;
    for poly in 0..p.k {
        let share = (p.omega - placed).div_ceil(p.k - poly);
        for j in 0..share {
            dist_indices.push((256 - share + j) as u8);
        }
        placed += share;
        dist_cuts.push(placed as u8);
    }
    overwrite_hints::<P>(&mut max_hint_dist, p, &dist_indices, &dist_cuts);
    assert!(
        Signature::<P>::decode(&max_hint_dist).is_some(),
        "{name}: distributed max-hint signature should decode"
    );
    assert_all_verify_paths_match_scalar::<P>(
        p,
        &base_vk,
        base_msg,
        b"batch-ctx",
        &max_hint_dist,
        None,
        &format!("{name}/max_hints_distributed"),
    );

    // 2d. Extreme z values: z = 0 (raw = gamma1), z = +(gamma1 - beta - 1) (raw = beta + 1),
    //     z = -(gamma1 - beta - 1) (raw = 2*gamma1 - beta - 1), and out-of-bound z (raw = beta)
    //     paired with extreme t1 = 0 and t1 = 1023.
    let mut vk_t1_zero = base_vk.clone();
    overwrite_t1_uniform::<P>(&mut vk_t1_zero, 0);
    let mut vk_t1_max = base_vk.clone();
    overwrite_t1_uniform::<P>(&mut vk_t1_max, 1023);

    for (t1_label, vk_case) in [
        ("t1_orig", &base_vk),
        ("t1_zero", &vk_t1_zero),
        ("t1_max", &vk_t1_max),
    ] {
        for (z_label, raw_val, should_decode) in [
            ("z_zero", p.gamma1, true),
            ("z_pos_max", p.beta + 1, true),
            ("z_neg_max", 2 * p.gamma1 - p.beta - 1, true),
            ("z_oob_pos", p.beta, false),
            ("z_oob_neg", 2 * p.gamma1 - p.beta, false),
        ] {
            let mut sig_case = max_hint_dist.clone();
            overwrite_z_uniform::<P>(&mut sig_case, p, raw_val);
            assert_eq!(
                Signature::<P>::decode(&sig_case).is_some(),
                should_decode,
                "{name}/{t1_label}/{z_label}: decode mismatch"
            );
            assert_all_verify_paths_match_scalar::<P>(
                p,
                vk_case,
                base_msg,
                b"batch-ctx",
                &sig_case,
                Some(false),
                &format!("{name}/{t1_label}/{z_label}"),
            );
        }
    }

    // 2e. Tampered signatures (c_tilde flip, z flip, hint cut > omega, duplicate hint index, wrong key, wrong msg)
    let mut bad_ctilde = base_sig.clone();
    bad_ctilde[0] ^= 0x01;

    let mut bad_z = base_sig.clone();
    bad_z[p.lambda + 7] ^= 0x40;

    let mut bad_hint_oob = base_sig.clone();
    let slen = bad_hint_oob.len();
    bad_hint_oob[slen - 1] = (p.omega + 1) as u8;

    let mut bad_hint_dup = base_sig.clone();
    overwrite_hints::<P>(&mut bad_hint_dup, p, &[42, 42], &vec![2u8; p.k]);

    let mut bad_vk_rho = base_vk.clone();
    bad_vk_rho[0] ^= 0x80;

    let mut bad_vk_t1 = base_vk.clone();
    bad_vk_t1[32] ^= 0x01;

    let mut bad_msg = valid_msgs[0].clone();
    bad_msg.push(0xFF);

    for (lbl, vk_i, msg_i, sig_i) in [
        ("tamper_ctilde", &base_vk, base_msg, &bad_ctilde),
        ("tamper_z", &base_vk, base_msg, &bad_z),
        ("tamper_hint_oob", &base_vk, base_msg, &bad_hint_oob),
        ("tamper_hint_dup", &base_vk, base_msg, &bad_hint_dup),
        ("tamper_rho", &bad_vk_rho, base_msg, &base_sig),
        ("tamper_t1", &bad_vk_t1, base_msg, &base_sig),
        ("tamper_msg", &base_vk, bad_msg.as_slice(), &base_sig),
        ("wrong_key", &valid_pks[1], base_msg, &base_sig),
    ] {
        assert_all_verify_paths_match_scalar::<P>(
            p,
            vk_i,
            msg_i,
            b"batch-ctx",
            sig_i,
            Some(false),
            &format!("{name}/{lbl}"),
        );
    }

    // 3. Batch verification across chunk boundaries (0, 1, 2, 4, 7, 8, 9, 12, 17)
    //    mixing valid, zero-hint, max-hint, tampered, and undecodable items.
    let mut mixed: Vec<(&EncodedVerifyingKey<P>, &[u8], &EncodedSignature<P>)> = Vec::new();
    for i in 0..valid_pks.len() {
        mixed.push((&valid_pks[i], valid_msgs[i].as_slice(), &valid_sigs[i]));
    }
    mixed.push((&base_vk, base_msg, &bad_ctilde));
    mixed.push((&base_vk, base_msg, &bad_z));
    mixed.push((&base_vk, base_msg, &bad_hint_oob));
    mixed.push((&base_vk, base_msg, &max_hint_dist));
    mixed.push((&valid_pks[3], valid_msgs[3].as_slice(), &valid_sigs[3]));

    // Interleave failures into the first 8-lane chunk so AVX-512 8-lane batch verify exercises
    // sparse active lanes (mix of valid, invalid-decodable, and invalid-undecodable lanes).
    mixed.swap(1, 12); // bad_ctilde in lane 1
    mixed.swap(3, 14); // bad_hint_oob (undecodable -> None lane!) in lane 3
    mixed.swap(6, 15); // max_hint_dist in lane 6

    for batch_len in [0usize, 1, 2, 4, 7, 8, 9, 12, mixed.len()] {
        let slice = &mixed[..batch_len];
        let mut results = vec![false; batch_len];
        VerifyingKey::<P>::verify_encoded_batch(slice, b"batch-ctx", &mut results);
        for (idx, &(pk_i, msg_i, sig_i)) in slice.iter().enumerate() {
            let expected = scalar_verify(
                p,
                pk_i.as_slice(),
                msg_i,
                Some(b"batch-ctx"),
                sig_i.as_slice(),
            );
            assert_eq!(
                results[idx], expected,
                "{name}/batch_mixed len={batch_len} idx={idx}"
            );
        }
    }

    // Equal-length-message batch (exercises parallel mu path in batch verifier)
    let eq_msg = [0x5Au8; 64];
    let eq_sigs: Vec<EncodedSignature<P>> = (0..10usize)
        .map(|i| {
            let mut s = [0u8; 32];
            s[0] = i as u8;
            s[1] = 0xC3;
            SigningKey::<P>::from_seed(&s.into())
                .expanded_key()
                .sign_deterministic(&eq_msg, b"eq-ctx")
                .unwrap()
                .encode()
        })
        .collect();
    let eq_pks: Vec<EncodedVerifyingKey<P>> = (0..10usize)
        .map(|i| {
            let mut s = [0u8; 32];
            s[0] = i as u8;
            s[1] = 0xC3;
            SigningKey::<P>::from_seed(&s.into())
                .verifying_key()
                .encode()
        })
        .collect();
    let mut eq_bad_sig = eq_sigs[2].clone();
    eq_bad_sig[0] ^= 1;
    let eq_items: Vec<_> = (0..10)
        .map(|i| {
            let sig = if i == 2 { &eq_bad_sig } else { &eq_sigs[i] };
            (&eq_pks[i], eq_msg.as_slice(), sig)
        })
        .collect();
    let mut eq_res = vec![false; 10];
    VerifyingKey::<P>::verify_encoded_batch(&eq_items, b"eq-ctx", &mut eq_res);
    for (idx, &(pk_i, msg_i, sig_i)) in eq_items.iter().enumerate() {
        let expected = scalar_verify(p, pk_i.as_slice(), msg_i, Some(b"eq-ctx"), sig_i.as_slice());
        assert_eq!(eq_res[idx], expected, "{name}/batch_eq_msg idx={idx}");
        assert_eq!(eq_res[idx], idx != 2);
    }
}

#[test]
fn differential_verify_mldsa44() {
    run_param_differential_suite::<MlDsa44>(REF_44, 0x4444_5120, "MlDsa44");
}

#[test]
fn differential_verify_mldsa65() {
    run_param_differential_suite::<MlDsa65>(REF_65, 0x6565_5120, "MlDsa65");
}

#[test]
fn differential_verify_mldsa87() {
    run_param_differential_suite::<MlDsa87>(REF_87, 0x8787_5120, "MlDsa87");
}
