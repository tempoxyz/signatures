//! FIPS 204 ML-DSA algebra, encoding, and live `ml-dsa` verification bridge.
//!
//! All final signature verifications delegate directly to `tempoxyz/signatures`'s live
//! `ml-dsa` crate (`MlDsa44`, `MlDsa65`, `MlDsa87`). Coefficient centering, modular
//! reduction, and hint weight use the formally verified `ml-dsa-pebble-core::checks` functions.

use ctutils::CtEq;
use ml_dsa::{
    EncodedSignature, EncodedVerifyingKey, MlDsa44, MlDsa65, MlDsa87, MlDsaParams, Signature,
    VerifyingKey,
};
use ml_dsa_pebble_core::checks::{Q, Q_HALF, center, hint_weight, reduce_signed};
use ml_dsa_pebble_core::params::CoreParams;
use shake::{
    Shake128, Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use zeroize::{Zeroize, Zeroizing};

/// A polynomial in `Z_q[X]/(X^256 + 1)` with canonical coefficients in `[0, Q)`.
pub type Poly = [u32; 256];

/// A polynomial with centred signed integer coefficients.
pub type IPoly = [i32; 256];

const Q64: u64 = Q as u64;
/// `256^{-1} mod Q = 8347681`.
const INV_N: u64 = 8347681;
/// Primitive 512th root of unity `zeta = 1753 mod Q`.
const ZETA: u64 = 1753;

/// Compute `base^exp mod Q`.
const fn pow_mod(mut base: u64, mut exp: u32) -> u64 {
    let mut acc: u64 = 1;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * base) % Q64;
        }
        base = (base * base) % Q64;
        exp >>= 1;
    }
    acc
}

/// Bit-reversal of an 8-bit index.
const fn bitrev8(mut x: usize) -> usize {
    let mut r = 0usize;
    let mut i = 0usize;
    while i < 8 {
        r = (r << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    r
}

/// FIPS 204 Algorithm 41/42 precomputed `zetas[k] = zeta^{BitRev8(k)} mod Q`.
const ZETAS: [u64; 256] = {
    let mut z = [0u64; 256];
    let mut i = 0usize;
    while i < 256 {
        z[i] = pow_mod(ZETA, bitrev8(i) as u32);
        i += 1;
    }
    z
};

#[inline]
fn add_mod(a: u32, b: u32) -> u32 {
    reduce_signed((a as i64) + (b as i64))
}

#[inline]
fn sub_mod(a: u32, b: u32) -> u32 {
    reduce_signed((a as i64) - (b as i64))
}

#[inline]
fn mul_mod(a: u64, b: u64) -> u32 {
    reduce_signed((a * b) as i64)
}

/// FIPS 204 Algorithm 41: forward NTT in place.
pub fn ntt(a: &mut Poly) {
    let mut k = 0usize;
    let mut len = 128usize;
    while len >= 1 {
        let mut start = 0usize;
        while start < 256 {
            k += 1;
            let zeta = ZETAS[k];
            for j in start..(start + len) {
                let t = mul_mod(zeta, a[j + len] as u64);
                let aj = a[j];
                a[j + len] = sub_mod(aj, t);
                a[j] = add_mod(aj, t);
            }
            start += 2 * len;
        }
        len >>= 1;
    }
}

/// FIPS 204 Algorithm 42: inverse NTT in place.
pub fn inv_ntt(a: &mut Poly) {
    let mut k = 256usize;
    let mut len = 1usize;
    while len < 256 {
        let mut start = 0usize;
        while start < 256 {
            k -= 1;
            let zeta = Q64 - ZETAS[k];
            for j in start..(start + len) {
                let t = a[j];
                a[j] = add_mod(t, a[j + len]);
                let diff = sub_mod(t, a[j + len]);
                a[j + len] = mul_mod(zeta, diff as u64);
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    for coeff in a.iter_mut() {
        *coeff = mul_mod(*coeff as u64, INV_N);
    }
}

/// Pointwise multiplication in the NTT domain.
pub fn pointwise(a: &Poly, b: &Poly) -> Poly {
    let mut out = [0u32; 256];
    for i in 0..256 {
        out[i] = mul_mod(a[i] as u64, b[i] as u64);
    }
    out
}

pub fn vec_ntt(v: &[Poly]) -> Vec<Poly> {
    v.iter()
        .map(|p| {
            let mut x = *p;
            ntt(&mut x);
            x
        })
        .collect()
}

pub fn vec_add(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    a.iter()
        .zip(b)
        .map(|(x, y)| {
            let mut r = [0u32; 256];
            for j in 0..256 {
                r[j] = add_mod(x[j], y[j]);
            }
            r
        })
        .collect()
}

pub fn vec_sub(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    a.iter()
        .zip(b)
        .map(|(x, y)| {
            let mut r = [0u32; 256];
            for j in 0..256 {
                r[j] = sub_mod(x[j], y[j]);
            }
            r
        })
        .collect()
}

pub fn vec_shift_d(v: &[Poly]) -> Vec<Poly> {
    v.iter()
        .map(|p| {
            let mut r = [0u32; 256];
            for j in 0..256 {
                r[j] = reduce_signed((p[j] as i64) << 13);
            }
            r
        })
        .collect()
}

pub fn scalar_vec_ntt(c_hat: &Poly, v_hat: &[Poly]) -> Vec<Poly> {
    v_hat
        .iter()
        .map(|p| {
            let mut prod = pointwise(c_hat, p);
            inv_ntt(&mut prod);
            prod
        })
        .collect()
}

/// Matrix-vector product `A * v` where `a_hat` is row-major `k x l` in NTT domain and `v` is in standard domain.
pub fn mat_vec(a_hat: &[Poly], v: &[Poly], k: usize, l: usize) -> Vec<Poly> {
    let v_hat = Zeroizing::new(vec_ntt(v));
    let mut out = Vec::with_capacity(k);
    for r in 0..k {
        let mut acc = [0u32; 256];
        for c in 0..l {
            let mut prod = pointwise(&a_hat[r * l + c], &v_hat[c]);
            for j in 0..256 {
                acc[j] = add_mod(acc[j], prod[j]);
            }
            prod.zeroize();
        }
        inv_ntt(&mut acc);
        out.push(acc);
    }
    out
}

/// FIPS 204 Algorithm 32: `ExpandA(rho)` -> row-major `k x l` NTT matrix.
pub fn expand_a(rho: &[u8; 32], k: usize, l: usize) -> Vec<Poly> {
    let mut out = Vec::with_capacity(k * l);
    for r in 0..k {
        for s in 0..l {
            let mut shake = Shake128::default();
            shake.update(rho);
            shake.update(&[s as u8, r as u8]);
            let mut reader = shake.finalize_xof();
            let mut poly = [0u32; 256];
            let mut j = 0usize;
            let mut buf = [0u8; 3];
            while j < 256 {
                reader.read(&mut buf);
                let val =
                    (buf[0] as u32) | ((buf[1] as u32) << 8) | (((buf[2] & 0x7f) as u32) << 16);
                if val < Q {
                    poly[j] = val;
                    j += 1;
                }
            }
            out.push(poly);
        }
    }
    out
}

/// FIPS 204 Algorithm 29: `SampleInBall(rho, tau)`.
pub fn sample_in_ball(ctilde: &[u8], tau: usize) -> Poly {
    let mut shake = Shake256::default();
    shake.update(ctilde);
    let mut reader = shake.finalize_xof();
    let mut signs = [0u8; 8];
    reader.read(&mut signs);
    let mut c = [0u32; 256];
    let mut byte = [0u8; 1];
    for i in (256 - tau)..256 {
        let j = loop {
            reader.read(&mut byte);
            let cand = byte[0] as usize;
            if cand <= i {
                break cand;
            }
        };
        c[i] = c[j];
        let bit_idx = i + tau - 256;
        let neg = ((signs[bit_idx >> 3] >> (bit_idx & 7)) & 1) == 1;
        c[j] = if neg { Q - 1 } else { 1 };
    }
    c
}

/// FIPS 204 Algorithm 35: branchless `Power2Round(r)` -> `(r1, r0_mod_q)` with `r = r1 * 2^13 + r0`.
pub fn power2round(r: u32) -> (u32, u32) {
    let r_mod = reduce_signed(r as i64) as i32;
    let r0_raw = r_mod & 8191;
    let mask = (4096 - r0_raw) >> 31;
    let r0 = r0_raw - (8192 & mask);
    let r1 = ((r_mod - r0) >> 13) as u32;
    (r1, reduce_signed(r0 as i64))
}

pub fn vec_power2round(v: &[Poly]) -> (Vec<Poly>, Vec<Poly>) {
    let mut t1 = Vec::with_capacity(v.len());
    let mut t0 = Vec::with_capacity(v.len());
    for p in v {
        let mut p1 = [0u32; 256];
        let mut p0 = [0u32; 256];
        for j in 0..256 {
            let (a, b) = power2round(p[j]);
            p1[j] = a;
            p0[j] = b;
        }
        t1.push(p1);
        t0.push(p0);
    }
    (t1, t0)
}

/// FIPS 204 Algorithm 36: branchless `Decompose(r, 2*gamma2)` -> `(r1, r0_centered)`.
///
/// Uses zero `% Q` divisions and zero secret-dependent branches on `r`.
pub fn decompose(r: u32, two_gamma2: u32) -> (u32, i32) {
    let r_plus = reduce_signed(r as i64) as i32;
    if two_gamma2 == 190_464 {
        // ML-DSA-44: gamma2 = (q - 1) / 88 = 95232, 2*gamma2 = 190464.
        let mut a1 = (r_plus + 127) >> 7;
        a1 = (a1 * 11_275 + (1 << 23)) >> 24;
        a1 ^= ((43 - a1) >> 31) & a1;
        let mut a0 = r_plus - a1 * 190_464;
        a0 -= ((Q_HALF - a0) >> 31) & (Q as i32);
        return (a1 as u32, a0);
    }
    if two_gamma2 == 523_776 {
        // ML-DSA-65 / ML-DSA-87: gamma2 = (q - 1) / 32 = 261888, 2*gamma2 = 523776.
        let mut a1 = (r_plus + 127) >> 7;
        a1 = (a1 * 1_025 + (1 << 21)) >> 22;
        a1 &= 15;
        let mut a0 = r_plus - a1 * 523_776;
        a0 -= ((Q_HALF - a0) >> 31) & (Q as i32);
        return (a1 as u32, a0);
    }
    // Generic constant-time Barrett fallback for arbitrary public `two_gamma2`.
    let r_i64 = r_plus as i64;
    let a = two_gamma2 as i64;
    let half_a = a >> 1;
    let mu = (1u128 << 64) / (two_gamma2 as u128);
    let mut q_est = (((r_plus as u128) * mu) >> 64) as i64;
    let mut r0 = r_i64 - q_est * a;
    let m_ge = (a - 1 - r0) >> 63;
    r0 -= a & m_ge;
    q_est += 1 & m_ge;
    let m_gt = (half_a - r0) >> 63;
    r0 -= a & m_gt;
    q_est += 1 & m_gt;
    let diff_qm1 = (r_i64 - r0) - ((Q - 1) as i64);
    let eq_qm1 = (((diff_qm1 | diff_qm1.wrapping_neg()) >> 63) ^ -1) as i64;
    let r1_out = (q_est & !eq_qm1) as u32;
    let r0_out = (r0 - (1 & eq_qm1)) as i32;
    (r1_out, r0_out)
}

/// FIPS 204 Algorithm 37: `HighBits(r, 2*gamma2)`.
pub fn high_bits(r: u32, two_gamma2: u32) -> u32 {
    decompose(r, two_gamma2).0
}

pub fn vec_high_bits(v: &[Poly], two_gamma2: u32) -> Vec<Poly> {
    v.iter()
        .map(|p| {
            let mut out = [0u32; 256];
            for j in 0..256 {
                out[j] = high_bits(p[j], two_gamma2);
            }
            out
        })
        .collect()
}

/// FIPS 204 Algorithm 39: `MakeHint(z, r, 2*gamma2)` returning flat `0/1` hint vector and weight
/// computed via the formally verified `ml_dsa_pebble_core::checks::hint_weight`.
pub fn vec_make_hint(z: &[Poly], r: &[Poly], two_gamma2: u32) -> (Vec<Poly>, Vec<u32>, u32) {
    let mut polys = Vec::with_capacity(r.len());
    let mut flat = Vec::with_capacity(r.len() * 256);
    for (zp, rp) in z.iter().zip(r) {
        let mut hp = [0u32; 256];
        for j in 0..256 {
            let r1 = high_bits(rp[j], two_gamma2);
            let v1 = high_bits(add_mod(rp[j], zp[j]), two_gamma2);
            let bit = u32::from(r1.ct_ne(&v1).to_u8());
            hp[j] = bit;
            flat.push(bit);
        }
        polys.push(hp);
    }
    let w = hint_weight(&flat);
    (polys, flat, w)
}

/// Pack a polynomial with coefficients in `[0, 2^bits)` little-endian.
fn simple_bit_pack(p: &Poly, bits: u32, out: &mut [u8]) {
    let mut acc: u64 = 0;
    let mut nb: u32 = 0;
    let mut idx = 0usize;
    let mask = (1u64 << bits) - 1;
    for &c in p {
        acc |= ((c as u64) & mask) << nb;
        nb += bits;
        while nb >= 8 {
            out[idx] = (acc & 0xff) as u8;
            acc >>= 8;
            nb -= 8;
            idx += 1;
        }
    }
}

/// Unpack a polynomial with coefficients in `[0, 2^bits)` little-endian.
fn simple_bit_unpack(b: &[u8], bits: u32) -> Poly {
    let mut out = [0u32; 256];
    let mut acc: u64 = 0;
    let mut nb: u32 = 0;
    let mut i = 0usize;
    let mask = (1u64 << bits) - 1;
    for coeff in out.iter_mut() {
        while nb < bits {
            acc |= (b[i] as u64) << nb;
            i += 1;
            nb += 8;
        }
        *coeff = (acc & mask) as u32;
        acc >>= bits;
        nb -= bits;
    }
    out
}

/// Pack centred coefficients in `[b_bound - (2^bits - 1), b_bound]` via `b_bound - c`.
pub fn bit_pack_centered(p: &Poly, b_bound: i32, bits: u32, out: &mut [u8]) {
    let mut shifted = [0u32; 256];
    for j in 0..256 {
        let c = center(p[j]);
        shifted[j] = (b_bound - c) as u32;
    }
    simple_bit_pack(&shifted, bits, out);
}

/// Unpack centred coefficients packed by `bit_pack_centered` back into `[0, Q)`.
pub fn bit_unpack_centered(b: &[u8], b_bound: i32, bits: u32) -> Poly {
    let raw = simple_bit_unpack(b, bits);
    let mut out = [0u32; 256];
    for j in 0..256 {
        out[j] = reduce_signed((b_bound - raw[j] as i32) as i64);
    }
    out
}

pub fn pk_bytes(p: &CoreParams) -> usize {
    32 + (p.k as usize) * 320
}

pub fn ctilde_bytes(p: &CoreParams) -> usize {
    p.lambda_bytes as usize
}

/// FIPS 204 Algorithm 22: `pkEncode(rho, t1)`.
pub fn pk_encode(p: &CoreParams, rho: &[u8; 32], t1: &[Poly]) -> Vec<u8> {
    let k = p.k as usize;
    let mut out = vec![0u8; 32 + k * 320];
    out[..32].copy_from_slice(rho);
    for (i, poly) in t1.iter().enumerate() {
        simple_bit_pack(poly, 10, &mut out[32 + i * 320..32 + (i + 1) * 320]);
    }
    out
}

/// FIPS 204 Algorithm 23: `pkDecode(pk)`.
pub fn pk_decode(p: &CoreParams, pk: &[u8]) -> Option<([u8; 32], Vec<Poly>)> {
    if pk.len() != pk_bytes(p) {
        return None;
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&pk[..32]);
    let k = p.k as usize;
    let mut t1 = Vec::with_capacity(k);
    for i in 0..k {
        t1.push(simple_bit_unpack(&pk[32 + i * 320..32 + (i + 1) * 320], 10));
    }
    Some((rho, t1))
}

fn w1_bits(p: &CoreParams) -> u32 {
    if p.level == 44 { 6 } else { 4 }
}

fn z_bits(p: &CoreParams) -> u32 {
    if p.level == 44 { 18 } else { 20 }
}

/// FIPS 204 Algorithm 28: `w1Encode(w1)`.
pub fn w1_encode(p: &CoreParams, w1: &[Poly]) -> Vec<u8> {
    let bits = w1_bits(p);
    let poly_len = (256 * bits as usize) / 8;
    let mut out = vec![0u8; w1.len() * poly_len];
    for (i, poly) in w1.iter().enumerate() {
        simple_bit_pack(poly, bits, &mut out[i * poly_len..(i + 1) * poly_len]);
    }
    out
}

/// FIPS 204 Algorithm 26: `sigEncode(c_tilde, z, h)`.
pub fn sig_encode(p: &CoreParams, ctilde: &[u8], z: &[Poly], h: &[Poly]) -> Vec<u8> {
    let zb = z_bits(p);
    let z_poly_len = (256 * zb as usize) / 8;
    let omega = p.omega as usize;
    let k = p.k as usize;
    let mut out = Vec::with_capacity(ctilde.len() + z.len() * z_poly_len + omega + k);
    out.extend_from_slice(ctilde);
    let mut zbuf = vec![0u8; z_poly_len];
    for zp in z {
        bit_pack_centered(zp, p.gamma1 as i32, zb, &mut zbuf);
        out.extend_from_slice(&zbuf);
    }
    // HintBitPack (Algorithm 20)
    let mut hbuf = vec![0u8; omega + k];
    let mut idx = 0usize;
    for (i, hi) in h.iter().enumerate().take(k) {
        for (j, &c) in hi.iter().enumerate() {
            if c != 0 {
                hbuf[idx] = j as u8;
                idx += 1;
            }
        }
        hbuf[omega + i] = idx as u8;
    }
    out.extend_from_slice(&hbuf);
    out
}

/// Decoded FIPS 204 signature components.
pub struct DecodedSig {
    pub ctilde: Vec<u8>,
    pub z: Vec<Poly>,
}

fn validate_sig_typed<P: MlDsaParams>(sig: &[u8]) -> bool {
    let Ok(enc_sig) = EncodedSignature::<P>::try_from(sig) else {
        return false;
    };
    Signature::<P>::decode(&enc_sig).is_some()
}

/// FIPS 204 Algorithm 27: `sigDecode(sig)` validated directly via `ml_dsa::Signature::decode`
/// (delegating canonical HintBitUnpack and `z` norm checks to RustCrypto's `ml-dsa`).
pub fn sig_decode(p: &CoreParams, sig: &[u8]) -> Option<DecodedSig> {
    let valid = match p.level {
        44 => validate_sig_typed::<MlDsa44>(sig),
        65 => validate_sig_typed::<MlDsa65>(sig),
        87 => validate_sig_typed::<MlDsa87>(sig),
        _ => false,
    };
    if !valid {
        return None;
    }
    let c_len = ctilde_bytes(p);
    let zb = z_bits(p);
    let z_poly_len = (256 * zb as usize) / 8;
    let l = p.l as usize;
    let ctilde = sig[..c_len].to_vec();
    let mut z = Vec::with_capacity(l);
    for i in 0..l {
        let start = c_len + i * z_poly_len;
        z.push(bit_unpack_centered(
            &sig[start..start + z_poly_len],
            p.gamma1 as i32,
            zb,
        ));
    }
    Some(DecodedSig { ctilde, z })
}

/// `tr = SHAKE256(pk, 64)`.
pub fn hash_tr(pk: &[u8]) -> [u8; 64] {
    let mut shake = Shake256::default();
    shake.update(pk);
    let mut out = [0u8; 64];
    shake.finalize_xof().read(&mut out);
    out
}

fn compute_mu_typed<P: MlDsaParams>(pk: &[u8], msg: &[u8], ctx: &[u8]) -> Option<[u8; 64]> {
    let enc_pk = EncodedVerifyingKey::<P>::try_from(pk).ok()?;
    let vk = VerifyingKey::<P>::decode(&enc_pk);
    let mu = vk
        .compute_mu(
            |h| {
                h.update(msg);
                Ok(())
            },
            ctx,
        )
        .ok()?;
    Some(mu.into())
}

/// FIPS 204 pure message formatting `mu = H(tr || 0x00 || len(ctx) || ctx || msg)`
/// delegated directly to RustCrypto's `ml_dsa::VerifyingKey::compute_mu`.
pub fn compute_mu_for_level(level: u32, pk: &[u8], msg: &[u8], ctx: &[u8]) -> Option<[u8; 64]> {
    match level {
        44 => compute_mu_typed::<MlDsa44>(pk, msg, ctx),
        65 => compute_mu_typed::<MlDsa65>(pk, msg, ctx),
        87 => compute_mu_typed::<MlDsa87>(pk, msg, ctx),
        _ => None,
    }
}

/// FIPS 204 challenge hash `c_tilde = H(mu || w1Encode(w1))`.
pub fn challenge_hash(p: &CoreParams, mu: &[u8; 64], w1: &[Poly]) -> Vec<u8> {
    let w1_bytes = w1_encode(p, w1);
    let mut shake = Shake256::default();
    shake.update(mu);
    shake.update(&w1_bytes);
    let mut out = vec![0u8; ctilde_bytes(p)];
    shake.finalize_xof().read(&mut out);
    out
}

fn verify_mldsa_typed<P: MlDsaParams>(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    let Ok(enc_pk) = EncodedVerifyingKey::<P>::try_from(pk) else {
        return false;
    };
    let vk = VerifyingKey::<P>::decode(&enc_pk);
    let Ok(enc_sig) = EncodedSignature::<P>::try_from(sig) else {
        return false;
    };
    let Some(signature) = Signature::<P>::decode(&enc_sig) else {
        return false;
    };
    vk.verify_with_context(msg, ctx, &signature)
}

/// Authoritative FIPS 204 verification via `tempoxyz/signatures`'s live `ml-dsa` crate.
pub fn verify_fips204(level: u32, pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    match level {
        44 => verify_mldsa_typed::<MlDsa44>(pk, msg, ctx, sig),
        65 => verify_mldsa_typed::<MlDsa65>(pk, msg, ctx, sig),
        87 => verify_mldsa_typed::<MlDsa87>(pk, msg, ctx, sig),
        _ => false,
    }
}
