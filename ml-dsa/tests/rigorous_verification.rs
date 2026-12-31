//! Rigorous verification, property-based, adversarial forgery, and AVX2 boundary tests for `ml-dsa`.
//!
//! Covers all three FIPS 204 parameter sets (`MlDsa44`, `MlDsa65`, `MlDsa87`) across:
//! - Deterministic and randomized keygen/sign/verify round-trips over boundary message & context sizes
//! - Exhaustive single-bit forgery tests in `c_tilde`, `z`, and `h`, plus wrong key/msg/context/length
//! - Non-canonical hint encoding rejection (FIPS 204 Algorithm 27)
//! - Explicit boundary & edge-case tests exercising the AVX2-optimized verifier paths
//!   (`UseHint` wraparound, `decompose`/`high_bits` boundaries, `unpack_z`, `t1_shift`, `ExpandA`).

#![allow(
    clippy::unwrap_used,
    clippy::integer_division_remainder_used,
    reason = "integration tests"
)]

use ml_dsa::{
    EncodedSignature, EncodedVerifyingKey, ExpandedSigningKey, Keypair, MlDsa44, MlDsa65, MlDsa87,
    MlDsaParams, Seed, Signature, SignatureEncoding, Signer, SigningKey, Verifier, VerifyingKey,
    signature::digest::Update,
};

#[cfg(feature = "rand_core")]
use ml_dsa::Generate;

/// Parameter metadata used to construct exact byte-level adversarial signatures and keys.
struct Layout {
    lambda: usize,
    k: usize,
    l: usize,
    omega: usize,
    z_bits: usize,
    gamma1: u32,
    beta: u32,
    vk_len: usize,
    sig_len: usize,
}

impl Layout {
    const fn z_poly_bytes(&self) -> usize {
        // 256 coefficients * z_bits / 8 = 32 * z_bits
        32 * self.z_bits
    }

    const fn z_total_bytes(&self) -> usize {
        self.l * self.z_poly_bytes()
    }

    const fn h_offset(&self) -> usize {
        self.lambda + self.z_total_bytes()
    }
}

const LAYOUT_44: Layout = Layout {
    lambda: 32,
    k: 4,
    l: 4,
    omega: 80,
    z_bits: 18,
    gamma1: 1 << 17,
    beta: 78,
    vk_len: 1312,
    sig_len: 2420,
};

const LAYOUT_65: Layout = Layout {
    lambda: 48,
    k: 6,
    l: 5,
    omega: 55,
    z_bits: 20,
    gamma1: 1 << 19,
    beta: 196,
    vk_len: 1952,
    sig_len: 3309,
};

const LAYOUT_87: Layout = Layout {
    lambda: 64,
    k: 8,
    l: 7,
    omega: 75,
    z_bits: 20,
    gamma1: 1 << 19,
    beta: 120,
    vk_len: 2592,
    sig_len: 4627,
};

/// Pack 4 unsigned `bits`-wide values (bits = 18 or 20) into `bits / 2` little-endian bytes,
/// matching FIPS 204 `BitPack` / `encode.rs` fast `unpack_z`.
fn pack_z_group(vals: [u32; 4], bits: usize, out: &mut [u8]) {
    let group_bytes = bits / 2;
    assert_eq!(out.len(), group_bytes);
    let mask = (1u128 << bits) - 1;
    let mut acc: u128 = 0;
    for (idx, &v) in vals.iter().enumerate() {
        acc |= (u128::from(v) & mask) << (idx * bits);
    }
    let le = acc.to_le_bytes();
    out.copy_from_slice(&le[..group_bytes]);
}

/// Write a single raw packed `val = gamma1 - w` into coefficient `(poly, coeff)` of a `z` buffer
/// whose other coefficients are all `0` (`val = gamma1`).
fn make_z_bytes_with_single_coeff(layout: &Layout, poly: usize, coeff: usize, val: u32) -> Vec<u8> {
    let group_bytes = layout.z_bits / 2;
    let mut z_bytes = vec![0u8; layout.z_total_bytes()];
    let mut zero_group = vec![0u8; group_bytes];
    pack_z_group([layout.gamma1; 4], layout.z_bits, &mut zero_group);

    for chunk in z_bytes.chunks_exact_mut(group_bytes) {
        chunk.copy_from_slice(&zero_group);
    }

    let group_idx = coeff / 4;
    let lane = coeff % 4;
    let mut target_vals = [layout.gamma1; 4];
    target_vals[lane] = val;
    let offset = poly * layout.z_poly_bytes() + group_idx * group_bytes;
    pack_z_group(
        target_vals,
        layout.z_bits,
        &mut z_bytes[offset..offset + group_bytes],
    );
    z_bytes
}

/// Fill an entire `z` buffer with the same raw packed value `val`.
fn make_uniform_z_bytes(layout: &Layout, val: u32) -> Vec<u8> {
    let group_bytes = layout.z_bits / 2;
    let mut z_bytes = vec![0u8; layout.z_total_bytes()];
    let mut group = vec![0u8; group_bytes];
    pack_z_group([val; 4], layout.z_bits, &mut group);
    for chunk in z_bytes.chunks_exact_mut(group_bytes) {
        chunk.copy_from_slice(&group);
    }
    z_bytes
}

/// Find a valid signature for `sk` that has at least `min_hints` set hint bits, so hint-bit
/// forgery tests exercise real active hint entries as well as padding and cut bytes.
fn find_signature_with_hints<P: MlDsaParams>(
    sk: &SigningKey<P>,
    layout: &Layout,
    min_hints: usize,
) -> (Vec<u8>, Signature<P>) {
    for ctr in 0u32..512 {
        let msg = format!("hint-bearing-message-{ctr}").into_bytes();
        let sig = sk.expanded_key().sign_deterministic(&msg, b"ctx").unwrap();
        let enc = sig.encode();
        let h_slice = &enc.as_slice()[layout.h_offset()..];
        let total_hints = usize::from(h_slice[layout.omega + layout.k - 1]);
        if total_hints >= min_hints {
            return (msg, sig);
        }
    }
    panic!("failed to find signature with >= {min_hints} hints within 512 messages");
}

// ============================================================================
// Section A: Property-based tests across all 3 FIPS 204 parameter sets
// ============================================================================

macro_rules! rigorous_proptests {
    ($mod_name:ident, $alg:ident) => {
        mod $mod_name {
            use super::*;
            use proptest::prelude::*;

            const MSG_LENS: [usize; 5] = [0, 1, 64, 136, 4096];
            const CTX_LENS: [usize; 3] = [0, 1, 255];

            fn fill_pattern(seed: u8, len: usize) -> Vec<u8> {
                (0..len)
                    .map(|i| seed.wrapping_add(u8::try_from(i % 251).unwrap()))
                    .collect()
            }

            proptest! {
                #![proptest_config(ProptestConfig::with_cases(32))]

                #[test]
                fn deterministic_roundtrip_and_api_consistency(
                    seed in any::<[u8; 32]>(),
                    rnd in any::<[u8; 32]>(),
                    msg_len_idx in 0usize..MSG_LENS.len(),
                    msg_fill in any::<u8>(),
                    ctx_len_idx in 0usize..CTX_LENS.len(),
                    ctx_fill in any::<u8>(),
                ) {
                    let msg = fill_pattern(msg_fill, MSG_LENS[msg_len_idx]);
                    let ctx = fill_pattern(ctx_fill, CTX_LENS[ctx_len_idx]);

                    let seed_arr: Seed = seed.into();
                    let sk = SigningKey::<$alg>::from_seed(&seed_arr);
                    let esk_direct = ExpandedSigningKey::<$alg>::from_seed(&seed_arr);
                    prop_assert_eq!(sk.to_seed(), seed_arr);
                    prop_assert_eq!(sk.expanded_key(), &esk_direct);

                    let vk = sk.verifying_key();
                    let vk_from_esk = esk_direct.verifying_key();
                    prop_assert_eq!(&vk, &vk_from_esk);
                    let vk_enc = vk.encode();
                    let vk_dec = VerifyingKey::<$alg>::decode(&vk_enc);
                    prop_assert_eq!(&vk, &vk_dec);

                    // 1. Deterministic sign + verify_with_context + verify_mu
                    let sig = sk.expanded_key().sign_deterministic(&msg, &ctx).unwrap();
                    let sig_enc = sig.encode();
                    let sig_dec = Signature::<$alg>::decode(&sig_enc).unwrap();
                    prop_assert_eq!(&sig, &sig_dec);
                    prop_assert!(vk_dec.verify_with_context(&msg, &ctx, &sig_dec));

                    let mu = vk_dec
                        .compute_mu(|h| {
                            h.update(&msg);
                            Ok(())
                        }, &ctx)
                        .unwrap();
                    prop_assert!(vk_dec.verify_mu(&mu, &sig_dec));

                    // Pre-computed mu deterministic signing matches sign_deterministic bit-for-bit.
                    let sig_mu = sk.expanded_key().sign_mu_deterministic(&mu);
                    prop_assert_eq!(sig_mu.encode(), sig_enc);

                    // Empty context also agrees with Signer/Verifier traits.
                    if ctx.is_empty() {
                        let sig_trait = sk.sign(&msg);
                        prop_assert_eq!(sig_trait.encode(), sig_enc);
                        prop_assert!(vk_dec.verify(&msg, &sig_trait).is_ok());
                    }

                    // 2. Internal sign/verify round-trip + domain separation from verify_with_context.
                    let sig_int = sk.expanded_key().sign_internal(&[&msg], &rnd.into());
                    let sig_int_dec = Signature::<$alg>::try_from(sig_int.encode().as_slice()).unwrap();
                    prop_assert!(vk_dec.verify_internal(&msg, &sig_int_dec));
                    prop_assert!(!vk_dec.verify_internal(&msg, &sig_dec));
                }

                #[cfg(feature = "rand_core")]
                #[test]
                fn randomized_roundtrip_and_keygen(
                    seed in any::<[u8; 32]>(),
                    msg_len_idx in 0usize..MSG_LENS.len(),
                    msg_fill in any::<u8>(),
                    ctx_len_idx in 0usize..CTX_LENS.len(),
                    ctx_fill in any::<u8>(),
                ) {
                    let msg = fill_pattern(msg_fill, MSG_LENS[msg_len_idx]);
                    let ctx = fill_pattern(ctx_fill, CTX_LENS[ctx_len_idx]);
                    let mut rng = signature::rand_core::UnwrapErr(getrandom::SysRng);

                    let sk = SigningKey::<$alg>::from_seed(&seed.into());
                    let vk = sk.verifying_key();

                    let sig = sk
                        .expanded_key()
                        .sign_randomized(&msg, &ctx, &mut rng)
                        .unwrap();
                    let sig_dec = Signature::<$alg>::decode(&sig.encode()).unwrap();
                    prop_assert!(vk.verify_with_context(&msg, &ctx, &sig_dec));

                    let mu = vk
                        .compute_mu(|h| {
                            h.update(&msg);
                            Ok(())
                        }, &ctx)
                        .unwrap();
                    prop_assert!(vk.verify_mu(&mu, &sig_dec));

                    let sig_mu = sk
                        .expanded_key()
                        .sign_mu_randomized(&mu, &mut rng)
                        .unwrap();
                    prop_assert!(vk.verify_mu(&mu, &sig_mu));
                    prop_assert!(vk.verify_with_context(&msg, &ctx, &sig_mu));

                    // Randomized keygen round-trips through from_seed.
                    let gen_sk = SigningKey::<$alg>::try_generate_from_rng(&mut rng).unwrap();
                    let repro_sk = SigningKey::<$alg>::from_seed(&gen_sk.to_seed());
                    prop_assert_eq!(gen_sk.verifying_key(), repro_sk.verifying_key());
                }
            }
        }
    };
}

rigorous_proptests!(proptest_mldsa44, MlDsa44);
rigorous_proptests!(proptest_mldsa65, MlDsa65);
rigorous_proptests!(proptest_mldsa87, MlDsa87);

// ============================================================================
// Section B: Exhaustive negative & adversarial forgery tests
// ============================================================================

fn test_single_bit_flips_all_regions<P: MlDsaParams>(layout: &Layout, seed_byte: u8) {
    let seed = Seed::from([seed_byte; 32]);
    let sk = SigningKey::<P>::from_seed(&seed);
    let vk = sk.verifying_key();

    let (msg, sig) = find_signature_with_hints(&sk, layout, 4);
    let enc = sig.encode();
    let base = enc.as_slice();
    assert_eq!(base.len(), layout.sig_len);
    assert!(vk.verify_with_context(&msg, b"ctx", &sig));

    let check_tampered = |byte_idx: usize, bit: u8| {
        let mut mutated = enc.clone();
        mutated.as_mut_slice()[byte_idx] ^= 1u8 << bit;
        if let Some(decoded) = Signature::<P>::decode(&mutated) {
            assert!(
                !vk.verify_with_context(&msg, b"ctx", &decoded),
                "forgery accepted after flipping byte {byte_idx} bit {bit}"
            );
        }
    };

    // 1. Exhaustive single-bit flips across EVERY bit of c_tilde.
    for byte_idx in 0..layout.lambda {
        for bit in 0..8u8 {
            check_tampered(byte_idx, bit);
        }
    }

    // 2. Comprehensive single-bit flips across z:
    //    - Every bit in first 32 bytes, middle 32 bytes, last 32 bytes
    //    - LSB and MSB of every single byte in z (every polynomial & unpack_z group)
    let z_start = layout.lambda;
    let z_end = layout.h_offset();
    let z_mid = z_start + (z_end - z_start) / 2;
    for byte_idx in z_start..z_end {
        let full_byte = byte_idx < z_start + 32
            || (byte_idx >= z_mid && byte_idx < z_mid + 32)
            || byte_idx >= z_end - 32;
        if full_byte {
            for bit in 0..8u8 {
                check_tampered(byte_idx, bit);
            }
        } else {
            check_tampered(byte_idx, 0);
            check_tampered(byte_idx, 7);
        }
    }

    // 3. Exhaustive single-bit flips across EVERY bit of h (indices + cuts).
    for byte_idx in z_end..layout.sig_len {
        for bit in 0..8u8 {
            check_tampered(byte_idx, bit);
        }
    }
}

#[test]
fn adversarial_single_bit_flips_mldsa44() {
    test_single_bit_flips_all_regions::<MlDsa44>(&LAYOUT_44, 0x44);
}

#[test]
fn adversarial_single_bit_flips_mldsa65() {
    test_single_bit_flips_all_regions::<MlDsa65>(&LAYOUT_65, 0x65);
}

#[test]
fn adversarial_single_bit_flips_mldsa87() {
    test_single_bit_flips_all_regions::<MlDsa87>(&LAYOUT_87, 0x87);
}

fn test_wrong_key_msg_ctx_and_oversized_ctx<P: MlDsaParams>(layout: &Layout) {
    let sk1 = SigningKey::<P>::from_seed(&Seed::from([0x11; 32]));
    let sk2 = SigningKey::<P>::from_seed(&Seed::from([0x22; 32]));
    let vk1 = sk1.verifying_key();
    let vk2 = sk2.verifying_key();

    let msg = b"rigorous ML-DSA adversarial test message";
    let ctx = b"domain-context";
    let sig = sk1.expanded_key().sign_deterministic(msg, ctx).unwrap();
    assert!(vk1.verify_with_context(msg, ctx, &sig));

    // Wrong verifying key (completely different seed).
    assert!(!vk2.verify_with_context(msg, ctx, &sig));

    // Single-bit flip in verifying key's rho (byte 0, byte 31) and t1 (byte 32, last byte).
    let vk1_enc = vk1.encode();
    for &idx in &[0usize, 15, 31, 32, layout.vk_len / 2, layout.vk_len - 1] {
        let mut bad_vk = vk1_enc.clone();
        bad_vk.as_mut_slice()[idx] ^= 0x01;
        let bad_vk = VerifyingKey::<P>::decode(&bad_vk);
        assert!(
            !bad_vk.verify_with_context(msg, ctx, &sig),
            "accepted with mutated vk byte {idx}"
        );
    }

    // Wrong message variants.
    assert!(!vk1.verify_with_context(b"", ctx, &sig));
    let mut wrong_msg = msg.to_vec();
    wrong_msg[0] ^= 0x01;
    assert!(!vk1.verify_with_context(&wrong_msg, ctx, &sig));
    let mut extended_msg = msg.to_vec();
    extended_msg.push(0);
    assert!(!vk1.verify_with_context(&extended_msg, ctx, &sig));
    assert!(!vk1.verify_with_context(&msg[..msg.len() - 1], ctx, &sig));

    // Wrong context variants.
    assert!(!vk1.verify_with_context(msg, b"", &sig));
    assert!(!vk1.verify_with_context(msg, b"domain-contexu", &sig));
    assert!(!vk1.verify_with_context(msg, b"domain-context ", &sig));

    // Exact 255-byte context succeeds.
    let ctx_255 = [0xABu8; 255];
    let sig_255 = sk1
        .expanded_key()
        .sign_deterministic(msg, &ctx_255)
        .unwrap();
    assert!(vk1.verify_with_context(msg, &ctx_255, &sig_255));

    // Oversized contexts (> 255 bytes) rejected everywhere.
    for bad_len in [256usize, 257, 1024] {
        let bad_ctx = vec![0xCDu8; bad_len];
        assert!(
            sk1.expanded_key()
                .sign_deterministic(msg, &bad_ctx)
                .is_err()
        );
        assert!(
            vk1.compute_mu(
                |h| {
                    h.update(msg);
                    Ok(())
                },
                &bad_ctx
            )
            .is_err()
        );
        assert!(!vk1.verify_with_context(msg, &bad_ctx, &sig_255));

        #[cfg(feature = "rand_core")]
        {
            let mut rng = signature::rand_core::UnwrapErr(getrandom::SysRng);
            assert!(
                sk1.expanded_key()
                    .sign_randomized(msg, &bad_ctx, &mut rng)
                    .is_err()
            );
        }
    }
}

#[test]
fn adversarial_wrong_key_msg_ctx_all_param_sets() {
    test_wrong_key_msg_ctx_and_oversized_ctx::<MlDsa44>(&LAYOUT_44);
    test_wrong_key_msg_ctx_and_oversized_ctx::<MlDsa65>(&LAYOUT_65);
    test_wrong_key_msg_ctx_and_oversized_ctx::<MlDsa87>(&LAYOUT_87);
}

fn test_truncated_and_extended_lengths<P: MlDsaParams>(layout: &Layout) {
    let sk = SigningKey::<P>::from_seed(&Seed::from([0x33; 32]));
    let vk = sk.verifying_key();
    let sig = sk.sign(b"length-check");
    let sig_bytes = sig.to_bytes();
    let vk_bytes = vk.encode();

    assert_eq!(sig_bytes.as_slice().len(), layout.sig_len);
    assert_eq!(vk_bytes.as_slice().len(), layout.vk_len);

    // Signature length checks
    for bad_len in [
        0,
        1,
        layout.sig_len - 1,
        layout.sig_len + 1,
        layout.sig_len + 64,
    ] {
        let mut buf = vec![0u8; bad_len];
        let copy_len = bad_len.min(layout.sig_len);
        buf[..copy_len].copy_from_slice(&sig_bytes.as_slice()[..copy_len]);
        assert!(
            Signature::<P>::try_from(buf.as_slice()).is_err(),
            "accepted signature of invalid length {bad_len}"
        );
    }

    // VerifyingKey length checks
    for bad_len in [
        0,
        1,
        layout.vk_len - 1,
        layout.vk_len + 1,
        layout.vk_len + 64,
    ] {
        let mut buf = vec![0u8; bad_len];
        let copy_len = bad_len.min(layout.vk_len);
        buf[..copy_len].copy_from_slice(&vk_bytes.as_slice()[..copy_len]);
        assert!(
            EncodedVerifyingKey::<P>::try_from(buf.as_slice()).is_err(),
            "accepted verifying key of invalid length {bad_len}"
        );
    }

    // Seed length checks
    for bad_len in [0, 1, 31, 33, 64] {
        let buf = vec![0x42u8; bad_len];
        assert!(Seed::try_from(buf.as_slice()).is_err());
    }
}

#[test]
fn adversarial_truncated_and_extended_lengths_all_param_sets() {
    test_truncated_and_extended_lengths::<MlDsa44>(&LAYOUT_44);
    test_truncated_and_extended_lengths::<MlDsa65>(&LAYOUT_65);
    test_truncated_and_extended_lengths::<MlDsa87>(&LAYOUT_87);
}

fn test_non_canonical_hint_encodings<P: MlDsaParams>(layout: &Layout) {
    let sk = SigningKey::<P>::from_seed(&Seed::from([0x55; 32]));
    let vk = sk.verifying_key();
    let msg = b"hint-canonicality";
    let base_sig = sk.sign(msg).encode();
    let h_off = layout.h_offset();
    let omega = layout.omega;
    let k = layout.k;

    let make_with_h = |h_bytes: &[u8]| -> EncodedSignature<P> {
        let mut enc = base_sig.clone();
        enc.as_mut_slice()[h_off..].copy_from_slice(h_bytes);
        enc
    };

    // Case 1: Non-monotonic cuts (cuts[1] < cuts[0]).
    {
        let mut h = vec![0u8; omega + k];
        h[0] = 3;
        h[omega] = 1;
        h[omega + 1] = 0;
        for c in &mut h[omega + 2..] {
            *c = 1;
        }
        assert!(Signature::<P>::decode(&make_with_h(&h)).is_none());
    }

    // Case 2: Cut exceeds Omega (cuts[K - 1] = Omega + 1, and 255).
    for bad_cut in [u8::try_from(omega + 1).unwrap(), 255u8] {
        let mut h = vec![0u8; omega + k];
        h[omega + k - 1] = bad_cut;
        assert!(Signature::<P>::decode(&make_with_h(&h)).is_none());
    }

    // Case 3: Non-zero trailing padding after max_cut.
    {
        let mut h = vec![0u8; omega + k];
        // 0 hints total, but non-zero byte at index 0 and at index omega - 1.
        h[0] = 1;
        assert!(Signature::<P>::decode(&make_with_h(&h)).is_none());
        h[0] = 0;
        h[omega - 1] = 0xFF;
        assert!(Signature::<P>::decode(&make_with_h(&h)).is_none());
    }

    // Case 4: Duplicate index within a single polynomial (not strictly increasing).
    {
        let mut h = vec![0u8; omega + k];
        h[0] = 17;
        h[1] = 17;
        for c in &mut h[omega..] {
            *c = 2;
        }
        assert!(Signature::<P>::decode(&make_with_h(&h)).is_none());
    }

    // Case 5: Decreasing indices within a single polynomial.
    {
        let mut h = vec![0u8; omega + k];
        h[0] = 42;
        h[1] = 12;
        for c in &mut h[omega..] {
            *c = 2;
        }
        assert!(Signature::<P>::decode(&make_with_h(&h)).is_none());
    }

    // Case 6: All 0xFF hint bytes.
    {
        let h = vec![0xFFu8; omega + k];
        assert!(Signature::<P>::decode(&make_with_h(&h)).is_none());
    }

    // Case 7 (positive decode / negative verify): Canonical max-weight hint (weight == Omega)
    // must decode cleanly and be rejected by verify without panicking.
    {
        let mut h = vec![0u8; omega + k];
        for i in 0..omega {
            h[i] = u8::try_from(i * 3).unwrap();
        }
        for c in &mut h[omega..] {
            *c = u8::try_from(omega).unwrap();
        }
        let decoded = Signature::<P>::decode(&make_with_h(&h))
            .expect("canonical max-weight hint must decode");
        assert!(vk.verify(msg, &decoded).is_err());
    }
}

#[test]
fn adversarial_non_canonical_hints_all_param_sets() {
    test_non_canonical_hint_encodings::<MlDsa44>(&LAYOUT_44);
    test_non_canonical_hint_encodings::<MlDsa65>(&LAYOUT_65);
    test_non_canonical_hint_encodings::<MlDsa87>(&LAYOUT_87);
}

// ============================================================================
// Section C: Explicit boundary & edge-case tests for AVX2 verifier paths
// ============================================================================

/// Exercises `encode.rs` fast `unpack_z` (18-bit / 20-bit, 4 coeffs per 9/10 bytes) across all
/// four sub-lanes (0, 1, 2, 3) and first/last polynomials at exact `gamma1 - beta - 1` (accept)
/// and `gamma1 - beta` (reject) boundaries, then runs real `VerifyingKey::verify`.
fn test_unpack_z_boundaries<P: MlDsaParams>(layout: &Layout) {
    let sk = SigningKey::<P>::from_seed(&Seed::from([0x77; 32]));
    let vk = sk.verifying_key();
    let msg = b"unpack-z-boundary";

    let c_tilde = vec![0x5Au8; layout.lambda];
    let zero_h = vec![0u8; layout.omega + layout.k];

    let make_sig_bytes = |z_bytes: &[u8]| -> EncodedSignature<P> {
        let mut raw = Vec::with_capacity(layout.sig_len);
        raw.extend_from_slice(&c_tilde);
        raw.extend_from_slice(z_bytes);
        raw.extend_from_slice(&zero_h);
        EncodedSignature::<P>::try_from(raw.as_slice()).unwrap()
    };

    // Raw packed values: val = gamma1 - w
    let max_pos_valid = layout.beta + 1; // w = +(gamma1 - beta - 1)
    let max_neg_valid = 2 * layout.gamma1 - layout.beta - 1; // w = -(gamma1 - beta - 1)
    let min_pos_invalid = layout.beta; // w = +(gamma1 - beta) -> norm == gamma1 - beta (invalid)
    let min_neg_invalid = 2 * layout.gamma1 - layout.beta; // w = -(gamma1 - beta) (invalid)

    // Test all 4 sub-lanes in polynomial 0 and polynomial L - 1 (including coefficient 255).
    let positions = [
        (0usize, 0usize),
        (0, 1),
        (0, 2),
        (0, 3),
        (layout.l - 1, 252),
        (layout.l - 1, 253),
        (layout.l - 1, 254),
        (layout.l - 1, 255),
    ];

    for &(poly, coeff) in &positions {
        for &valid_val in &[layout.gamma1, max_pos_valid, max_neg_valid] {
            let z = make_z_bytes_with_single_coeff(layout, poly, coeff, valid_val);
            let enc = make_sig_bytes(&z);
            let sig = Signature::<P>::decode(&enc).unwrap_or_else(|| {
                panic!(
                    "valid boundary z (poly={poly}, coeff={coeff}, val={valid_val}) failed decode"
                )
            });
            // Re-encoding must be lossless.
            assert_eq!(sig.encode(), enc);
            // Real AVX2 verifier must execute cleanly and reject forged signature.
            assert!(vk.verify(msg, &sig).is_err());
        }

        for &invalid_val in &[
            min_pos_invalid,
            min_neg_invalid,
            0,
            (1u32 << layout.z_bits) - 1,
        ] {
            let z = make_z_bytes_with_single_coeff(layout, poly, coeff, invalid_val);
            let enc = make_sig_bytes(&z);
            assert!(
                Signature::<P>::decode(&enc).is_none(),
                "out-of-bound z (poly={poly}, coeff={coeff}, val={invalid_val}) unexpectedly decoded"
            );
        }
    }

    // All-coefficients at max positive and max negative valid norm simultaneously.
    for &uniform_val in &[layout.gamma1, max_pos_valid, max_neg_valid] {
        let z = make_uniform_z_bytes(layout, uniform_val);
        let enc = make_sig_bytes(&z);
        let sig = Signature::<P>::decode(&enc).expect("uniform boundary z must decode");
        assert_eq!(sig.encode(), enc);
        assert!(vk.verify(msg, &sig).is_err());
    }
}

#[test]
fn boundary_unpack_z_all_param_sets() {
    test_unpack_z_boundaries::<MlDsa44>(&LAYOUT_44);
    test_unpack_z_boundaries::<MlDsa65>(&LAYOUT_65);
    test_unpack_z_boundaries::<MlDsa87>(&LAYOUT_87);
}

/// Exercises `t1_shift` (`t1 << 13`), `ExpandA` rejection sampling, `UseHint` wraparound,
/// and `decompose` / `high_bits` boundaries through real `VerifyingKey::decode` + `verify`.
fn test_avx2_verifier_boundary_inputs<P: MlDsaParams>(layout: &Layout) {
    let msg = b"avx2-verifier-boundary-test";

    // 1. Extreme t1_shift patterns:
    //    - t1 = 0 (all zeros)
    //    - t1 = 1023 = 2^10 - 1 (all 0xFF bytes => t1 << 13 == 8_380_416 == q - 1)
    //    - alternating 0xAA / 0x55 bit patterns
    //    Combined with extreme ExpandA rho seeds (0x00, 0xFF, 0xAA, 0x55).
    let rho_patterns = [0x00u8, 0xFF, 0xAA, 0x55];
    let t1_patterns = [0x00u8, 0xFF, 0xAA, 0x55];

    // Build boundary signatures exercising UseHint across AVX2 8-lane boundaries
    // (indices 0, 1, 7, 8, 15, 16, 127, 128, 254, 255) and both z = 0 and max-norm z.
    let boundary_indices: &[u8] = &[0, 1, 7, 8, 15, 16, 127, 128, 254, 255];
    let mut h_boundary = vec![0u8; layout.omega + layout.k];
    let mut cursor = 0usize;
    for poly in 0..layout.k {
        for &idx in boundary_indices {
            if cursor < layout.omega {
                h_boundary[cursor] = idx;
                cursor += 1;
            }
        }
        h_boundary[layout.omega + poly] = u8::try_from(cursor).unwrap();
    }

    let z_zero = make_uniform_z_bytes(layout, layout.gamma1);
    let z_max_pos = make_uniform_z_bytes(layout, layout.beta + 1);
    let z_max_neg = make_uniform_z_bytes(layout, 2 * layout.gamma1 - layout.beta - 1);

    let sig_candidates: Vec<Signature<P>> = [&z_zero, &z_max_pos, &z_max_neg]
        .iter()
        .flat_map(|z| {
            [vec![0u8; layout.omega + layout.k], h_boundary.clone()]
                .into_iter()
                .map(move |h| {
                    let mut raw = Vec::with_capacity(layout.sig_len);
                    raw.extend_from_slice(&vec![0xA5u8; layout.lambda]);
                    raw.extend_from_slice(z);
                    raw.extend_from_slice(&h);
                    let enc = EncodedSignature::<P>::try_from(raw.as_slice()).unwrap();
                    Signature::<P>::decode(&enc).unwrap()
                })
        })
        .collect();

    for &rho_b in &rho_patterns {
        for &t1_b in &t1_patterns {
            let mut raw_vk = vec![t1_b; layout.vk_len];
            raw_vk[..32].fill(rho_b);
            let enc_vk = EncodedVerifyingKey::<P>::try_from(raw_vk.as_slice()).unwrap();
            let vk = VerifyingKey::<P>::decode(&enc_vk);
            assert_eq!(vk.encode(), enc_vk);

            for sig in &sig_candidates {
                // Must execute AVX2 NTT, mul_sub, inverse NTT, decompose, and UseHint cleanly.
                assert!(vk.verify(msg, sig).is_err());
                assert!(!vk.verify_internal(msg, sig));
            }
        }
    }

    // 2. Real valid signatures across diverse seeds (exercising ExpandA rejection sampling
    //    and real UseHint / decompose / high_bits paths on genuine keys and signatures).
    let mut total_hints_verified = 0usize;
    for seed_idx in 0u8..16 {
        let mut seed_bytes = [seed_idx; 32];
        seed_bytes[0] = seed_idx.wrapping_mul(37);
        seed_bytes[31] = !seed_idx;
        let sk = SigningKey::<P>::from_seed(&Seed::from(seed_bytes));
        let vk = sk.verifying_key();
        let vk_redecoded = VerifyingKey::<P>::decode(&vk.encode());

        let m = [seed_idx; 136];
        let sig = sk
            .expanded_key()
            .sign_deterministic(&m, &[seed_idx])
            .unwrap();
        let enc = sig.encode();
        let hints = usize::from(enc.as_slice()[layout.h_offset() + layout.omega + layout.k - 1]);
        total_hints_verified += hints;

        assert!(vk.verify_with_context(&m, &[seed_idx], &sig));
        assert!(vk_redecoded.verify_with_context(&m, &[seed_idx], &sig));
    }
    // Across 16 real signatures, ML-DSA produces dozens/hundreds of active hint bits exercising UseHint.
    assert!(
        total_hints_verified > 0,
        "expected non-zero active hints across 16 real signatures"
    );
}

#[test]
fn boundary_avx2_verifier_paths_mldsa44() {
    test_avx2_verifier_boundary_inputs::<MlDsa44>(&LAYOUT_44);
}

#[test]
fn boundary_avx2_verifier_paths_mldsa65() {
    test_avx2_verifier_boundary_inputs::<MlDsa65>(&LAYOUT_65);
}

#[test]
fn boundary_avx2_verifier_paths_mldsa87() {
    test_avx2_verifier_boundary_inputs::<MlDsa87>(&LAYOUT_87);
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

#[test]
fn regression_avx512_fused_inv_ntt_canonical_range_mldsa44() {
    assert_avx512_if_required();
    // Regression vector from proptest_mldsa44::deterministic_roundtrip_and_api_consistency:
    // After 8 unreduced inverse-NTT layers + mul_splat floor division, a lane in
    // dot_minus_ntt_inverse_use_hint_encode_w1 can land in [q, 2q). Using canonical()
    // rather than canonical_centered() maps (-q, 2q) -> [0, q) and avoids false-negative
    // signature verification rejections on AVX-512 CPUs.
    let seed = Seed::from([
        170, 32, 119, 221, 55, 218, 13, 85, 235, 46, 130, 169, 191, 141, 126, 57, 182, 41, 47, 208,
        156, 52, 88, 76, 123, 102, 12, 227, 246, 31, 46, 1,
    ]);
    let rnd = [
        40, 229, 95, 230, 67, 149, 54, 24, 199, 58, 192, 237, 162, 66, 114, 244, 21, 215, 122, 31,
        165, 40, 228, 219, 20, 118, 217, 132, 12, 48, 98, 85,
    ];
    let msg = [11u8; 1];

    let sk = SigningKey::<MlDsa44>::from_seed(&seed);
    let vk_enc = sk.verifying_key().encode();
    let vk = VerifyingKey::<MlDsa44>::decode(&vk_enc);
    let sig = sk.expanded_key().sign_internal(&[&msg], &rnd.into());
    let sig_enc = sig.encode();
    let sig_dec = Signature::<MlDsa44>::try_from(sig_enc.as_slice()).unwrap();

    assert!(vk.verify_internal(&msg, &sig));
    assert!(vk.verify_internal(&msg, &sig_dec));

    let sig_det = sk.expanded_key().sign_deterministic(&msg, b"").unwrap();
    let sig_det_enc = sig_det.encode();
    assert!(vk.verify_with_context(&msg, b"", &sig_det));
    assert!(VerifyingKey::<MlDsa44>::verify_encoded_with_context(
        &vk_enc,
        &msg,
        b"",
        &sig_det_enc
    ));
}
