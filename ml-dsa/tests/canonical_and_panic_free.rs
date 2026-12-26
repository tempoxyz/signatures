//! Canonical decoding (non-malleability) and panic-freedom tests for ML-DSA.

use ml_dsa::{ExpandedSigningKey, MlDsa44, MlDsa65, MlDsa87, Signature, VerifyingKey};

#[test]
fn mldsa_decode_rejects_malformed_and_never_panics() {
    let seed = [0x42u8; 32].into();
    let sk = ExpandedSigningKey::<MlDsa44>::from_seed(&seed);
    let vk = sk.verifying_key();
    let sig = sk.sign_deterministic(b"msg", b"ctx").unwrap();
    let sig_bytes = sig.encode();

    // 1. Canonical round-trip on valid signature
    let decoded = Signature::<MlDsa44>::decode(&sig_bytes).expect("valid sig decodes");
    assert_eq!(decoded.encode(), sig_bytes);

    // 2. Non-canonical hint encodings must be rejected without panicking:
    // Hint section is the last (omega + k) = 80 + 4 = 84 bytes of MlDsa44 signature.
    let len = sig_bytes.len();
    let hint_start = len - 84;

    // 2a. Non-zero trailing byte after cuts[k-1]
    let mut non_zero_pad = sig_bytes.clone();
    non_zero_pad[hint_start + 79] = 0x01;
    for i in 0..4 {
        non_zero_pad[hint_start + 80 + i] = 0;
    }
    assert!(Signature::<MlDsa44>::decode(&non_zero_pad).is_none());

    // 2b. Non-monotonic cuts (cuts[0] > cuts[1])
    let mut bad_cuts = sig_bytes.clone();
    bad_cuts[hint_start + 80] = 2;
    bad_cuts[hint_start + 81] = 1;
    bad_cuts[hint_start + 82] = 2;
    bad_cuts[hint_start + 83] = 2;
    assert!(Signature::<MlDsa44>::decode(&bad_cuts).is_none());

    // 2c. Cut exceeding omega (81 > 80)
    let mut oob_cut = sig_bytes.clone();
    oob_cut[hint_start + 83] = 81;
    assert!(Signature::<MlDsa44>::decode(&oob_cut).is_none());

    // 2d. Duplicate / unsorted indices within a polynomial
    let mut dup_idx = sig_bytes.clone();
    for b in &mut dup_idx[hint_start..len] {
        *b = 0;
    }
    dup_idx[hint_start] = 5;
    dup_idx[hint_start + 1] = 5;
    for i in 0..4 {
        dup_idx[hint_start + 80 + i] = 2;
    }
    assert!(Signature::<MlDsa44>::decode(&dup_idx).is_none());

    // 3. Arbitrary wrong-length slices never panic
    for bad_len in [0usize, 1, 31, len - 1, len + 1, 8192] {
        let buf = vec![0xA5u8; bad_len];
        assert!(Signature::<MlDsa44>::try_from(buf.as_slice()).is_err());
        assert!(Signature::<MlDsa65>::try_from(buf.as_slice()).is_err());
        assert!(Signature::<MlDsa87>::try_from(buf.as_slice()).is_err());
    }

    // 4. Oversized context (> 255 bytes) returns false / Err without panicking
    let big_ctx = [0u8; 256];
    assert!(!vk.verify_with_context(b"msg", &big_ctx, &sig));
    assert!(sk.sign_deterministic(b"msg", &big_ctx).is_err());

    // 5. VerifyingKey canonical round-trip
    let vk_bytes = vk.encode();
    let vk2 = VerifyingKey::<MlDsa44>::decode(&vk_bytes);
    assert_eq!(vk2.encode(), vk_bytes);

    // 6. ExpandedSigningKey::try_from_expanded validates tr and t0 binding
    #[allow(deprecated)]
    let exp = sk.to_expanded();
    assert!(ExpandedSigningKey::<MlDsa44>::try_from_expanded(&exp).is_some());

    // Tamper with tr (bytes 64..128) -> must reject
    let mut bad_tr = exp.clone();
    bad_tr[64] ^= 0x01;
    assert!(ExpandedSigningKey::<MlDsa44>::try_from_expanded(&bad_tr).is_none());

    // Tamper with t0 (last byte) -> must reject
    let mut bad_t0 = exp.clone();
    let last = bad_t0.len() - 1;
    bad_t0[last] ^= 0x01;
    assert!(ExpandedSigningKey::<MlDsa44>::try_from_expanded(&bad_t0).is_none());
}
