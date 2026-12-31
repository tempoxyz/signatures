//! Canonical decoding (non-malleability) and panic-freedom tests for SLH-DSA.

use slh_dsa::signature::{Keypair, Signer};
use slh_dsa::{Shake128f, Shake128s, Signature, SigningKey, VerifyingKey};

#[test]
fn slhdsa_decode_and_verify_never_panic_on_malformed_inputs() {
    let mut rng = rand::rng();
    let sk = SigningKey::<Shake128f>::new(&mut rng);
    let vk = sk.verifying_key();
    let sig = sk.try_sign(b"hello").unwrap();

    // 1. Canonical round-trip on valid signature and verifying key
    let sig_bytes = sig.to_bytes();
    let sig2 = Signature::<Shake128f>::try_from(sig_bytes.as_slice()).unwrap();
    assert_eq!(sig2.to_bytes(), sig_bytes);

    let vk_bytes = vk.to_bytes();
    let vk2 = VerifyingKey::<Shake128f>::try_from(vk_bytes.as_slice()).unwrap();
    assert_eq!(vk2.to_bytes(), vk_bytes);

    // 2. Arbitrary wrong-length slices never panic
    for bad_len in [0usize, 1, 31, 33, sig_bytes.len() - 1, sig_bytes.len() + 1] {
        let buf = vec![0x5Au8; bad_len];
        assert!(Signature::<Shake128f>::try_from(buf.as_slice()).is_err());
        assert!(Signature::<Shake128s>::try_from(buf.as_slice()).is_err());
        if bad_len != vk_bytes.len() {
            assert!(VerifyingKey::<Shake128f>::try_from(buf.as_slice()).is_err());
        }
    }

    // 3. Oversized context (> 255 bytes) rejected cleanly in single & batch verify
    let big_ctx = [0u8; 256];
    assert!(
        vk.try_verify_with_context(b"hello", &big_ctx, &sig)
            .is_err()
    );
    assert!(sk.try_sign_with_context(b"hello", &big_ctx, None).is_err());
    #[cfg(feature = "alloc")]
    assert!(
        VerifyingKey::<Shake128f>::verify_batch_with_context(&[
            (&vk, b"hello", &big_ctx, &sig),
            (&vk, b"hello", b"", &sig),
        ])
        .is_err()
    );
}
