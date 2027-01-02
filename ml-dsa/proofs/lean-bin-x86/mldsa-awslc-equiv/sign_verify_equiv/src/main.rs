use ml_dsa::{
    B32, EncodedVerifyingKey, Keypair, MlDsa44, MlDsa65, MlDsa87, MlDsaParams, Signature,
    SigningKey, VerifyingKey,
};

unsafe extern "C" {
    fn ml_dsa_44_keypair_internal(pk: *mut u8, sk: *mut u8, seed: *const u8) -> i32;
    fn ml_dsa_44_sign_internal(
        sk: *const u8,
        sig: *mut u8,
        sig_len: *mut usize,
        msg: *const u8,
        msg_len: usize,
        pre: *const u8,
        pre_len: usize,
        rnd: *const u8,
    ) -> i32;
    fn ml_dsa_44_verify_internal(
        pk: *const u8,
        sig: *const u8,
        sig_len: usize,
        msg: *const u8,
        msg_len: usize,
        pre: *const u8,
        pre_len: usize,
    ) -> i32;

    fn ml_dsa_65_keypair_internal(pk: *mut u8, sk: *mut u8, seed: *const u8) -> i32;
    fn ml_dsa_65_sign_internal(
        sk: *const u8,
        sig: *mut u8,
        sig_len: *mut usize,
        msg: *const u8,
        msg_len: usize,
        pre: *const u8,
        pre_len: usize,
        rnd: *const u8,
    ) -> i32;
    fn ml_dsa_65_verify_internal(
        pk: *const u8,
        sig: *const u8,
        sig_len: usize,
        msg: *const u8,
        msg_len: usize,
        pre: *const u8,
        pre_len: usize,
    ) -> i32;

    fn ml_dsa_87_keypair_internal(pk: *mut u8, sk: *mut u8, seed: *const u8) -> i32;
    fn ml_dsa_87_sign_internal(
        sk: *const u8,
        sig: *mut u8,
        sig_len: *mut usize,
        msg: *const u8,
        msg_len: usize,
        pre: *const u8,
        pre_len: usize,
        rnd: *const u8,
    ) -> i32;
    fn ml_dsa_87_verify_internal(
        pk: *const u8,
        sig: *const u8,
        sig_len: usize,
        msg: *const u8,
        msg_len: usize,
        pre: *const u8,
        pre_len: usize,
    ) -> i32;
}

type KeypairFn = unsafe extern "C" fn(*mut u8, *mut u8, *const u8) -> i32;
type SignFn = unsafe extern "C" fn(
    *const u8,
    *mut u8,
    *mut usize,
    *const u8,
    usize,
    *const u8,
    usize,
    *const u8,
) -> i32;
type VerifyFn =
    unsafe extern "C" fn(*const u8, *const u8, usize, *const u8, usize, *const u8, usize) -> i32;

fn check_param<P: MlDsaParams>(
    name: &str,
    pk_len: usize,
    sk_len: usize,
    sig_len: usize,
    aws_kp: KeypairFn,
    aws_sign: SignFn,
    aws_verify: VerifyFn,
) {
    let cases = 16usize;
    for i in 0..cases {
        let mut seed = [0u8; 32];
        let mut rnd = [0u8; 32];
        for b in 0..32 {
            seed[b] = ((i * 37 + b * 13 + 7) & 0xff) as u8;
            rnd[b] = if i % 2 == 0 {
                0
            } else {
                ((i * 53 + b * 19 + 3) & 0xff) as u8
            };
        }
        let msg: Vec<u8> = (0..(i * 19 + 5)).map(|k| ((k * 29 + i) & 0xff) as u8).collect();
        let pre: [u8; 2] = [0u8, 0u8]; // Pure ML-DSA empty-context prefix: 0x00 || len(ctx)=0

        // 1. Keygen equivalence
        let rc_sk = SigningKey::<P>::from_seed(&B32::from(seed));
        let rc_pk = rc_sk.verifying_key().encode();
        let rc_sk_bytes = rc_sk.expanded_key().to_expanded();

        let mut aws_pk = vec![0u8; pk_len];
        let mut aws_sk = vec![0u8; sk_len];
        assert_eq!(
            unsafe { aws_kp(aws_pk.as_mut_ptr(), aws_sk.as_mut_ptr(), seed.as_ptr()) },
            1,
            "{name} case {i}: aws keypair failed"
        );
        assert_eq!(aws_pk.as_slice(), rc_pk.as_slice(), "{name} case {i}: pk mismatch");
        assert_eq!(
            aws_sk.as_slice(),
            rc_sk_bytes.as_slice(),
            "{name} case {i}: sk mismatch"
        );

        // 2. Sign equivalence (byte-for-byte identical signature!)
        let rc_sig = rc_sk.expanded_key().sign_internal(&[&pre, msg.as_slice()], &B32::from(rnd));
        let rc_sig_bytes = rc_sig.encode();

        let mut aws_sig = vec![0u8; sig_len];
        let mut aws_sig_len = sig_len;
        assert_eq!(
            unsafe {
                aws_sign(
                    aws_sk.as_ptr(),
                    aws_sig.as_mut_ptr(),
                    &mut aws_sig_len,
                    msg.as_ptr(),
                    msg.len(),
                    pre.as_ptr(),
                    pre.len(),
                    rnd.as_ptr(),
                )
            },
            1,
            "{name} case {i}: aws sign failed"
        );
        assert_eq!(aws_sig_len, sig_len);
        assert_eq!(
            aws_sig.as_slice(),
            rc_sig_bytes.as_slice(),
            "{name} case {i}: signature bytes mismatch"
        );

        // 3. Bidirectional verify equivalence
        assert_eq!(
            unsafe {
                aws_verify(
                    aws_pk.as_ptr(),
                    rc_sig_bytes.as_ptr(),
                    rc_sig_bytes.len(),
                    msg.as_ptr(),
                    msg.len(),
                    pre.as_ptr(),
                    pre.len(),
                )
            },
            1,
            "{name} case {i}: aws failed to verify rc sig"
        );
        let vk_from_aws = VerifyingKey::<P>::decode(&EncodedVerifyingKey::<P>::try_from(aws_pk.as_slice()).unwrap());
        let sig_from_aws = Signature::<P>::try_from(aws_sig.as_slice()).unwrap();
        assert!(
            vk_from_aws.verify_with_context(msg.as_slice(), &[], &sig_from_aws),
            "{name} case {i}: rc failed to verify aws sig"
        );

        // 4. Negative controls: mutated signature and mutated message rejected by both
        let mut bad_sig = aws_sig.clone();
        bad_sig[i % sig_len] ^= 0x01;
        assert_eq!(
            unsafe {
                aws_verify(
                    aws_pk.as_ptr(),
                    bad_sig.as_ptr(),
                    bad_sig.len(),
                    msg.as_ptr(),
                    msg.len(),
                    pre.as_ptr(),
                    pre.len(),
                )
            },
            0,
            "{name} case {i}: aws accepted mutated sig"
        );
        if let Ok(parsed_bad) = Signature::<P>::try_from(bad_sig.as_slice()) {
            assert!(
                !vk_from_aws.verify_with_context(msg.as_slice(), &[], &parsed_bad),
                "{name} case {i}: rc accepted mutated sig"
            );
        }

        let mut bad_msg = msg.clone();
        bad_msg[0] ^= 0x80;
        assert_eq!(
            unsafe {
                aws_verify(
                    aws_pk.as_ptr(),
                    aws_sig.as_ptr(),
                    aws_sig.len(),
                    bad_msg.as_ptr(),
                    bad_msg.len(),
                    pre.as_ptr(),
                    pre.len(),
                )
            },
            0,
            "{name} case {i}: aws accepted mutated msg"
        );
        assert!(
            !vk_from_aws.verify_with_context(bad_msg.as_slice(), &[], &sig_from_aws),
            "{name} case {i}: rc accepted mutated msg"
        );
    }
    println!("PASS {name}: {cases} cases (keygen + sign byte-exact + bidirectional verify + negative mutations)");
}

fn main() {
    check_param::<MlDsa44>(
        "ML-DSA-44",
        1312,
        2560,
        2420,
        ml_dsa_44_keypair_internal,
        ml_dsa_44_sign_internal,
        ml_dsa_44_verify_internal,
    );
    check_param::<MlDsa65>(
        "ML-DSA-65",
        1952,
        4032,
        3309,
        ml_dsa_65_keypair_internal,
        ml_dsa_65_sign_internal,
        ml_dsa_65_verify_internal,
    );
    check_param::<MlDsa87>(
        "ML-DSA-87",
        2592,
        4896,
        4627,
        ml_dsa_87_keypair_internal,
        ml_dsa_87_sign_internal,
        ml_dsa_87_verify_internal,
    );
}
