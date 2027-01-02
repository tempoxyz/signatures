use core::ffi::c_void;
use slh_dsa::{ParameterSet, Shake128s, Shake192s, Shake256s, Signature, SigningKey, VerifyingKey};

unsafe extern "C" {
    fn slh_dsa_shake_128s_params() -> *const c_void;
    fn slh_dsa_shake_192s_params() -> *const c_void;
    fn slh_dsa_shake_256s_params() -> *const c_void;

    fn slh_dsa_keypair_internal(
        params: *const c_void,
        out_pk: *mut u8,
        pk_len: usize,
        out_sk: *mut u8,
        sk_len: usize,
        seed: *const u8,
        seed_len: usize,
    ) -> i32;

    fn slh_dsa_sign_internal(
        params: *const c_void,
        out_sig: *mut u8,
        sig_len: usize,
        sk: *const u8,
        sk_len: usize,
        pre: *const u8,
        pre_len: usize,
        msg: *const u8,
        msg_len: usize,
        addrnd: *const u8,
        addrnd_len: usize,
    ) -> i32;

    fn slh_dsa_verify_internal(
        params: *const c_void,
        sig: *const u8,
        sig_len: usize,
        pk: *const u8,
        pk_len: usize,
        pre: *const u8,
        pre_len: usize,
        msg: *const u8,
        msg_len: usize,
    ) -> i32;
}

fn check_param<P: ParameterSet>(
    name: &str,
    params: *const c_void,
    n: usize,
    sig_len: usize,
    cases: usize,
) {
    let pk_len = 2 * n;
    let sk_len = 4 * n;
    let seed_len = 3 * n;

    let mut batch_vks = Vec::with_capacity(cases);
    let mut batch_msgs = Vec::with_capacity(cases);
    let mut batch_sigs = Vec::with_capacity(cases);

    for i in 0..cases {
        let seed: Vec<u8> = (0..seed_len).map(|b| ((i * 41 + b * 17 + 5) & 0xff) as u8).collect();
        let addrnd: Vec<u8> = (0..n).map(|b| ((i * 59 + b * 23 + 11) & 0xff) as u8).collect();
        let msg: Vec<u8> = (0..(i * 13 + 7)).map(|k| ((k * 31 + i) & 0xff) as u8).collect();
        let pre: [u8; 2] = [0u8, 0u8]; // Pure SLH-DSA empty-context prefix: 0x00 || 0x00

        // 1. Keygen equivalence
        let mut aws_pk = vec![0u8; pk_len];
        let mut aws_sk = vec![0u8; sk_len];
        assert_eq!(
            unsafe {
                slh_dsa_keypair_internal(
                    params,
                    aws_pk.as_mut_ptr(),
                    pk_len,
                    aws_sk.as_mut_ptr(),
                    sk_len,
                    seed.as_ptr(),
                    seed_len,
                )
            },
            1,
            "{name} case {i}: aws keypair failed"
        );
        let rc_sk = SigningKey::<P>::try_from(aws_sk.as_slice()).unwrap();
        let rc_vk = VerifyingKey::<P>::try_from(aws_pk.as_slice()).unwrap();
        assert_eq!(rc_sk.as_ref().to_bytes().as_slice(), aws_pk.as_slice());

        // 2. Sign equivalence (deterministic when i % 2 == 0, hedged with explicit addrnd when odd)
        let opt_rand: Option<&[u8]> = if i % 2 == 0 { None } else { Some(addrnd.as_slice()) };
        let rc_sig = rc_sk.slh_sign_internal(&[&pre, msg.as_slice()], opt_rand);
        let rc_sig_bytes = rc_sig.to_bytes();

        let mut aws_sig = vec![0u8; sig_len];
        let (rnd_ptr, rnd_len) = match opt_rand {
            None => (core::ptr::null(), 0),
            Some(r) => (r.as_ptr(), r.len()),
        };
        assert_eq!(
            unsafe {
                slh_dsa_sign_internal(
                    params,
                    aws_sig.as_mut_ptr(),
                    sig_len,
                    aws_sk.as_ptr(),
                    sk_len,
                    pre.as_ptr(),
                    pre.len(),
                    msg.as_ptr(),
                    msg.len(),
                    rnd_ptr,
                    rnd_len,
                )
            },
            1,
            "{name} case {i}: aws sign failed"
        );
        assert_eq!(
            aws_sig.as_slice(),
            rc_sig_bytes.as_slice(),
            "{name} case {i}: signature bytes mismatch"
        );

        // 3. Bidirectional verify equivalence
        assert_eq!(
            unsafe {
                slh_dsa_verify_internal(
                    params,
                    rc_sig_bytes.as_ptr(),
                    rc_sig_bytes.len(),
                    aws_pk.as_ptr(),
                    pk_len,
                    pre.as_ptr(),
                    pre.len(),
                    msg.as_ptr(),
                    msg.len(),
                )
            },
            1,
            "{name} case {i}: aws failed to verify rc sig"
        );
        let sig_from_aws = Signature::<P>::try_from(aws_sig.as_slice()).unwrap();
        assert!(
            rc_vk.slh_verify_internal(&[&pre, msg.as_slice()], &sig_from_aws).is_ok(),
            "{name} case {i}: rc failed to verify aws sig"
        );

        // 4. Negative controls: mutated signature and mutated message rejected by both
        let mut bad_sig = aws_sig.clone();
        bad_sig[(i * 97 + 13) % sig_len] ^= 0x01;
        assert_eq!(
            unsafe {
                slh_dsa_verify_internal(
                    params,
                    bad_sig.as_ptr(),
                    bad_sig.len(),
                    aws_pk.as_ptr(),
                    pk_len,
                    pre.as_ptr(),
                    pre.len(),
                    msg.as_ptr(),
                    msg.len(),
                )
            },
            0,
            "{name} case {i}: aws accepted mutated sig"
        );
        let parsed_bad = Signature::<P>::try_from(bad_sig.as_slice()).unwrap();
        assert!(
            rc_vk.slh_verify_internal(&[&pre, msg.as_slice()], &parsed_bad).is_err(),
            "{name} case {i}: rc accepted mutated sig"
        );

        let mut bad_msg = msg.clone();
        bad_msg[0] ^= 0x80;
        assert_eq!(
            unsafe {
                slh_dsa_verify_internal(
                    params,
                    aws_sig.as_ptr(),
                    aws_sig.len(),
                    aws_pk.as_ptr(),
                    pk_len,
                    pre.as_ptr(),
                    pre.len(),
                    bad_msg.as_ptr(),
                    bad_msg.len(),
                )
            },
            0,
            "{name} case {i}: aws accepted mutated msg"
        );
        assert!(
            rc_vk.slh_verify_internal(&[&pre, bad_msg.as_slice()], &sig_from_aws).is_err(),
            "{name} case {i}: rc accepted mutated msg"
        );

        batch_vks.push(rc_vk);
        batch_msgs.push(msg);
        batch_sigs.push(sig_from_aws);
    }

    // 5. RustCrypto verify_batch over AWS-LC-produced signatures (with empty context matching pre=[0,0])
    let items: Vec<_> = (0..cases)
        .map(|i| (&batch_vks[i], batch_msgs[i].as_slice(), &batch_sigs[i]))
        .collect();
    assert!(
        VerifyingKey::<P>::verify_batch(&items).is_ok(),
        "{name}: verify_batch rejected valid aws-lc signatures"
    );

    println!("PASS {name}: {cases} cases (keygen + sign byte-exact [parallel] + bidirectional verify + verify_batch + negative mutations)");
}

fn main() {
    unsafe {
        check_param::<Shake128s>("SLH-DSA-SHAKE-128s", slh_dsa_shake_128s_params(), 16, 7856, 4);
        check_param::<Shake192s>("SLH-DSA-SHAKE-192s", slh_dsa_shake_192s_params(), 24, 16224, 2);
        check_param::<Shake256s>("SLH-DSA-SHAKE-256s", slh_dsa_shake_256s_params(), 32, 29792, 2);
    }
}
