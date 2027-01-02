use signature::{Keypair, Verifier};
use slh_dsa::{Sha2_128s, Shake128f, Shake128s, Shake256s, Signature, SigningKey, VerifyingKey};
use verified_garbage::{slhdsa_sha2_128s, slhdsa_shake_128f, slhdsa_shake_128s, slhdsa_shake_256s};

macro_rules! check_slh {
    ($name:expr, $P:ty, $n:expr, $vg_mod:ident, $VgSk:ident, $cases:expr) => {{
        let mut batch_vks: Vec<VerifyingKey<$P>> = Vec::with_capacity($cases);
        let mut batch_msgs: Vec<Vec<u8>> = Vec::with_capacity($cases);
        let mut batch_sigs: Vec<Signature<$P>> = Vec::with_capacity($cases);

        for i in 0..$cases {
            let mut seed = [0u8; 3 * $n];
            for (b, slot) in seed.iter_mut().enumerate() {
                *slot = ((i * 41 + b * 17 + 5) & 0xff) as u8;
            }
            let msg: Vec<u8> = (0..(i * 13 + 7)).map(|k| ((k * 31 + i) & 0xff) as u8).collect();

            // 1. Byte-exact keygen equivalence
            let rc_sk = SigningKey::<$P>::slh_keygen_internal(
                &seed[0..$n],
                &seed[$n..2 * $n],
                &seed[2 * $n..3 * $n],
            );
            let rc_vk = rc_sk.verifying_key();
            let vg_sk = $vg_mod::$VgSk::from_seed(&seed);
            let vg_vk = vg_sk.verifying_key();
            assert_eq!(rc_vk.to_bytes().as_slice(), vg_vk.as_bytes().as_slice(), "{}: pk mismatch at case {}", $name, i);

            // 2. Byte-exact deterministic sign equivalence
            let rc_sig = rc_sk.try_sign_with_context(&msg, b"", None).expect("rc sign");
            let vg_sig = vg_sk.sign_deterministic(&msg, b"").expect("vg sign");
            assert_eq!(rc_sig.to_bytes().as_slice(), vg_sig.as_slice(), "{}: sig mismatch at case {}", $name, i);

            // 3. Bidirectional verify
            assert!(vg_vk.verify(&msg, b"", &vg_sig).is_ok());
            let rc_sig_from_vg = Signature::<$P>::try_from(vg_sig.as_slice()).expect("rc decode vg sig");
            assert!(rc_vk.verify(&msg, &rc_sig_from_vg).is_ok());

            // 4. Negative control: flipped signature byte
            let mut bad_sig_bytes = vg_sig;
            bad_sig_bytes[(i * 17) % bad_sig_bytes.len()] ^= 0x01;
            assert!(vg_vk.verify(&msg, b"", &bad_sig_bytes).is_err());
            let bad_rc_sig = Signature::<$P>::try_from(bad_sig_bytes.as_slice()).unwrap();
            assert!(rc_vk.verify(&msg, &bad_rc_sig).is_err());

            batch_vks.push(rc_vk);
            batch_msgs.push(msg);
            batch_sigs.push(rc_sig_from_vg);
        }

        // 5. Batch-verify vg-produced signatures via verify_batch_each
        let mut results = vec![false; $cases];
        let items: Vec<(&VerifyingKey<$P>, &[u8], &Signature<$P>)> = batch_vks
            .iter()
            .zip(batch_msgs.iter())
            .zip(batch_sigs.iter())
            .map(|((vk, m), s)| (vk, m.as_slice(), s))
            .collect();
        VerifyingKey::<$P>::verify_batch_each(&items, &mut results);
        assert!(results.iter().all(|&ok| ok), "{}: verify_batch_each failed", $name);

        println!("PASS {} ({} cases: byte-exact keygen, deterministic sign, bidirectional verify, verify_batch_each, negative controls)", $name, $cases);
    }};
}

fn main() {
    check_slh!("SLH-DSA-SHA2-128s", Sha2_128s, 16, slhdsa_sha2_128s, SigningKey128s, 4);
    check_slh!("SLH-DSA-SHAKE-128s", Shake128s, 16, slhdsa_shake_128s, SigningKey128s, 4);
    check_slh!("SLH-DSA-SHAKE-128f", Shake128f, 16, slhdsa_shake_128f, SigningKey128f, 4);
    check_slh!("SLH-DSA-SHAKE-256s", Shake256s, 32, slhdsa_shake_256s, SigningKey256s, 2);
}
