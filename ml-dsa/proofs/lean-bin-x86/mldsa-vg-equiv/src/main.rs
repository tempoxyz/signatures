use ml_dsa::{
    B32, EncodedSignature, EncodedVerifyingKey, KeyExport, Keypair, MlDsa44, MlDsa65, MlDsa87,
    Signature, SigningKey, VerifyingKey,
};
use verified_garbage::{mldsa44, mldsa65, mldsa87};

macro_rules! check_mldsa {
    ($name:expr, $P:ty, $vg_mod:ident, $VgSk:ident, $cases:expr) => {{
        let mut batch_pks: Vec<EncodedVerifyingKey<$P>> = Vec::with_capacity($cases);
        let mut batch_msgs: Vec<Vec<u8>> = Vec::with_capacity($cases);
        let mut batch_sigs: Vec<EncodedSignature<$P>> = Vec::with_capacity($cases);

        for i in 0..$cases {
            let mut seed_bytes = [0u8; 32];
            for (b, slot) in seed_bytes.iter_mut().enumerate() {
                *slot = ((i * 37 + b * 13 + 7) & 0xff) as u8;
            }
            let msg: Vec<u8> = (0..(i * 19 + 5)).map(|k| ((k * 29 + i * 3) & 0xff) as u8).collect();
            let ctx: Vec<u8> = (0..(i % 7)).map(|k| ((k * 11 + i) & 0xff) as u8).collect();

            // 1. Byte-exact keygen equivalence
            let rc_kp = SigningKey::<$P>::from_seed(&B32::from(seed_bytes));
            let rc_pk = rc_kp.verifying_key().encode();
            let vg_sk = $vg_mod::$VgSk::from_seed(&seed_bytes).expect("vg keygen");
            let vg_vk = vg_sk.verifying_key();
            assert_eq!(rc_pk.as_slice(), vg_vk.as_bytes().as_slice(), "{}: pk mismatch at case {}", $name, i);

            // 2. Byte-exact deterministic sign equivalence
            let rc_sig = rc_kp.expanded_key().sign_deterministic(&msg, &ctx).expect("rc sign");
            let rc_sig_bytes = rc_sig.encode();
            let vg_sig = vg_sk.sign_deterministic(&msg, &ctx).expect("vg sign");
            assert_eq!(rc_sig_bytes.as_slice(), vg_sig.as_slice(), "{}: sig mismatch at case {}", $name, i);

            // 3. Bidirectional verify (cached, cold, prepared)
            let vg_pvk = vg_vk.clone().prepare();
            assert!(vg_vk.verify(&msg, &ctx, &vg_sig).is_ok());
            assert!(vg_pvk.verify(&msg, &ctx, &vg_sig).is_ok());
            let rc_sig_from_vg = Signature::<$P>::decode(&EncodedSignature::<$P>::try_from(vg_sig.as_slice()).unwrap()).expect("rc decode vg sig");
            assert!(rc_kp.verifying_key().verify_with_context(&msg, &ctx, &rc_sig_from_vg));
            assert!(VerifyingKey::<$P>::verify_encoded_with_context(&rc_pk, &msg, &ctx, &rc_sig_bytes));

            // 4. Negative controls: flipped signature byte & wrong message
            let mut bad_sig_bytes = vg_sig;
            bad_sig_bytes[i % bad_sig_bytes.len()] ^= 0x01;
            assert!(vg_pvk.verify(&msg, &ctx, &bad_sig_bytes).is_err());
            let bad_rc_enc = EncodedSignature::<$P>::try_from(bad_sig_bytes.as_slice()).unwrap();
            assert!(!VerifyingKey::<$P>::verify_encoded_with_context(&rc_pk, &msg, &ctx, &bad_rc_enc));

            let mut bad_msg = msg.clone();
            bad_msg.push(0x42);
            assert!(vg_pvk.verify(&bad_msg, &ctx, &vg_sig).is_err());
            assert!(!rc_kp.verifying_key().verify_with_context(&bad_msg, &ctx, &rc_sig_from_vg));

            if ctx.is_empty() {
                batch_pks.push(rc_pk);
                batch_msgs.push(msg);
                batch_sigs.push(rc_sig_bytes);
            }
        }

        // 5. Batch-verify vg-produced signatures via verify_encoded_batch (with 1 poisoned entry)
        let mut items: Vec<(&EncodedVerifyingKey<$P>, &[u8], &EncodedSignature<$P>)> = batch_pks
            .iter()
            .zip(batch_msgs.iter())
            .zip(batch_sigs.iter())
            .map(|((pk, m), s)| (pk, m.as_slice(), s))
            .collect();
        let mut results = vec![false; items.len()];
        VerifyingKey::<$P>::verify_encoded_batch(&items, b"", &mut results);
        assert!(results.iter().all(|&ok| ok), "{}: batch verify failed", $name);

        let mut bad_sig = batch_sigs[0].clone();
        bad_sig[0] ^= 0x80;
        items[0].2 = &bad_sig;
        VerifyingKey::<$P>::verify_encoded_batch(&items, b"", &mut results);
        assert!(!results[0] && results[1..].iter().all(|&ok| ok), "{}: batch negative control failed", $name);

        println!("PASS {} ({} cases: byte-exact keygen, deterministic sign, bidirectional verify, batch-verify, negative controls)", $name, $cases);
    }};
}

fn main() {
    check_mldsa!("ML-DSA-44", MlDsa44, mldsa44, SigningKey44, 16);
    check_mldsa!("ML-DSA-65", MlDsa65, mldsa65, SigningKey65, 16);
    check_mldsa!("ML-DSA-87", MlDsa87, mldsa87, SigningKey87, 16);
}
