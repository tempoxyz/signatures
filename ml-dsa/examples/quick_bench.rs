#![allow(clippy::unwrap_used)]
#![allow(clippy::as_conversions)]
#![allow(clippy::cast_possible_truncation)]
#![allow(clippy::cast_precision_loss)]
#![allow(missing_docs)]

use ml_dsa::{B32, Keypair, MlDsa44, MlDsa65, MlDsa87, MlDsaParams, SigningKey, VerifyingKey};

fn bench_param<P: MlDsaParams>(name: &str) {
    let seed = B32::default();
    let sk = SigningKey::<P>::from_seed(&seed);
    let vk = sk.verifying_key();
    let msg = vec![0x42u8; 32];
    let sig = sk.expanded_key().sign_deterministic(&msg, &[]).unwrap();
    let vk_enc = vk.encode();
    let sig_enc = sig.encode();

    let iters = 5000u64;

    // Warm cached
    for _ in 0..200 {
        let _ = vk.verify_with_context(&msg, &[], &sig);
    }

    let start = std::time::Instant::now();
    for _ in 0..iters {
        let _ = core::hint::black_box(core::hint::black_box(&vk).verify_with_context(
            core::hint::black_box(&msg),
            &[],
            core::hint::black_box(&sig),
        ));
    }
    let elapsed = start.elapsed();
    println!(
        "{name} cached: {:.3} µs",
        elapsed.as_nanos() as f64 / iters as f64 / 1000.0
    );

    // Warm cold
    for _ in 0..200 {
        let _ = VerifyingKey::<P>::verify_encoded_with_context(&vk_enc, &msg, &[], &sig_enc);
    }

    let start = std::time::Instant::now();
    for _ in 0..iters {
        let _ = core::hint::black_box(VerifyingKey::<P>::verify_encoded_with_context(
            core::hint::black_box(&vk_enc),
            core::hint::black_box(&msg),
            &[],
            core::hint::black_box(&sig_enc),
        ));
    }
    let elapsed = start.elapsed();
    println!(
        "{name} cold:   {:.3} µs",
        elapsed.as_nanos() as f64 / iters as f64 / 1000.0
    );
}

fn main() {
    bench_param::<MlDsa44>("ml-dsa-44");
    bench_param::<MlDsa65>("ml-dsa-65");
    bench_param::<MlDsa87>("ml-dsa-87");
}
