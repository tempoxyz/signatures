//! Verification benchmarks across all ML-DSA parameter sets.

#![allow(clippy::unwrap_used, reason = "benchmarks")]
#![allow(clippy::as_conversions, reason = "benchmarks")]
#![allow(clippy::cast_possible_truncation, reason = "benchmarks")]
#![allow(missing_docs, reason = "benchmarks")]

use criterion::{Criterion, criterion_group, criterion_main};
use hybrid_array::Array;
use ml_dsa::*;

fn make_items<P: MlDsaParams>(
    n: usize,
) -> Vec<(EncodedVerifyingKey<P>, Vec<u8>, EncodedSignature<P>)> {
    (0..n)
        .map(|i| {
            let mut seed = Array::default();
            seed[0] = i as u8;
            seed[1] = (i >> 8) as u8;
            let sk = SigningKey::<P>::from_seed(&seed);
            let vk_enc = sk.verifying_key().encode();
            let msg = vec![0x42u8; 32];
            let sig_enc = sk
                .expanded_key()
                .sign_deterministic(&msg, &[])
                .unwrap()
                .encode();
            (vk_enc, msg, sig_enc)
        })
        .collect()
}

fn make_same_key_items<P: MlDsaParams>(
    n: usize,
) -> Vec<(EncodedVerifyingKey<P>, Vec<u8>, EncodedSignature<P>)> {
    let sk = SigningKey::<P>::from_seed(&Array::default());
    let vk_enc = sk.verifying_key().encode();
    (0..n)
        .map(|i| {
            let mut msg = vec![0x42u8; 32];
            msg[0] = i as u8;
            let sig_enc = sk
                .expanded_key()
                .sign_deterministic(&msg, &[])
                .unwrap()
                .encode();
            (vk_enc.clone(), msg, sig_enc)
        })
        .collect()
}

fn bench_param<P: MlDsaParams>(c: &mut Criterion, name: &str) {
    let items = make_items::<P>(8);
    let same_items = make_same_key_items::<P>(8);
    let (vk_enc, msg, sig_enc) = &items[0];
    let vk = VerifyingKey::<P>::decode(vk_enc);
    let sig = Signature::<P>::decode(sig_enc).unwrap();

    c.bench_function(&format!("{name}/cold_verify"), |b| {
        b.iter(|| {
            core::hint::black_box(VerifyingKey::<P>::verify_encoded_with_context(
                core::hint::black_box(vk_enc),
                core::hint::black_box(msg),
                &[],
                core::hint::black_box(sig_enc),
            ))
        });
    });

    c.bench_function(&format!("{name}/cached_verify"), |b| {
        b.iter(|| {
            core::hint::black_box(vk.verify_with_context(
                core::hint::black_box(msg),
                &[],
                core::hint::black_box(&sig),
            ))
        });
    });

    let refs: Vec<_> = items.iter().map(|(v, m, s)| (v, m.as_slice(), s)).collect();
    let mut results = vec![false; 8];
    c.bench_function(&format!("{name}/batch8_distinct"), |b| {
        b.iter(|| {
            VerifyingKey::<P>::verify_encoded_batch(
                core::hint::black_box(&refs),
                &[],
                &mut results,
            );
            core::hint::black_box(&results);
        });
    });

    let same_refs: Vec<_> = same_items
        .iter()
        .map(|(v, m, s)| (v, m.as_slice(), s))
        .collect();
    c.bench_function(&format!("{name}/batch8_same_key"), |b| {
        b.iter(|| {
            VerifyingKey::<P>::verify_encoded_batch(
                core::hint::black_box(&same_refs),
                &[],
                &mut results,
            );
            core::hint::black_box(&results);
        });
    });
}

fn criterion_benchmark(c: &mut Criterion) {
    bench_param::<MlDsa44>(c, "ml-dsa-44");
    bench_param::<MlDsa65>(c, "ml-dsa-65");
    bench_param::<MlDsa87>(c, "ml-dsa-87");
}

criterion_group! {
    name = benches;
    config = Criterion::default()
        .sample_size(1500)
        .warm_up_time(core::time::Duration::from_millis(1000))
        .measurement_time(core::time::Duration::from_secs(8));
    targets = criterion_benchmark
}
criterion_main!(benches);
