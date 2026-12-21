//! End-to-end threshold ML-DSA tests (verified against live `ml-dsa`) and
//! negative regression tests covering DKG invariants, Pebble-ADA Weak AD-Binding,
//! exact integer fixed-point parameters, per-party share norms, branchless arithmetic,
//! monotonic epoch guards, fallible validation, zeroization, AEAD transport, and ADA self-checks.

use ml_dsa_pebble::channel::{ChannelError, ChannelMeta, EncryptedChannel, MAX_CHUNKS};
#[cfg(feature = "test-utils")]
use ml_dsa_pebble::combine::mu_of;
use ml_dsa_pebble::combine::verify_ad;
use ml_dsa_pebble::core::checks::{
    Q, Q_HALF, center, combine_ok, hint_weight, inf_norm_lt, party_share_norm_ok, reduce_signed,
};
use ml_dsa_pebble::core::dkg_fsm::dkg_subset_size_ok;
use ml_dsa_pebble::core::fixed::{exp_neg_q64, mask128};
use ml_dsa_pebble::core::params::ad_verify_norm_sq_ok;
use ml_dsa_pebble::core::reject::stat;
use ml_dsa_pebble::epoch::MonotonicEpochGuard;
use ml_dsa_pebble::fips204::verify_fips204;
use ml_dsa_pebble::gauss::Gauss;
use ml_dsa_pebble::hash::h_dkg_bound;
#[cfg(feature = "test-utils")]
use ml_dsa_pebble::msg::{dec_z, enc_z};
use ml_dsa_pebble::params::ApprovedParams;
use ml_dsa_pebble::protocol::Session;
use std::os::unix::fs::PermissionsExt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use zeroize::Zeroize;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(prefix: &str) -> std::path::PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::SeqCst);
    std::env::temp_dir().join(format!(
        "ml-dsa-pebble-{}-{}-{}",
        prefix,
        std::process::id(),
        id
    ))
}

fn make_guards(
    n: usize,
    max_epochs: u64,
    prefix: &str,
) -> (Vec<std::path::PathBuf>, Vec<Arc<MonotonicEpochGuard>>) {
    let mut paths = Vec::with_capacity(n);
    let mut guards = Vec::with_capacity(n);
    for i in 0..n {
        let p = fresh_temp_dir(&format!("{prefix}-p{i}"));
        let g = Arc::new(MonotonicEpochGuard::create(&p, max_epochs).unwrap());
        paths.push(p);
        guards.push(g);
    }
    (paths, guards)
}

fn cleanup_dirs(paths: &[std::path::PathBuf]) {
    for p in paths {
        let _ = std::fs::remove_dir_all(p);
    }
}

// =========================================================================
// 1. End-to-end threshold ML-DSA-44 / 65 / 87 verified by live `ml-dsa`
// =========================================================================

#[test]
fn e2e_threshold_mldsa_44_65_87_durable_verified_by_live_mldsa() {
    let cases = [
        (44u32, 2u32, 2u32, 0b11u32),
        (44, 2, 3, 0b101),
        (44, 3, 3, 0b111),
        (65, 2, 2, 0b11),
        (65, 2, 3, 0b110),
        (65, 3, 3, 0b111),
        (87, 2, 2, 0b11),
        (87, 2, 3, 0b011),
        (87, 3, 3, 0b111),
    ];
    for (level, t, n, act) in cases {
        let p = ApprovedParams::pebble(level, t, n).expect("approved Table 3 params");
        let (paths, guards) = make_guards(n as usize, 1024, &format!("e2e-{level}-{t}-{n}"));
        let mut sess = Session::new_durable(p, guards.clone()).expect("durable session");
        let msg = b"tempo formally verified pebble threshold ML-DSA";
        let ctx = b"pebble-ctx";
        let pkg = sess.sign(act, msg, ctx).expect("threshold sign succeeds");
        assert!(pkg.ad_proof().is_none());
        assert!(
            verify_fips204(level, sess.public_key(), msg, ctx, pkg.signature()),
            "live ml-dsa verifier must accept ML-DSA-{level} ({t}-of-{n})"
        );
        // Wrong message or wrong context must fail live ml-dsa verification.
        assert!(!verify_fips204(
            level,
            sess.public_key(),
            b"wrong msg",
            ctx,
            pkg.signature()
        ));
        assert!(!verify_fips204(
            level,
            sess.public_key(),
            msg,
            b"wrong ctx",
            pkg.signature()
        ));
        cleanup_dirs(&paths);
    }
}

#[test]
fn e2e_pebble_ada_mldsa44_durable_sign_ad_and_verify_ad() {
    for (t, n, act) in [(2u32, 2u32, 0b11u32), (2, 3, 0b110), (3, 3, 0b111)] {
        let p = ApprovedParams::pebble_ada(44, t, n).expect("ML-DSA-44 ADA approved");
        let (paths, guards) = make_guards(n as usize, 1024, &format!("ada-44-{t}-{n}"));
        let mut sess = Session::new_durable(p, guards.clone()).unwrap();
        let msg = b"associated-data threshold message";
        let ctx = b"ada-ctx";
        let ad = b"audit-trail-2026-12-19";
        let pkg = sess.sign_ad(act, msg, ctx, ad).expect("sign_ad succeeds");
        let proof = pkg.ad_proof().expect("ADA proof present");
        assert!(verify_fips204(
            44,
            sess.public_key(),
            msg,
            ctx,
            pkg.signature()
        ));
        assert!(verify_ad(
            &p,
            sess.public_key(),
            msg,
            ctx,
            ad,
            pkg.signature(),
            proof
        ));
        // Wrong AD must be rejected by verify_ad!
        assert!(!verify_ad(
            &p,
            sess.public_key(),
            msg,
            ctx,
            b"tampered-ad",
            pkg.signature(),
            proof
        ));
        cleanup_dirs(&paths);
    }
}

#[test]
fn e2e_hardened_dkg_2_of_3_all_levels_and_all_subsets() {
    for level in [44u32, 65, 87] {
        let p = ApprovedParams::pebble(level, 2, 3).unwrap();
        let (paths, guards) = make_guards(3, 1024, &format!("dkg-{level}"));
        let mut sess = Session::new_durable_dkg(p, guards).expect("2-of-3 DKG must succeed");
        for act in [0b011u32, 0b101, 0b110] {
            let msg = format!("dkg level {level} act {act}");
            let pkg = sess.sign(act, msg.as_bytes(), b"").expect("sign after DKG");
            assert!(verify_fips204(
                level,
                sess.public_key(),
                msg.as_bytes(),
                b"",
                pkg.signature()
            ));
        }
        cleanup_dirs(&paths);
    }
}

// =========================================================================
// 2. DKG hardening negative regression tests
// =========================================================================

#[test]
fn dkg_rejects_singleton_and_n_of_n() {
    assert!(!dkg_subset_size_ok(1, 1));
    assert!(!dkg_subset_size_ok(2, 2));
    assert!(!dkg_subset_size_ok(3, 3));
    assert!(dkg_subset_size_ok(3, 2));

    for (t, n) in [(2u32, 2u32), (3, 3)] {
        let p = ApprovedParams::pebble(44, t, n).unwrap();
        let (paths, guards) = make_guards(n as usize, 16, &format!("dkg-reject-{t}-{n}"));
        let err = match Session::new_durable_dkg(p, guards) {
            Ok(_) => panic!("N-of-N DKG ({t},{n}) must be rejected"),
            Err(e) => e,
        };
        assert!(
            err.what.contains("N-of-N"),
            "unexpected error: {}",
            err.what
        );
        cleanup_dirs(&paths);
    }
}

#[test]
fn dkg_commitment_domain_binding_sensitivity() {
    let sid = [1u8; 32];
    let rho = [2u8; 32];
    let base = h_dkg_bound(b"t-cmt", &sid, 44, 3, 2, 0b111, &rho, 0b011, 0, b"payload");
    assert_ne!(
        base,
        h_dkg_bound(b"other", &sid, 44, 3, 2, 0b111, &rho, 0b011, 0, b"payload")
    );
    assert_ne!(
        base,
        h_dkg_bound(
            b"t-cmt", &[9u8; 32], 44, 3, 2, 0b111, &rho, 0b011, 0, b"payload"
        )
    );
    assert_ne!(
        base,
        h_dkg_bound(b"t-cmt", &sid, 65, 3, 2, 0b111, &rho, 0b011, 0, b"payload")
    );
    assert_ne!(
        base,
        h_dkg_bound(b"t-cmt", &sid, 44, 4, 2, 0b111, &rho, 0b011, 0, b"payload")
    );
    assert_ne!(
        base,
        h_dkg_bound(b"t-cmt", &sid, 44, 3, 1, 0b111, &rho, 0b011, 0, b"payload")
    );
    assert_ne!(
        base,
        h_dkg_bound(b"t-cmt", &sid, 44, 3, 2, 0b101, &rho, 0b011, 0, b"payload")
    );
    assert_ne!(
        base,
        h_dkg_bound(
            b"t-cmt", &sid, 44, 3, 2, 0b111, &[8u8; 32], 0b011, 0, b"payload"
        )
    );
    assert_ne!(
        base,
        h_dkg_bound(b"t-cmt", &sid, 44, 3, 2, 0b111, &rho, 0b110, 0, b"payload")
    );
    assert_ne!(
        base,
        h_dkg_bound(b"t-cmt", &sid, 44, 3, 2, 0b111, &rho, 0b011, 1, b"payload")
    );
}

#[cfg(feature = "test-utils")]
#[test]
fn dkg_catches_subset_seed_tamper_and_t0_echo_disagreement() {
    use ml_dsa_pebble::keygen::dkg;
    use ml_dsa_pebble::net::Net;
    use ml_dsa_pebble::rng::ZeroizingRng;

    let p = ApprovedParams::pebble(44, 2, 3).unwrap();
    let dkg_sid = [7u8; 32];

    // 1. Tamper with subset seed reveal -> must abort attributing sender.
    let mut net = Net::from_seed(3, &[11u8; 32]);
    net.tamper_plaintext = Some(Box::new(|info, data| {
        if info.tag == "dkg-sub-seed-rev" && info.from == 1 {
            data[0] ^= 0xff;
        }
    }));
    let mut rngs = vec![
        ZeroizingRng::from_u64(1),
        ZeroizingRng::from_u64(2),
        ZeroizingRng::from_u64(3),
    ];
    let err = match dkg(&p, &dkg_sid, &mut net, &mut rngs) {
        Ok(_) => panic!("tampered subset seed must abort"),
        Err(e) => e,
    };
    assert_eq!(err.by, 1);
    assert_eq!(err.what, "subset seed does not open its commitment");

    // 2. Tamper ONLY with the t0 half (bytes 32..64) of DKG echo -> must abort!
    let mut net2 = Net::from_seed(3, &[12u8; 32]);
    net2.tamper_plaintext = Some(Box::new(|info, data| {
        if info.tag == "dkg-echo" && info.from == 2 {
            data[32] ^= 1; // flip t0 digest only, keep pk digest intact!
        }
    }));
    let mut rngs2 = vec![
        ZeroizingRng::from_u64(4),
        ZeroizingRng::from_u64(5),
        ZeroizingRng::from_u64(6),
    ];
    let err2 = match dkg(&p, &dkg_sid, &mut net2, &mut rngs2) {
        Ok(_) => panic!("t0 echo mismatch must abort"),
        Err(e) => e,
    };
    assert_eq!(err2.by, 2);
    assert_eq!(err2.what, "DKG echo t0 disagreement");
}

// =========================================================================
// 3. Pebble-ADA Weak AD-Binding & fixed-point ln(M) negative regression tests
// =========================================================================

#[test]
fn pebble_ada_restricted_to_mldsa44_only() {
    for (t, n) in [(2, 2), (2, 3), (3, 3)] {
        assert!(
            ApprovedParams::pebble_ada(65, t, n).is_none(),
            "ML-DSA-65 ADA must be rejected"
        );
        assert!(
            ApprovedParams::pebble_ada(87, t, n).is_none(),
            "ML-DSA-87 ADA must be rejected"
        );
        let p = ApprovedParams::pebble_ada(44, t, n).expect("ML-DSA-44 ADA allowed");
        assert_eq!(p.k(), 4);
        assert_eq!(p.l(), 4);
        assert_eq!(p.sigma_ad(), Some(105424));
    }
}

#[test]
fn fixed_point_ln_m_q64_constants_accurate() {
    // M = 2.00 -> ln(2) * 2^64 = 12786308645202655659, exp(-ln(2)) = 0.5 -> 2^63
    let p65 = ApprovedParams::pebble(65, 2, 2).unwrap();
    assert_eq!(p65.ln_m_q64(), 12786308645202655659);
    let half = exp_neg_q64(p65.ln_m_q64());
    let target = 1u64 << 63;
    assert!(
        half.abs_diff(target) <= 4,
        "exp(-ln 2) must equal 0.5 within 4 ulp"
    );
}

// =========================================================================
// 4. Per-party Round-3 share norm (||z_j||_inf) & Round-1 transcript echo tests
// =========================================================================

#[cfg(feature = "test-utils")]
#[test]
fn corrupted_round3_share_aborts_immediately_without_256_retries() {
    let p = ApprovedParams::pebble(44, 2, 2)
        .unwrap()
        .with_sessions(16)
        .unwrap();
    let mut sess = Session::test_seeded(p, 42);
    let kk = p.k_sessions();
    let l = p.l();

    // Party 1 tampers its first accepted Round-3 share to have a huge coefficient Q/2 - 1
    // (exceeding per_party_z_bound, while still being canonical < Q on the wire).
    sess.net.tamper_plaintext = Some(Box::new(move |info, data| {
        if info.phase == "sign"
            && info.round == 3
            && info.tag == "z"
            && info.from == 1
            && let Some(mut zs) = dec_z(data, kk, l)
        {
            for vec_p in zs.iter_mut().flatten() {
                vec_p[0][0] = Q_HALF as u32; // huge centred coefficient = 4190208 >> per_party_z_bound
            }
            *data = enc_z(&zs);
        }
    }));

    let err = sess.sign(0b11, b"dos test", b"").unwrap_err();
    assert_eq!(err.by, 1);
    assert_eq!(err.what, "round-3 share norm bound exceeded");
    // Must abort on attempt 1, NEVER silently retry 256 times!
    assert_eq!(sess.last.attempts, 1);
}

#[cfg(feature = "test-utils")]
#[test]
fn round1_equivocation_caught_by_transcript_echo() {
    let p = ApprovedParams::pebble(44, 2, 3).unwrap();
    let mut sess = Session::test_seeded(p, 99);
    // Equivocate Round-1 commitment from party 0 to party 2 (leaving party 1's view intact).
    sess.net.tamper_plaintext = Some(Box::new(|info, data| {
        if info.phase == "sign"
            && info.round == 1
            && info.tag == "cmt"
            && info.from == 0
            && info.to == 2
        {
            data[0] ^= 0x01;
        }
    }));
    let err = sess.sign(0b111, b"equivocation", b"").unwrap_err();
    // Wait: 0b111 is invalid for 2-of-3; let's test with 3-of-3!
    let _ = err;

    let p3 = ApprovedParams::pebble(44, 3, 3).unwrap();
    let mut sess3 = Session::test_seeded(p3, 100);
    sess3.net.tamper_plaintext = Some(Box::new(|info, data| {
        if info.phase == "sign"
            && info.round == 1
            && info.tag == "cmt"
            && info.from == 0
            && info.to == 2
        {
            data[0] ^= 0x01;
        }
    }));
    let err3 = sess3.sign(0b111, b"equivocation", b"").unwrap_err();
    assert_eq!(err3.what, "round-1 transcript echo mismatch");
}

// =========================================================================
// 5. Branchless arithmetic property tests (center, reduce_signed, mask128)
// =========================================================================

#[test]
fn branchless_center_reduce_signed_and_mask128() {
    assert_eq!(mask128(false), 0);
    assert_eq!(mask128(true), u128::MAX);

    for r in [0u32, 1, 100, Q_HALF as u32, Q_HALF as u32 + 1, Q - 2, Q - 1] {
        let got = center(r);
        let expect = if r > (Q - 1) / 2 {
            r as i32 - Q as i32
        } else {
            r as i32
        };
        assert_eq!(got, expect, "center({r})");
    }

    let q = Q as i64;
    for x in [
        i64::MIN,
        i64::MIN + 1,
        -(1i64 << 50),
        -2 * q - 1,
        -2 * q,
        -q - 1,
        -q,
        -q + 1,
        -1,
        0,
        1,
        q - 1,
        q,
        q + 1,
        2 * q,
        1i64 << 50,
        i64::MAX - 1,
        i64::MAX,
    ] {
        let got = reduce_signed(x);
        let expect = x.rem_euclid(q) as u32;
        assert_eq!(got, expect, "reduce_signed({x})");
        assert!(got < Q);
    }
}

// =========================================================================
// 6. O(1) MonotonicEpochGuard anti-rollback & lifetime-cap regression tests
// =========================================================================

#[test]
fn monotonic_epoch_guard_o1_2_fsyncs_atomic_0700_cap_and_rollback() {
    let dir = fresh_temp_dir("epoch-guard");
    let guard = Arc::new(MonotonicEpochGuard::create(&dir, 2).unwrap());

    // Atomic 0o700 permissions on directory!
    let mode = std::fs::metadata(&dir).unwrap().permissions().mode() & 0o777;
    assert_eq!(mode, 0o700, "guard dir must have mode 0o700");

    // Attempt 1: exactly 2 fsyncs (1 begin + 1 consume), O(1) files.
    let e1 = guard.begin_attempt().unwrap();
    assert_eq!(e1, 1);
    assert_eq!(guard.fsync_count(), 1);
    // Active fence blocks concurrent begin_attempt!
    assert!(guard.begin_attempt().is_err());
    guard.consume_attempt(e1).unwrap();
    assert_eq!(guard.fsync_count(), 2);
    // Replay of spent epoch refused!
    assert!(guard.consume_attempt(e1).is_err());

    // Attempt 2: reaches Q_Sign cap (max_epochs = 2).
    let e2 = guard.begin_attempt().unwrap();
    assert_eq!(e2, 2);
    guard.consume_attempt(e2).unwrap();
    assert_eq!(guard.fsync_count(), 4);

    // Attempt 3: blocked by Q_Sign lifetime cap!
    assert!(guard.begin_attempt().is_err());

    // O(1) disk footprint: only identity, format, epoch.bin!
    let entries: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert_eq!(entries.len(), 3);
    assert_eq!(
        std::fs::metadata(dir.join("epoch.bin")).unwrap().len(),
        1024
    );

    // Wrong identity refused on reopen; correct identity succeeds.
    assert!(MonotonicEpochGuard::open(&dir, [0xAA; 32]).is_err());
    let reopened = MonotonicEpochGuard::open(&dir, guard.identity()).unwrap();
    assert_eq!(reopened.current_state().unwrap().epoch, 2);
    reopened.halt().unwrap();
    assert!(reopened.current_state().unwrap().halted);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn exactly_2_fsyncs_per_attempt_for_both_k2_and_k150() {
    // Compare K=2 (Pebble) vs K=150 (Pebble-ADA): BOTH must do 2 fsyncs per attempt!
    let p_small = ApprovedParams::pebble(44, 2, 2).unwrap(); // K = 2
    let (paths1, guards1) = make_guards(2, 1024, "epoch-k2");
    let mut s1 = Session::new_durable(p_small, guards1.clone()).unwrap();
    let _ = s1.sign(0b11, b"k2", b"").unwrap();
    let att1 = s1.last.attempts as u64;
    assert_eq!(guards1[0].fsync_count(), 2 * att1);
    assert_eq!(guards1[1].fsync_count(), 2 * att1);
    cleanup_dirs(&paths1);

    let p_ada = ApprovedParams::pebble_ada(44, 2, 2).unwrap(); // K = 150!
    let (paths2, guards2) = make_guards(2, 1024, "epoch-k150");
    let mut s2 = Session::new_durable(p_ada, guards2.clone()).unwrap();
    let _ = s2.sign_ad(0b11, b"k150", b"", b"ad").unwrap();
    let att2 = s2.last.attempts as u64;
    assert_eq!(
        guards2[0].fsync_count(),
        2 * att2,
        "K=150 must still do exactly 2 fsyncs/attempt!"
    );
    assert_eq!(
        guards2[1].fsync_count(),
        2 * att2,
        "K=150 must still do exactly 2 fsyncs/attempt!"
    );
    cleanup_dirs(&paths2);
}

#[cfg(feature = "test-utils")]
#[test]
fn vm_snapshot_rollback_between_sign0_and_sign2_refused() {
    use ml_dsa_pebble::party::SignRequest;

    let p = ApprovedParams::pebble(44, 2, 2)
        .unwrap()
        .with_sessions(4)
        .unwrap();
    let (paths, guards) = make_guards(2, 100, "epoch-rollback");
    let mut sess = Session::test_with_guards(p, 77, guards).unwrap();
    let mu = mu_of(p.level(), sess.public_key(), b"rollback", b"").unwrap();
    let req = SignRequest {
        act: 0b11,
        mu,
        attempt: [5u8; 32],
        ad: None,
    };

    let (s0_r1, c0) = sess.party_mut(0).start_signing(req.clone()).unwrap();
    let (s1_r1, c1) = sess.party_mut(1).start_signing(req.clone()).unwrap();
    // Simulate an external hypervisor VM memory snapshot taken after Round 1.
    let s0_snap = s0_r1.simulate_vm_snapshot_clone();
    let (s0_r2, w0) = s0_r1.open_round2(&[c0.clone(), c1.clone()]).unwrap();
    let (s1_r2, w1) = s1_r1.open_round2(&[c0.clone(), c1]).unwrap();
    let _ = s0_r2
        .sign_round3(sess.party_mut(0), &[w0.clone(), w1.clone()])
        .unwrap();
    let _ = s1_r2.sign_round3(sess.party_mut(1), &[w0, w1]).unwrap();

    // Roll back party 0 to the external VM snapshot after Round 1 and try to answer a new challenge!
    let (s1_new_r1, c1_new) = sess.party_mut(1).start_signing(req).unwrap();
    let (s0_replay_r2, w0_replay) = s0_snap.open_round2(&[c0.clone(), c1_new.clone()]).unwrap();
    let (s1_new_r2, w1_new) = s1_new_r1.open_round2(&[c0, c1_new]).unwrap();
    let err = s0_replay_r2
        .sign_round3(sess.party_mut(0), &[w0_replay, w1_new])
        .unwrap_err();
    s1_new_r2.abandon();
    assert_eq!(
        err.what,
        "monotonic epoch consumption refused (possible rollback)"
    );
    cleanup_dirs(&paths);
}

// =========================================================================
// 7. Fallible validation, zeroization, AEAD transport, & ADA self-verification tests
// =========================================================================

#[test]
fn fallible_stat_gauss_and_core_checks() {
    // reject::stat returns None on mismatched lengths
    assert_eq!(stat(&[1, 2], &[1]), None);
    assert_eq!(
        stat(&[3, -2], &[1, 2]),
        Some((2 * 3 - 1) + (2 * (-2) - 2) * 2)
    );

    // Fallible Gauss::new rejects out-of-range widths
    assert!(Gauss::new(0).is_none());
    assert!(Gauss::new(1).is_none());
    assert!(Gauss::new(1 << 20).is_none());
    assert!(Gauss::new(12000).is_some());

    // Core checks
    assert!(!inf_norm_lt(&[100], 100));
    assert!(inf_norm_lt(&[-99, 99], 100));
    assert_eq!(hint_weight(&[0, 1, 0, 1, 1]), 3);
    assert!(!party_share_norm_ok(&[10], 0));
    assert!(combine_ok(&[10], &[20], &[1, 0, 1], 100, 10, 20, 2));
    assert!(!combine_ok(&[10], &[20], &[1, 1, 1], 100, 10, 20, 2));

    // verify_ad norm check uses sigma1
    assert!(ad_verify_norm_sq_ok(0, 12000, 2, 4));
    assert!(!ad_verify_norm_sq_ok(u128::MAX, 12000, 2, 4));
}

#[test]
fn zeroize_clears_key_share() {
    let p = ApprovedParams::pebble(44, 2, 2).unwrap();
    let mut rng = ml_dsa_pebble::rng::ZeroizingRng::from_seed([3u8; 32]);
    let (_pk, mut keys) = ml_dsa_pebble::keygen::dealer(&p, &mut rng);
    keys[0].zeroize();
    assert_eq!(keys[0].rho, [0u8; 32]);
    assert_eq!(keys[0].tr, [0u8; 64]);
    assert!(keys[0].t0.iter().all(|poly| poly.iter().all(|&c| c == 0)));
}

#[test]
fn encrypted_channel_rejects_tamper_replay_and_aad_mismatch() {
    let (mut tx, mut rx) = EncryptedChannel::handshake_pair().unwrap();
    assert_ne!(tx.remote_static(), rx.remote_static());
    let meta = ChannelMeta {
        phase: "sign",
        round: 1,
        from: 0,
        to: 1,
        tag: "cmt",
    };

    let f0 = tx.seal(&meta, b"secret-share-payload").unwrap();
    // 1. Tampered ciphertext fails Noise ChaCha20-Poly1305 authentication (without advancing nonce)
    let mut bad_ct = f0.clone();
    *bad_ct.last_mut().unwrap() ^= 1;
    assert_eq!(
        rx.open(&meta, &bad_ct),
        Err(ChannelError::AuthenticationFailed)
    );
    // 2. Valid open succeeds
    assert_eq!(rx.open(&meta, &f0).unwrap(), b"secret-share-payload");
    // 3. Replay of f0 fails Noise's strictly monotonic nonce
    assert_eq!(rx.open(&meta, &f0), Err(ChannelError::AuthenticationFailed));
    // 4. Wrong metadata (round changed) fails authentication
    let f1 = tx.seal(&meta, b"second-payload").unwrap();
    let wrong_meta = ChannelMeta { round: 2, ..meta };
    assert_eq!(
        rx.open(&wrong_meta, &f1),
        Err(ChannelError::AuthenticationFailed)
    );
    // 5. Large (> 65 KiB) multi-chunk Noise payload round-trips cleanly
    let big = vec![0xA5u8; 150_000];
    let f_big = tx.seal(&meta, &big).unwrap();
    assert_eq!(rx.open(&meta, &f_big).unwrap(), big);
}

#[test]
fn encrypted_channel_rejects_unauthenticated_num_chunks_without_oom() {
    let (mut tx, mut rx) = EncryptedChannel::handshake_pair().unwrap();
    let meta = ChannelMeta {
        phase: "sign",
        round: 2,
        from: 0,
        to: 1,
        tag: "w",
    };

    // 4-byte frame with num_chunks = u32::MAX must cleanly return Err without panic/OOM.
    let oom_probe = u32::MAX.to_le_bytes();
    assert_eq!(
        rx.open(&meta, &oom_probe),
        Err(ChannelError::MalformedFrame)
    );

    // num_chunks == 0 and num_chunks == MAX_CHUNKS + 1 must also be rejected cleanly.
    assert_eq!(
        rx.open(&meta, &0u32.to_le_bytes()),
        Err(ChannelError::MalformedFrame)
    );
    assert_eq!(
        rx.open(&meta, &((MAX_CHUNKS as u32) + 1).to_le_bytes()),
        Err(ChannelError::MalformedFrame)
    );

    // Valid num_chunks == MAX_CHUNKS with truncated body must be rejected before allocation.
    assert_eq!(
        rx.open(&meta, &(MAX_CHUNKS as u32).to_le_bytes()),
        Err(ChannelError::MalformedFrame)
    );

    // Rejecting malformed frames must NOT advance Noise transport state.
    let valid_frame = tx.seal(&meta, b"still-in-sync").unwrap();
    assert_eq!(rx.open(&meta, &valid_frame).unwrap(), b"still-in-sync");
}

#[cfg(feature = "test-utils")]
#[test]
fn mitm_ciphertext_tamper_aborts_session() {
    let p = ApprovedParams::pebble(44, 2, 2).unwrap();
    let mut sess = Session::test_seeded(p, 55);
    sess.net.tamper_ciphertext = Some(Box::new(|info, frame| {
        if info.phase == "sign" && info.round == 1 && info.from == 0 {
            let last = frame.len() - 1;
            frame[last] ^= 0x80;
        }
    }));
    let err = sess.sign(0b11, b"mitm", b"").unwrap_err();
    assert_eq!(err.what, "encrypted channel authentication failed");
}

#[cfg(feature = "test-utils")]
#[test]
fn sign_ad_self_checks_verify_ad_before_release() {
    let p = ApprovedParams::pebble_ada(44, 2, 2).unwrap();
    let mut sess = Session::test_seeded(p, 123);
    // Corrupt party 0's local t0 ONLY (so Combine succeeds with FIPS 204 sig,
    // OR the emitted proof has inconsistent t0 vs party 1's view; wait: if both parties
    // use a corrupted t0 that doesn't match pk's t1/A*s, verify_ad checks ||A z - c(2^d t1 + t0) - w||
    // and fails!). Let's corrupt t0 identically on BOTH parties so signing completes a FIPS 204
    // signature, yet the ADA proof is invalid -> mandatory self-verification MUST catch it and refuse release!
    for i in 0..2 {
        // Flip t0[0][0] significantly (still valid 13-bit centred value in (-4096, 4096], e.g. add 4000 mod Q)
        for j in 0..256 {
            sess.party_mut(i).key_mut_for_test().t0[0][j] = 4095;
        }
    }
    let err = sess
        .sign_ad(0b11, b"ada-self-check", b"", b"ad")
        .unwrap_err();
    assert_eq!(err.what, "verify_ad self-check failed before release");
}

#[cfg(feature = "test-utils")]
#[test]
fn sign2_owner_check_failure_burns_epoch_instead_of_lockout() {
    use ml_dsa_pebble::party::SignRequest;

    let p = ApprovedParams::pebble(44, 2, 2)
        .unwrap()
        .with_sessions(4)
        .unwrap();
    let (paths, guards) = make_guards(2, 100, "epoch-early-err");
    let mut sess = Session::test_with_guards(p, 88, guards.clone()).unwrap();
    let mu = mu_of(p.level(), sess.public_key(), b"early-err", b"").unwrap();
    let req = SignRequest {
        act: 0b11,
        mu,
        attempt: [9u8; 32],
        ad: None,
    };

    let (s0_r1, c0) = sess.party_mut(0).start_signing(req.clone()).unwrap();
    let (s1_r1, c1) = sess.party_mut(1).start_signing(req.clone()).unwrap();
    assert!(guards[0].current_state().unwrap().active);
    let (s0_r2, w0) = s0_r1.open_round2(&[c0.clone(), c1.clone()]).unwrap();
    let (s1_r2, w1) = s1_r1.open_round2(&[c0, c1]).unwrap();

    // Tamper party 0's key index so check_owner() fails in sign_round3.
    sess.party_mut(0).key_mut_for_test().i = 99;
    let err = s0_r2
        .sign_round3(sess.party_mut(0), &[w0.clone(), w1.clone()])
        .unwrap_err();
    assert_eq!(err.what, "guard owner integrity check failed");
    // EpochLease must have consumed the active epoch rather than permanently locking out the guard!
    let st0 = guards[0].current_state().unwrap();
    assert!(
        !st0.active,
        "guard must not remain active=true after sign_round3 early error"
    );
    assert_eq!(st0.spent_epoch, 1);

    // Restoring party 0's key index allows subsequent attempts to proceed cleanly.
    sess.party_mut(0).key_mut_for_test().i = 0;
    let _ = s1_r2.sign_round3(sess.party_mut(1), &[w0, w1]).unwrap();
    let next_req = SignRequest {
        act: 0b11,
        mu,
        attempt: [10u8; 32],
        ad: None,
    };
    let (s0_next, _) = sess
        .party_mut(0)
        .start_signing(next_req)
        .expect("guard must not be locked out");
    s0_next.abandon();
    cleanup_dirs(&paths);
}

// =========================================================================
// 8. Extended-precision exp_neg tail, attempt ADA enforcement, RetryGuard,
//    2-of-3 DKG leader framing, constant-time rounding, TCP Noise, & KeyShare AEAD
// =========================================================================

#[test]
fn exp_neg_extended_nonzero_through_5585_sigma_tail_and_trial_extended() {
    use ml_dsa_pebble::core::fixed::{
        LN2_Q64, exp_neg_extended, exp_neg_u256_threshold, lt_exp_neg_u256,
    };
    use ml_dsa_pebble::core::gauss::{bits_for, coef_q96, trial, trial_extended};

    // Old Q64 exp_neg_q64 clips to 0 for k >= 65.
    assert_eq!(exp_neg_q64(65 * LN2_Q64), 0);

    // Extended exp_neg remains strictly positive across the entire 5.585*sigma / 2^-141 / k <= 203 window.
    for k in [0u128, 1, 64, 65, 100, 141, 203] {
        let x = k * LN2_Q64;
        let (mant, shift) = exp_neg_extended(x);
        assert!(mant >= (1u128 << 64).saturating_sub(LN2_Q64) as u64);
        assert_eq!(shift, k as u32);
        let (t0, t1, t2, t3) = exp_neg_u256_threshold(x);
        assert!(
            (t0 | t1 | t2 | t3) != 0,
            "threshold must be non-zero at k={k}"
        );
        assert!(
            lt_exp_neg_u256(x, 0, 0, 0, 0),
            "u=0 must be accepted at k={k}"
        );
    }

    // At m = floor(5.585 * sigma), old trial clips to 0 while trial_extended accepts u = 0!
    for sigma in [12_000u64, 50_000u64] {
        let coef = coef_q96(sigma);
        let bits = bits_for(sigma);
        let m = (sigma * 5585) / 1000;
        assert!(
            !trial(coef, bits, m, 0).0,
            "legacy Q64 trial clips at 5.585*sigma"
        );
        let (ok, x) = trial_extended(coef, bits, m, 0, 0, 0, 0);
        assert!(ok, "trial_extended must accept u=0 at 5.585*sigma");
        assert_eq!(x, m as i64);
    }
}

#[cfg(feature = "test-utils")]
#[test]
fn session_attempt_enforces_verify_ad_unconditionally() {
    use ml_dsa_pebble::core::checks::release_ada_proof_ok;

    assert!(!release_ada_proof_ok(false, false));
    assert!(!release_ada_proof_ok(false, true));
    assert!(!release_ada_proof_ok(true, false));
    assert!(release_ada_proof_ok(true, true));

    let p = ApprovedParams::pebble_ada(44, 2, 2).unwrap();
    let mut sess = Session::test_seeded(p, 321);
    for i in 0..2 {
        for j in 0..256 {
            sess.party_mut(i).key_mut_for_test().t0[0][j] = 4095;
        }
    }
    let msg = b"direct-attempt-ada";
    let ctx = b"";
    let ad = b"bound-ad";
    let mu = mu_of(44, sess.public_key(), msg, ctx).unwrap();

    // Calling Session::attempt directly must NEVER return an unverified ADA SignaturePackage.
    let mut caught = false;
    for _ in 0..16 {
        match sess.attempt(0b11, msg, ctx, &mu, Some(ad)) {
            Ok(Some(_)) => panic!("Session::attempt must never return an unverified ADA proof"),
            Ok(None) => continue,
            Err(e) => {
                assert_eq!(e.what, "verify_ad self-check failed before release");
                caught = true;
                break;
            }
        }
    }
    assert!(
        caught,
        "expected Session::attempt to reject corrupted ADA proof"
    );
}

#[cfg(feature = "test-utils")]
#[test]
fn retry_guard_caps_consecutive_round3_combine_failures_at_16() {
    use ml_dsa_pebble::core::retry_fsm::{
        MAX_CONSECUTIVE_COMBINE_FAILS, retry_guard_new, retry_record_combine_fail,
        retry_record_combine_ok,
    };

    // Pure FSM check: 15 failures succeed, 16th returns None, ok resets counter.
    let mut g = retry_guard_new();
    for step in 1..MAX_CONSECUTIVE_COMBINE_FAILS {
        g = retry_record_combine_fail(g).expect("below cap must succeed");
        assert_eq!(g.consecutive_combine_fails, step);
    }
    assert!(
        retry_record_combine_fail(g).is_none(),
        "16th failure must abort"
    );
    let reset = retry_record_combine_ok(g).expect("ok resets counter");
    assert_eq!(reset.consecutive_combine_fails, 0);

    // End-to-end check: party 1 sends small-norm (all-zero) Round-3 shares that pass
    // per-party norm checks yet always fail combine -> Session::sign aborts at 16, NOT 256!
    let p = ApprovedParams::pebble(44, 2, 2)
        .unwrap()
        .with_sessions(16)
        .unwrap();
    let mut sess = Session::test_seeded(p, 777);
    let kk = p.k_sessions();
    let l = p.l();
    sess.net.tamper_plaintext = Some(Box::new(move |info, data| {
        if info.phase == "sign"
            && info.round == 3
            && info.tag == "z"
            && info.from == 1
            && let Some(mut zs) = dec_z(data, kk, l)
        {
            for vec_p in zs.iter_mut().flatten() {
                for poly in vec_p.iter_mut() {
                    *poly = [0u32; 256];
                }
            }
            *data = enc_z(&zs);
        }
    }));

    let err = sess.sign(0b11, b"retry-cap-test", b"").unwrap_err();
    assert_eq!(
        err.what,
        "consecutive round-3 combine failures exceeded limit"
    );
    assert!(
        sess.last.attempts <= 24,
        "expected abort around 16 attempts, got {}",
        sess.last.attempts
    );
}

#[cfg(feature = "test-utils")]
#[test]
fn dkg_2_of_3_prevents_malicious_leader_framing_honest_member() {
    use ml_dsa_pebble::core::dkg_fsm::{
        ComplaintVerdict, dkg_member_blamed, dkg_resolve_subset_complaint,
    };
    use ml_dsa_pebble::hash::H;
    use ml_dsa_pebble::keygen::dkg;
    use ml_dsa_pebble::msg::enc_vec;
    use ml_dsa_pebble::net::Net;
    use ml_dsa_pebble::rng::ZeroizingRng;
    use std::cell::RefCell;

    // Pure complaint resolution invariant: honest member is never blamed.
    let v = dkg_resolve_subset_complaint(true, false, true);
    assert!(v == ComplaintVerdict::BlameLeader);
    assert!(!dkg_member_blamed(v));
    assert!(dkg_resolve_subset_complaint(false, false, true) == ComplaintVerdict::InvalidComplaint);

    let p = ApprovedParams::pebble(44, 2, 3).unwrap();
    let dkg_sid = [42u8; 32];
    let k = p.k();

    // Case A: Malicious leader 0 of subset I = {0, 1} (mask 0b011) commits to a forged t_I'
    // in Round 4 AND reveals that exact forged t_I' in Round 5, attempting to frame honest member 1.
    let rho_seeds = RefCell::new([[0u8; 32]; 3]);
    let t_cmt_count = RefCell::new(0usize);
    let t_rev_count = RefCell::new(0usize);
    let mut net = Net::from_seed(3, &[21u8; 32]);
    net.tamper_plaintext = Some(Box::new(move |info, data| {
        if info.tag == "dkg-rho-rev" && data.len() == 32 {
            rho_seeds.borrow_mut()[info.from].copy_from_slice(data);
        } else if info.tag == "dkg-t-cmt" && info.from == 0 {
            // Party 0 sends t_cmt for subset 0b011 first (2 receivers: 1 and 2).
            let mut cnt = t_cmt_count.borrow_mut();
            let idx = *cnt;
            *cnt += 1;
            if idx < 2 {
                let seeds = rho_seeds.borrow();
                let mut h = H::new(b"pebble/dkg-rho/v2")
                    .field(&dkg_sid)
                    .u64(44)
                    .u64(3)
                    .u64(2)
                    .u64(0b111);
                for s in seeds.iter() {
                    h = h.field(s);
                }
                let rho: [u8; 32] = h.out();
                let fake_t = vec![[0u32; 256]; k];
                let fake_cmt = h_dkg_bound(
                    b"t-cmt",
                    &dkg_sid,
                    44,
                    3,
                    2,
                    0b111,
                    &rho,
                    0b011,
                    0,
                    &enc_vec(&fake_t),
                );
                *data = fake_cmt.to_vec();
            }
        } else if info.tag == "dkg-t-rev" && info.from == 0 {
            let mut cnt = t_rev_count.borrow_mut();
            let idx = *cnt;
            *cnt += 1;
            if idx < 2 {
                let fake_t = vec![[0u32; 256]; k];
                *data = enc_vec(&fake_t);
            }
        }
    }));
    let mut rngs = vec![
        ZeroizingRng::from_u64(11),
        ZeroizingRng::from_u64(22),
        ZeroizingRng::from_u64(33),
    ];
    let err = match dkg(&p, &dkg_sid, &mut net, &mut rngs) {
        Ok(_) => panic!("malicious leader forged t_I must abort"),
        Err(e) => e,
    };
    assert_eq!(
        err.by, 0,
        "must blame malicious leader 0, never honest member 1"
    );
    assert_eq!(
        err.what,
        "subset leader t_I inconsistent with committed seeds"
    );

    // Case B: Malicious leader 0 tampers Round-5 reveal without matching own commitment.
    let mut net2 = Net::from_seed(3, &[22u8; 32]);
    net2.tamper_plaintext = Some(Box::new(|info, data| {
        if info.tag == "dkg-t-rev" && info.from == 0 && info.to == 2 {
            data[0] ^= 0x01;
        }
    }));
    let mut rngs2 = vec![
        ZeroizingRng::from_u64(44),
        ZeroizingRng::from_u64(55),
        ZeroizingRng::from_u64(66),
    ];
    let err2 = match dkg(&p, &dkg_sid, &mut net2, &mut rngs2) {
        Ok(_) => panic!("tampered t_I reveal must abort"),
        Err(e) => e,
    };
    assert_eq!(
        err2.by, 0,
        "must blame leader 0 for bad own opening, never member 1"
    );
    assert_eq!(err2.what, "t_I does not open own commitment");

    // Case C: Round-3 subset seed commitment equivocation caught by subset echo.
    let mut net3 = Net::from_seed(3, &[23u8; 32]);
    net3.tamper_plaintext = Some(Box::new(|info, data| {
        if info.tag == "dkg-sub-seed-cmt" && info.from == 0 && info.to == 2 {
            data[0] ^= 0x01;
        }
    }));
    let mut rngs3 = vec![
        ZeroizingRng::from_u64(77),
        ZeroizingRng::from_u64(88),
        ZeroizingRng::from_u64(99),
    ];
    let err3 = match dkg(&p, &dkg_sid, &mut net3, &mut rngs3) {
        Ok(_) => panic!("subset seed commitment equivocation must abort"),
        Err(e) => e,
    };
    assert_eq!(err3.what, "DKG subset seed commitment echo mismatch");
}

#[test]
fn constant_time_power2round_and_decompose_exact_over_full_zq() {
    use ml_dsa_pebble::fips204::{decompose, power2round};

    let ref_power2round = |r: u32| -> (u32, u32) {
        let r_mod = r % Q;
        let r0_raw = (r_mod & 8191) as i32;
        let r0 = if r0_raw > 4096 { r0_raw - 8192 } else { r0_raw };
        let r1 = ((r_mod as i32 - r0) >> 13) as u32;
        (r1, r0.rem_euclid(Q as i32) as u32)
    };
    let ref_decompose = |r: u32, two_gamma2: u32| -> (u32, i32) {
        let r_plus = (r % Q) as i64;
        let a = two_gamma2 as i64;
        let half_a = a / 2;
        let mut r0 = r_plus % a;
        if r0 > half_a {
            r0 -= a;
        }
        if r_plus - r0 == (Q - 1) as i64 {
            (0, (r0 - 1) as i32)
        } else {
            (((r_plus - r0) / a) as u32, r0 as i32)
        }
    };

    for r in 0..Q {
        assert_eq!(power2round(r), ref_power2round(r), "power2round({r})");
        assert_eq!(
            decompose(r, 190_464),
            ref_decompose(r, 190_464),
            "decompose({r}, 190464)"
        );
        assert_eq!(
            decompose(r, 523_776),
            ref_decompose(r, 523_776),
            "decompose({r}, 523776)"
        );
    }
    // Also spot-check the generic constant-time Barrett fallback for non-standard public two_gamma2.
    for r in [0u32, 1, 47_616, 47_617, 95_232, Q / 2, Q - 2, Q - 1, Q + 17] {
        assert_eq!(decompose(r, 95_232), ref_decompose(r, 95_232));
    }
}

#[test]
fn tcp_noise_channel_loopback_multi_party_signing_and_pinning() {
    use ml_dsa_pebble::channel::TcpNoiseChannel;
    use ml_dsa_pebble::combine::combine;
    use ml_dsa_pebble::keygen::dealer;
    use ml_dsa_pebble::msg::{PartialSignature, Round1Commitment, Round2Opening};
    use ml_dsa_pebble::party::{Party, SignRequest};
    use ml_dsa_pebble::rng::ZeroizingRng;
    use std::net::{TcpListener, TcpStream};

    let p = ApprovedParams::pebble(44, 2, 2).unwrap();
    let mut dealer_rng = ZeroizingRng::from_os_rng().unwrap();
    let (pk, mut keys) = dealer(&p, &mut dealer_rng);
    let k1 = keys.pop().unwrap();
    let k0 = keys.pop().unwrap();

    let (priv0, pub0) = TcpNoiseChannel::generate_static_keypair().unwrap();
    let (priv1, pub1) = TcpNoiseChannel::generate_static_keypair().unwrap();

    // 1. Wrong expected remote static key must be rejected during TCP Noise handshake.
    let listener_bad = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr_bad = listener_bad.local_addr().unwrap();
    let priv1_bad = priv1.clone();
    let h_bad = std::thread::spawn(move || {
        let (stream, _) = listener_bad.accept().unwrap();
        let wrong_key = [0xEEu8; 32];
        TcpNoiseChannel::handshake_responder(stream, &priv1_bad, Some(&wrong_key))
    });
    let stream_bad = TcpStream::connect(addr_bad).unwrap();
    let init_bad = TcpNoiseChannel::handshake_initiator(stream_bad, &priv0, Some(&pub1));
    assert!(init_bad.is_ok());
    assert!(matches!(
        h_bad.join().unwrap(),
        Err(ChannelError::AuthenticationFailed)
    ));

    // 2. Full 2-of-2 multi-party signing across separate OS threads over loopback TcpNoiseChannel.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let msg = b"multi-host loopback tcp noise signing";
    let ctx = b"tcp-ctx";
    let mu = ml_dsa_pebble::combine::mu_of(44, &pk, msg, ctx).unwrap();
    let (paths, guards) = make_guards(2, 128, "tcp-noise");
    let g0 = Arc::clone(&guards[0]);
    let g1 = Arc::clone(&guards[1]);

    let responder_thread = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut chan = TcpNoiseChannel::handshake_responder(stream, &priv1, Some(&pub0)).unwrap();
        assert_eq!(chan.remote_static(), &pub0);
        let mut party1 = Party::new(p, k1, ZeroizingRng::from_os_rng().unwrap(), Some(g1), true);
        let (k, l, kk) = (p.k(), p.l(), p.k_sessions());

        for attempt_idx in 0u64..64 {
            let mut attempt = [0u8; 32];
            attempt[..8].copy_from_slice(&attempt_idx.to_le_bytes());
            let req = SignRequest {
                act: 0b11,
                mu,
                attempt,
                ad: None,
            };
            let (s1, c1) = party1.start_signing(req).unwrap();
            let m_r1_rx = ChannelMeta {
                phase: "sign",
                round: 1,
                from: 0,
                to: 1,
                tag: "cmt",
            };
            let m_r1_tx = ChannelMeta {
                phase: "sign",
                round: 1,
                from: 1,
                to: 0,
                tag: "cmt",
            };
            let c0_bytes = chan.recv(&m_r1_rx).unwrap();
            chan.send(&m_r1_tx, &c1.to_bytes()).unwrap();
            let c0 = Round1Commitment::from_bytes(&c0_bytes, kk).unwrap();

            let (s2, w1) = s1.open_round2(&[c0, c1]).unwrap();
            let m_r2_rx = ChannelMeta {
                phase: "sign",
                round: 2,
                from: 0,
                to: 1,
                tag: "w",
            };
            let m_r2_tx = ChannelMeta {
                phase: "sign",
                round: 2,
                from: 1,
                to: 0,
                tag: "w",
            };
            let w0_bytes = chan.recv(&m_r2_rx).unwrap();
            chan.send(&m_r2_tx, &w1.to_bytes()).unwrap();
            let w0 = Round2Opening::from_bytes(&w0_bytes, kk, k).unwrap();

            let (z1, _) = s2.sign_round3(&mut party1, &[w0, w1]).unwrap();
            let m_r3_tx = ChannelMeta {
                phase: "sign",
                round: 3,
                from: 1,
                to: 0,
                tag: "z",
            };
            chan.send(&m_r3_tx, &z1.to_bytes()).unwrap();

            let m_done = ChannelMeta {
                phase: "sign",
                round: 4,
                from: 0,
                to: 1,
                tag: "done",
            };
            let done_flag = chan.recv(&m_done).unwrap();
            let _ = l;
            if done_flag == [1u8] {
                return;
            }
        }
        panic!("responder did not complete signing within 64 attempts");
    });

    let stream = TcpStream::connect(addr).unwrap();
    let mut chan = TcpNoiseChannel::handshake_initiator(stream, &priv0, Some(&pub1)).unwrap();
    assert_eq!(chan.remote_static(), &pub1);
    let mut party0 = Party::new(p, k0, ZeroizingRng::from_os_rng().unwrap(), Some(g0), true);
    let (k, l, kk) = (p.k(), p.l(), p.k_sessions());
    let mut final_sig = None;

    for attempt_idx in 0u64..64 {
        let mut attempt = [0u8; 32];
        attempt[..8].copy_from_slice(&attempt_idx.to_le_bytes());
        let req = SignRequest {
            act: 0b11,
            mu,
            attempt,
            ad: None,
        };
        let (s1, c0) = party0.start_signing(req).unwrap();
        let m_r1_tx = ChannelMeta {
            phase: "sign",
            round: 1,
            from: 0,
            to: 1,
            tag: "cmt",
        };
        let m_r1_rx = ChannelMeta {
            phase: "sign",
            round: 1,
            from: 1,
            to: 0,
            tag: "cmt",
        };
        chan.send(&m_r1_tx, &c0.to_bytes()).unwrap();
        let c1_bytes = chan.recv(&m_r1_rx).unwrap();
        let c1 = Round1Commitment::from_bytes(&c1_bytes, kk).unwrap();

        let (s2, w0) = s1.open_round2(&[c0, c1]).unwrap();
        let m_r2_tx = ChannelMeta {
            phase: "sign",
            round: 2,
            from: 0,
            to: 1,
            tag: "w",
        };
        let m_r2_rx = ChannelMeta {
            phase: "sign",
            round: 2,
            from: 1,
            to: 0,
            tag: "w",
        };
        chan.send(&m_r2_tx, &w0.to_bytes()).unwrap();
        let w1_bytes = chan.recv(&m_r2_rx).unwrap();
        let w1 = Round2Opening::from_bytes(&w1_bytes, kk, k).unwrap();

        let (z0, views) = s2.sign_round3(&mut party0, &[w0, w1]).unwrap();
        let m_r3_rx = ChannelMeta {
            phase: "sign",
            round: 3,
            from: 1,
            to: 0,
            tag: "z",
        };
        let z1_bytes = chan.recv(&m_r3_rx).unwrap();
        let z1 = PartialSignature::from_bytes(&z1_bytes, kk, l).unwrap();

        for kappa in 0..kk {
            if let (Some(a), Some(b)) = (&z0.shares[kappa], &z1.shares[kappa])
                && let Some(sig) = combine(
                    &p,
                    &pk,
                    msg,
                    ctx,
                    &views[kappa].ctilde,
                    &views[kappa].w,
                    &[a.clone(), b.clone()],
                )
            {
                final_sig = Some(sig);
                break;
            }
        }
        let m_done = ChannelMeta {
            phase: "sign",
            round: 4,
            from: 0,
            to: 1,
            tag: "done",
        };
        if final_sig.is_some() {
            chan.send(&m_done, &[1u8]).unwrap();
            break;
        } else {
            chan.send(&m_done, &[0u8]).unwrap();
        }
    }

    responder_thread.join().unwrap();
    let sig = final_sig.expect("TCP Noise 2-of-2 signing must produce a signature");
    assert!(verify_fips204(44, &pk, msg, ctx, &sig));
    cleanup_dirs(&paths);
}

#[test]
fn keyshare_save_and_load_encrypted_roundtrip_and_tamper_rejection() {
    use ml_dsa_pebble::keygen::{KeyShare, dealer};
    use ml_dsa_pebble::rng::ZeroizingRng;

    let p = ApprovedParams::pebble(44, 2, 3).unwrap();
    let mut rng = ZeroizingRng::from_os_rng().unwrap();
    let (_pk, keys) = dealer(&p, &mut rng);

    let dir = fresh_temp_dir("keyshare-aead");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("party0.ks");
    let key = [0x42u8; 32];
    let wrong_key = [0x43u8; 32];

    keys[0].save_encrypted(&path, &key).unwrap();

    // Verify file mode is strictly 0o600.
    let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
    assert_eq!(
        mode, 0o600,
        "encrypted keyshare must have 0o600 permissions"
    );

    // Roundtrip succeeds and matches every field.
    let loaded = KeyShare::load_encrypted(&path, &key).unwrap();
    assert_eq!(loaded.i, keys[0].i);
    assert_eq!(loaded.rho, keys[0].rho);
    assert_eq!(loaded.pk, keys[0].pk);
    assert_eq!(loaded.tr, keys[0].tr);
    assert_eq!(loaded.t0, keys[0].t0);
    #[cfg(feature = "test-utils")]
    assert_eq!(loaded.shares(), keys[0].shares());

    // Wrong wrapping key rejected.
    assert!(KeyShare::load_encrypted(&path, &wrong_key).is_err());

    // Tampered ciphertext byte rejected.
    let mut bytes = std::fs::read(&path).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0x01;
    let bad_ct = dir.join("bad_ct.ks");
    std::fs::write(&bad_ct, &bytes).unwrap();
    assert!(KeyShare::load_encrypted(&bad_ct, &key).is_err());

    // Tampered header/nonce byte rejected (AAD + KDF binding).
    bytes[last] ^= 0x01;
    bytes[15] ^= 0x80;
    let bad_hdr = dir.join("bad_hdr.ks");
    std::fs::write(&bad_hdr, &bytes).unwrap();
    assert!(KeyShare::load_encrypted(&bad_hdr, &key).is_err());

    // Truncated file rejected.
    let trunc = dir.join("trunc.ks");
    std::fs::write(&trunc, &bytes[..16]).unwrap();
    assert!(KeyShare::load_encrypted(&trunc, &key).is_err());

    let _ = std::fs::remove_dir_all(&dir);
}
