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
