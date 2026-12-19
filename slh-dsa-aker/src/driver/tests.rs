#[cfg(test)]
mod tests {
    use crate::driver::dealer::Dealer;
    use crate::driver::gf_fast;
    use crate::driver::harness::run_pair;
    use crate::driver::modes::{
        allocate_prefix, prepare_prefix_with_pv, sign_hybrid_ots, sign_prefix_cached,
        sign_prefix_ots, sign_standard, test_prepare_prefix_clear, PrefixRecord, Usage,
    };
    use crate::driver::net::{
        encrypted_chan_pair, raw_chan_pair, Abort, ByteTransport, EncryptedChannel, Net,
    };
    use crate::driver::party::Party;
    use crate::driver::prg::os_entropy;
    use crate::driver::rollback::{FileRollbackGuard, RollbackGuard};
    use crate::driver::slhmpc::{mpc_thash, open_bytes, test_keygen, test_keygen_fast};
    use signature::Verifier;
    use slh_dsa::{Shake128f, Signature, VerifyingKey};
    use slh_dsa_aker_core::gf::gf_inner;
    use slh_dsa_aker_core::key_state::MAX_MAC_ABORTS;
    use slh_dsa_aker_core::params::{SHAKE_128F, SHAKE_128S};
    use slh_dsa_aker_core::randomizer::{candidate, joint_seed_len};
    use std::sync::{Arc, Mutex};

    fn verify_with_slh_dsa_128f(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) {
        let vk = VerifyingKey::<Shake128f>::try_from(pk).expect("valid slh-dsa VerifyingKey");
        let parsed_sig = Signature::<Shake128f>::try_from(sig).expect("valid slh-dsa Signature");
        vk.try_verify_with_context(msg, ctx, &parsed_sig)
            .expect("slh-dsa VerifyingKey must verify Aker signature");
        if ctx.is_empty() {
            vk.verify(msg, &parsed_sig)
                .expect("slh-dsa Verifier::verify must verify empty-ctx Aker signature");
        }
    }

    #[test]
    fn gf_fast_matches_verified_core_gf_inner() {
        let coef = [0x0123_4567_89ab_cdefu64, 0xfedc_ba98_7654_3210, 0x8000_0000_0000_0001];
        let tag = [0x1111_2222_3333_4444u64, 0xffff_ffff_ffff_ffff, 0x1b];
        assert_eq!(gf_fast::inner(&coef, &tag), gf_inner(&coef, &tag));
    }

    /// Full MPC keygen + MPC prefix preparation (reserve=true) + Prefix OTS signing,
    /// verified directly by tempoxyz/signatures's live slh_dsa::VerifyingKey<Shake128f>.
    #[test]
    fn interop_mpc_keygen_and_prefix_ots_with_slh_dsa() {
        let msg = b"tempo-aker-prefix-ots-interop";
        let ctx = b"tempo-ctx-ots";
        let ((pk0, sig0), (pk1, sig1)) = run_pair(
            |p| {
                let k = test_keygen(p, SHAKE_128F).unwrap();
                let mut pre = prepare_prefix_with_pv(p, &k, 1, 1, 0, true).unwrap();
                let s = sign_prefix_ots(p, &k, &mut pre, msg, ctx).unwrap();
                (k.pk(), s)
            },
            |p| {
                let k = test_keygen(p, SHAKE_128F).unwrap();
                let mut pre = prepare_prefix_with_pv(p, &k, 1, 1, 0, true).unwrap();
                let s = sign_prefix_ots(p, &k, &mut pre, msg, ctx).unwrap();
                (k.pk(), s)
            },
        );
        assert_eq!(pk0, pk1);
        assert_eq!(sig0, sig1);
        verify_with_slh_dsa_128f(&pk0, msg, ctx, &sig0);
    }

    /// Hybrid OTS signing (empty and non-empty context) verified by live slh_dsa::VerifyingKey.
    #[test]
    fn interop_hybrid_ots_with_slh_dsa() {
        let msg = b"tempo-aker-hybrid-ots-interop";
        let ctx = b"tempo-ctx-hybrid";
        let ((pk0, sig0, sig_empty0), (pk1, sig1, sig_empty1)) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let s1 = sign_hybrid_ots(p, &k, &mut pre, msg, ctx).unwrap();
                let s2 = sign_hybrid_ots(p, &k, &mut pre, msg, b"").unwrap();
                (k.pk(), s1, s2)
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let s1 = sign_hybrid_ots(p, &k, &mut pre, msg, ctx).unwrap();
                let s2 = sign_hybrid_ots(p, &k, &mut pre, msg, b"").unwrap();
                (k.pk(), s1, s2)
            },
        );
        assert_eq!(pk0, pk1);
        assert_eq!(sig0, sig1);
        assert_eq!(sig_empty0, sig_empty1);
        verify_with_slh_dsa_128f(&pk0, msg, ctx, &sig0);
        verify_with_slh_dsa_128f(&pk0, msg, b"", &sig_empty0);
    }

    /// Context strings > 255 bytes are rejected before any signing work (FIPS 205 Alg. 22).
    #[test]
    fn rejects_context_over_255_bytes() {
        let msg = b"tempo-aker-standard-fips205";
        let opt_rand = [0x42u8; 16];
        let (r0, r1) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                sign_standard(p, &k, msg, &[0u8; 256], &opt_rand)
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                sign_standard(p, &k, msg, &[0u8; 256], &opt_rand)
            },
        );
        assert_eq!(r0, Err(Abort("context exceeds 255 bytes")));
        assert_eq!(r1, Err(Abort("context exceeds 255 bytes")));
    }

    /// Full 22-layer standard two-party signing verified by live slh_dsa::VerifyingKey (slow tier).
    #[test]
    #[ignore = "slow full 22-layer 2PC SHAKE-128f sweep; run with cargo test --release -- --ignored"]
    fn interop_standard_mode_with_slh_dsa() {
        let msg = b"tempo-aker-standard-fips205";
        let ctx = b"tempo-ctx-std";
        let opt_rand = [0x42u8; 16];
        let ((pk0, sig0), (pk1, sig1)) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let s = sign_standard(p, &k, msg, ctx, &opt_rand).unwrap();
                (k.pk(), s)
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let s = sign_standard(p, &k, msg, ctx, &opt_rand).unwrap();
                (k.pk(), s)
            },
        );
        assert_eq!(pk0, pk1);
        assert_eq!(sig0, sig1);
        verify_with_slh_dsa_128f(&pk0, msg, ctx, &sig0);
    }

    /// Prefix-cached two-party signing verified by live slh_dsa::VerifyingKey (slow tier).
    #[test]
    #[ignore = "slow 19-layer 2PC SHAKE-128f sweep; run with cargo test --release -- --ignored"]
    fn interop_prefix_cached_mode_with_slh_dsa() {
        let msg = b"tempo-aker-prefix-cached";
        let ctx = b"tempo-ctx-cached";
        let ((pk0, sig0), (pk1, sig1)) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                // L=1, C=2 caches 2 layers below the prefix
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 2, 0).unwrap();
                let s = sign_prefix_cached(p, &k, &mut pre, msg, ctx).unwrap();
                (k.pk(), s)
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 2, 0).unwrap();
                let s = sign_prefix_cached(p, &k, &mut pre, msg, ctx).unwrap();
                (k.pk(), s)
            },
        );
        assert_eq!(pk0, pk1);
        assert_eq!(sig0, sig1);
        verify_with_slh_dsa_128f(&pk0, msg, ctx, &sig0);
    }

    struct RecordingNet<N: Net> {
        inner: N,
        sent_lens: Arc<Mutex<Vec<usize>>>,
    }

    impl<N: Net> Net for RecordingNet<N> {
        fn send(&mut self, msg: Vec<u64>) -> Result<(), Abort> {
            self.sent_lens.lock().unwrap().push(msg.len());
            self.inner.send(msg)
        }
        fn recv(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
            self.inner.recv(max_words)
        }
    }

    /// Tampered Round-0 Beaver share aborts BEFORE honest party sends digest shares in open_auth.
    #[test]
    fn tampered_round0_aborts_before_sending_digest_shares() {
        let dealer = Arc::new(Dealer::fresh());
        let sk = os_entropy();
        let (c0, c1) = encrypted_chan_pair(&sk).unwrap();
        let sent_lens = Arc::new(Mutex::new(Vec::<usize>::new()));
        let rec0 = RecordingNet { inner: c0, sent_lens: sent_lens.clone() };
        let mut p0 = Party::new(0, Box::new(rec0), dealer.clone(), os_entropy());
        let mut p1 = Party::new(1, Box::new(c1), dealer, os_entropy());

        let (r0, r1) = std::thread::scope(|s| {
            let h0 = s.spawn(move || {
                let x = p0.joint_random(2).unwrap();
                let pk_seed = [0x11u8; 16];
                let ad = [0x22u8; 32];
                let out = mpc_thash(&mut p0, &pk_seed, &[(ad, &x)]).unwrap();
                assert!(p0.has_pending_macs());
                let before_open = p0.stats.messages;
                let res = open_bytes(&mut p0, &out);
                (res, before_open)
            });
            let h1 = s.spawn(move || {
                let x = p1.joint_random(2).unwrap();
                let pk_seed = [0x11u8; 16];
                let ad = [0x22u8; 32];
                p1.cheat_round0_once = true;
                let out = mpc_thash(&mut p1, &pk_seed, &[(ad, &x)]).unwrap();
                open_bytes(&mut p1, &out)
            });
            (h0.join().unwrap(), h1.join().unwrap())
        });

        let (res0, before_open) = r0;
        assert_eq!(res0, Err(Abort("MAC check failed")));
        assert_eq!(r1, Err(Abort("MAC check failed")));

        let lens = sent_lens.lock().unwrap();
        let open_auth_msgs = &lens[before_open as usize..];
        assert_eq!(
            open_auth_msgs,
            &[3usize, 1usize],
            "MAC-before-open violated: honest party sent output shares before MAC check flush! sent={open_auth_msgs:?}"
        );
    }

    /// Key retires permanently after MAX_MAC_ABORTS (8).
    #[test]
    fn key_retires_after_max_mac_aborts() {
        let msg = b"mac-abort-retirement-test";
        let opt_rand = [0x77u8; 16];
        let (k0, _k1) = run_pair(
            |p| test_keygen_fast(p, SHAKE_128F).unwrap(),
            |p| test_keygen_fast(p, SHAKE_128F).unwrap(),
        );
        for _ in 1..MAX_MAC_ABORTS {
            assert!(k0.state.record_mac_abort().is_ok());
            assert!(!k0.is_retired());
        }
        assert_eq!(
            k0.state.record_mac_abort(),
            Err(Abort("key retired after repeated MAC check failures"))
        );
        assert!(k0.is_retired());

        let dealer = Arc::new(Dealer::fresh());
        let sk = os_entropy();
        let (c0, _c1) = encrypted_chan_pair(&sk).unwrap();
        let mut p0 = Party::new(0, Box::new(c0), dealer, os_entropy());
        let res = sign_standard(&mut p0, &k0, msg, b"", &opt_rand);
        assert_eq!(res, Err(Abort("key retired after repeated MAC check failures")));
        assert_eq!(p0.stats.messages, 0);
    }

    /// Joint randomizer seed is always 32 bytes on 128f/s and binds PK.seed.
    #[test]
    fn joint_seed_is_always_32_bytes_on_128f_and_128s() {
        assert_eq!(SHAKE_128F.n, 16);
        assert_eq!(SHAKE_128S.n, 16);
        assert_eq!(joint_seed_len(), 32);

        let r_a = candidate(SHAKE_128F.n, &[0xaa; 16], &[0x55; 32], 7);
        let r_b = candidate(SHAKE_128F.n, &[0xbb; 16], &[0x55; 32], 7);
        assert_ne!(r_a, r_b);

        let (seed_len0, seed_len1) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let (_r, _trials, slen) =
                    crate::driver::modes::agree_randomizer(p, &k, &mut pre, b"m", Usage::Fors)
                        .unwrap();
                slen
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let (_r, _trials, slen) =
                    crate::driver::modes::agree_randomizer(p, &k, &mut pre, b"m", Usage::Fors)
                        .unwrap();
                slen
            },
        );
        assert_eq!(seed_len0, 32);
        assert_eq!(seed_len1, 32);
    }

    struct BitFlipMitm<T: ByteTransport> {
        inner: T,
        flip_next_recv: bool,
    }

    impl<T: ByteTransport> ByteTransport for BitFlipMitm<T> {
        fn send_bytes(&mut self, frame: Vec<u8>) -> Result<(), Abort> {
            self.inner.send_bytes(frame)
        }
        fn recv_bytes(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
            let mut frame = self.inner.recv_bytes(max_bytes)?;
            if self.flip_next_recv && !frame.is_empty() {
                let last = frame.len() - 1;
                frame[last] ^= 0x01;
                self.flip_next_recv = false;
            }
            Ok(frame)
        }
    }

    /// Tampered ciphertext bit-flip on encrypted transport aborts immediately.
    #[test]
    fn tampered_bit_flip_on_encrypted_channel_aborts_immediately() {
        let sk = os_entropy();
        let (c0, c1) = raw_chan_pair();
        let mitm1 = BitFlipMitm { inner: c1, flip_next_recv: true };
        let mut e0 = EncryptedChannel::new(c0, &sk, 0).unwrap();
        let mut e1 = EncryptedChannel::new(mitm1, &sk, 1).unwrap();

        e0.send(vec![0xdead_beef, 0xcafe_babe]).unwrap();
        assert_eq!(e1.recv(16), Err(Abort("transport authentication failed")));
    }

    /// Peer prefix skip exceeding MAX_PREFIX_SKIP (1024) is rejected.
    #[test]
    fn unbounded_prefix_jump_rejected() {
        let dir = std::env::temp_dir().join(format!("aker-prefix-skip-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let p0_path = dir.join("rec.p0");
        let rec0 = PrefixRecord::create(&p0_path, 5).unwrap();

        let (r0, _) = run_pair(
            |p| allocate_prefix(p, &rec0, 5, &SHAKE_128F),
            |p| {
                let _ = p.recv_plain(2).unwrap();
                p.send_plain(vec![0, 1025]).unwrap();
            },
        );
        assert_eq!(r0, Err(Abort("peer prefix skip exceeds bound")));
        assert_eq!(rec0.load().unwrap(), (5, 0));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// OTS modes reject c == 0 without pinning mode/layout or bricking the key
    /// (subsequent valid Hybrid OTS signing with c == 1 succeeds).
    #[test]
    fn ots_c_zero_does_not_brick_key() {
        let msg = b"ots-c-zero-recovery-msg";
        let ((pk0, sig0), (pk1, sig1)) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre_bad = test_prepare_prefix_clear(p, &k, 1, 0, 0).unwrap();
                assert_eq!(
                    sign_hybrid_ots(p, &k, &mut pre_bad, msg, b""),
                    Err(Abort("one-time subtrees require at least one cached layer (c > 0)"))
                );
                assert_eq!(
                    sign_prefix_ots(p, &k, &mut pre_bad, msg, b""),
                    Err(Abort("one-time subtrees require at least one cached layer (c > 0)"))
                );
                // Key is NOT bricked: layout and mode were NOT pinned by c == 0!
                // A valid c == 1 Hybrid OTS signature on the exact same key succeeds.
                let mut pre_ok = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let s = sign_hybrid_ots(p, &k, &mut pre_ok, msg, b"").unwrap();
                (k.pk(), s)
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre_bad = test_prepare_prefix_clear(p, &k, 1, 0, 0).unwrap();
                assert_eq!(
                    sign_hybrid_ots(p, &k, &mut pre_bad, msg, b""),
                    Err(Abort("one-time subtrees require at least one cached layer (c > 0)"))
                );
                assert_eq!(
                    sign_prefix_ots(p, &k, &mut pre_bad, msg, b""),
                    Err(Abort("one-time subtrees require at least one cached layer (c > 0)"))
                );
                let mut pre_ok = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let s = sign_hybrid_ots(p, &k, &mut pre_ok, msg, b"").unwrap();
                (k.pk(), s)
            },
        );
        assert_eq!(pk0, pk1);
        assert_eq!(sig0, sig1);
        verify_with_slh_dsa_128f(&pk0, msg, b"", &sig0);
    }

    /// Dotted record paths do not collide on .lock or temporary files.
    #[test]
    fn safe_lock_and_tmp_naming() {
        let dir = std::env::temp_dir().join(format!("aker-lock-naming-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let _r1 = PrefixRecord::create(dir.join("key.v1"), 1).unwrap();
        let _r2 = PrefixRecord::create(dir.join("key.v2"), 1).unwrap();
        assert!(dir.join("key.v1.lock").exists());
        assert!(dir.join("key.v2.lock").exists());

        let guard = FileRollbackGuard::open(&dir).unwrap();
        guard.enroll([1u8; 32]).unwrap();
        guard.advance([1u8; 32], 0).unwrap();
        assert_eq!(
            guard.advance([1u8; 32], 0),
            Err(Abort("key state rollback detected"))
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
