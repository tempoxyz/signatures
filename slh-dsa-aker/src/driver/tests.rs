#[cfg(test)]
#[allow(clippy::module_inception)]
mod tests {
    use crate::driver::dealer::Dealer;
    use crate::driver::gf_fast;
    use crate::driver::harness::run_pair;
    use crate::driver::modes::{
        allocate_prefix, prepare_prefix_with_pv, sign_hybrid_ots, sign_prefix_cached,
        sign_prefix_ots, sign_standard, test_prepare_prefix_clear, PrefixRecord, Usage,
    };
    use crate::driver::net::{
        encrypted_chan_pair, handshake_pair, raw_chan_pair, Abort, ByteTransport, EncryptedChannel,
        EncryptedTcp, Net, StaticKeypair,
    };
    use crate::driver::party::{take_lanes, Party};
    use crate::driver::prg::os_entropy;
    use crate::driver::rollback::{AdvanceError, FileRollbackGuard, RollbackGuard};
    use crate::driver::slhmpc::{open_bytes, test_keygen, test_keygen_fast, tweak_state};
    use crate::driver::state::GuardedKeyState;
    use signature::Verifier;
    use slh_dsa::{Shake128f, Signature, VerifyingKey};
    use slh_dsa_aker_core::gf::gf_inner;
    use slh_dsa_aker_core::key_state::{SigningMode, MAX_MAC_ABORTS};
    use slh_dsa_aker_core::params::{SHAKE_128F, SHAKE_128S};
    use slh_dsa_aker_core::randomizer::{candidate, joint_seed_len};
    use std::net::{TcpListener, TcpStream};
    use std::sync::atomic::{AtomicBool, Ordering};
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
        let coef = [
            0x0123_4567_89ab_cdefu64,
            0xfedc_ba98_7654_3210,
            0x8000_0000_0000_0001,
        ];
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
                sign_standard(p, &k, msg, &[0u8; 256], Some(&opt_rand))
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                sign_standard(p, &k, msg, &[0u8; 256], Some(&opt_rand))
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
                let s = sign_standard(p, &k, msg, ctx, Some(&opt_rand)).unwrap();
                (k.pk(), s)
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let s = sign_standard(p, &k, msg, ctx, Some(&opt_rand)).unwrap();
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
        fn exchange(&mut self, out: Vec<u64>, max_in: usize) -> Result<Vec<u64>, Abort> {
            self.sent_lens.lock().unwrap().push(out.len());
            self.inner.exchange(out, max_in)
        }
    }

    /// Typestate Party<Clean> -> Party<MacPending> -> verify_macs -> Party<Clean>
    /// succeeds on honest execution and allows opening shares only after verification.
    #[test]
    fn typestate_keccak_rounds_then_verify_macs_then_open() {
        let (d0, d1) = Dealer::fresh().split();
        let (c0, c1) = encrypted_chan_pair().unwrap();
        let mut p0 = Party::new(Box::new(c0), d0, os_entropy());
        let mut p1 = Party::new(Box::new(c1), d1, os_entropy());

        let (o0, o1) = std::thread::scope(|s| {
            let h0 = s.spawn(move || {
                let x = p0.joint_random(2).unwrap();
                let st = tweak_state(&p0, &[0x11u8; 16], &[0x22u8; 32], &x);
                let (states, pending) = p0.keccak_rounds(vec![st]).unwrap();
                let mut clean = pending.verify_macs().unwrap();
                assert!(!clean.has_pending_macs());
                let out = vec![take_lanes(&states[0], 2)];
                open_bytes(&mut clean, &out).unwrap()
            });
            let h1 = s.spawn(move || {
                let x = p1.joint_random(2).unwrap();
                let st = tweak_state(&p1, &[0x11u8; 16], &[0x22u8; 32], &x);
                let (states, pending) = p1.keccak_rounds(vec![st]).unwrap();
                let mut clean = pending.verify_macs().unwrap();
                assert!(!clean.has_pending_macs());
                let out = vec![take_lanes(&states[0], 2)];
                open_bytes(&mut clean, &out).unwrap()
            });
            (h0.join().unwrap(), h1.join().unwrap())
        });
        assert_eq!(o0, o1);
        assert_eq!(o0[0].len(), 16);
    }

    /// Tampered Round-0 Beaver share aborts in Party<MacPending>::verify_macs BEFORE
    /// any digest shares can ever be transmitted (typestate + verified FSM).
    #[test]
    fn tampered_round0_aborts_before_sending_digest_shares() {
        let (d0, d1) = Dealer::fresh().split();
        let (c0, c1) = encrypted_chan_pair().unwrap();
        let sent_lens = Arc::new(Mutex::new(Vec::<usize>::new()));
        let rec0 = RecordingNet {
            inner: c0,
            sent_lens: sent_lens.clone(),
        };
        let mut p0 = Party::new(Box::new(rec0), d0, os_entropy());
        let mut p1 = Party::new(Box::new(c1), d1, os_entropy());

        let sent_lens0 = sent_lens.clone();
        let (r0, r1) = std::thread::scope(|s| {
            let h0 = s.spawn(move || {
                let x = p0.joint_random(2).unwrap();
                let pk_seed = [0x11u8; 16];
                let ad = [0x22u8; 32];
                let st = tweak_state(&p0, &pk_seed, &ad, &x);
                let (states, pending) = p0.keccak_rounds(vec![st]).unwrap();
                let before_verify = sent_lens0.lock().unwrap().len();
                let res = pending.verify_macs().and_then(|mut clean| {
                    let out = vec![take_lanes(&states[0], 2)];
                    open_bytes(&mut clean, &out)
                });
                (res, before_verify)
            });
            let h1 = s.spawn(move || {
                let x = p1.joint_random(2).unwrap();
                let pk_seed = [0x11u8; 16];
                let ad = [0x22u8; 32];
                let st = tweak_state(&p1, &pk_seed, &ad, &x);
                p1.set_cheat_round0_once(true);
                let (states, pending) = p1.keccak_rounds(vec![st]).unwrap();
                pending.verify_macs().and_then(|mut clean| {
                    let out = vec![take_lanes(&states[0], 2)];
                    open_bytes(&mut clean, &out)
                })
            });
            (h0.join().unwrap(), h1.join().unwrap())
        });

        let (res0, before_verify) = r0;
        assert_eq!(res0, Err(Abort("MAC check failed")));
        assert_eq!(r1, Err(Abort("MAC check failed")));

        let lens = sent_lens.lock().unwrap();
        let verify_msgs = &lens[before_verify..];
        assert_eq!(
            verify_msgs,
            &[3usize, 1usize],
            "MAC-before-open violated: honest party sent output shares before MAC check flush! sent={verify_msgs:?}"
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

        let (d0, _d1) = Dealer::fresh().split();
        let (c0, _c1) = encrypted_chan_pair().unwrap();
        let mut p0 = Party::new(Box::new(c0), d0, os_entropy());
        let res = sign_standard(&mut p0, &k0, msg, b"", Some(&opt_rand));
        assert_eq!(
            res,
            Err(Abort("key retired after repeated MAC check failures"))
        );
        assert_eq!(p0.stats().messages, 0);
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
        flip_next_recv: Arc<AtomicBool>,
    }

    impl<T: ByteTransport> ByteTransport for BitFlipMitm<T> {
        fn send_bytes(&mut self, frame: Vec<u8>) -> Result<(), Abort> {
            self.inner.send_bytes(frame)
        }
        fn recv_bytes(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
            let mut frame = self.inner.recv_bytes(max_bytes)?;
            if self.flip_next_recv.swap(false, Ordering::SeqCst) && !frame.is_empty() {
                let last = frame.len() - 1;
                frame[last] ^= 0x01;
            }
            Ok(frame)
        }
    }

    /// Tampered ciphertext bit-flip on Noise XX encrypted transport aborts immediately.
    #[test]
    fn tampered_bit_flip_on_encrypted_channel_aborts_immediately() {
        let kp0 = StaticKeypair::generate().unwrap();
        let kp1 = StaticKeypair::generate().unwrap();
        let (c0, c1) = raw_chan_pair();
        let flip = Arc::new(AtomicBool::new(false));
        let mitm1 = BitFlipMitm {
            inner: c1,
            flip_next_recv: flip.clone(),
        };
        let (mut e0, mut e1) = handshake_pair(c0, mitm1, &kp0, &kp1).unwrap();

        flip.store(true, Ordering::SeqCst);
        e0.send(vec![0xdead_beef, 0xcafe_babe]).unwrap();
        assert_eq!(e1.recv(16), Err(Abort("transport authentication failed")));
    }

    /// Noise XX mutual authentication rejects an unexpected remote static public key.
    #[test]
    fn noise_xx_rejects_wrong_remote_static_key() {
        let kp0 = StaticKeypair::generate().unwrap();
        let kp1 = StaticKeypair::generate().unwrap();
        let wrong = StaticKeypair::generate().unwrap();
        let (c0, c1) = raw_chan_pair();

        let (r0, r1) = std::thread::scope(|s| {
            let h0 = s.spawn(|| EncryptedChannel::handshake(c0, 0, &kp0, wrong.public()));
            let h1 = s.spawn(|| EncryptedChannel::handshake(c1, 1, &kp1, kp0.public()));
            (h0.join().unwrap(), h1.join().unwrap())
        });
        assert!(matches!(r0, Err(Abort("peer static key mismatch"))));
        assert!(r1.is_ok());
    }

    /// Large Keccak frames (> 65,519 bytes) are automatically chunked and reassembled over Noise XX
    /// on both in-process channels and loopback EncryptedTcp.
    #[test]
    fn noise_xx_automatic_chunking_for_large_keccak_frames() {
        // 25,000 u64 words = 200,000 bytes -> spans 4 Noise XX chunks.
        let large: Vec<u64> = (0..25_000u64)
            .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();

        // 1. In-process EncryptedChannel<Chan>
        let (mut c0, mut c1) = encrypted_chan_pair().unwrap();
        let sent_a = large.clone();
        let ((), got_a) = std::thread::scope(|s| {
            let h0 = s.spawn(move || c0.send(sent_a).unwrap());
            let h1 = s.spawn(move || c1.recv(30_000).unwrap());
            (h0.join().unwrap(), h1.join().unwrap())
        });
        assert_eq!(got_a, large);

        // 2. Loopback EncryptedTcp
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let kp0 = StaticKeypair::generate().unwrap();
        let kp1 = StaticKeypair::generate().unwrap();
        let pub0 = *kp0.public();
        let pub1 = *kp1.public();
        let sent_b = large.clone();
        let ((), got_b) = std::thread::scope(|s| {
            let h0 = s.spawn(move || {
                let stream = TcpStream::connect(addr).unwrap();
                let mut t0 = EncryptedTcp::handshake(stream, 0, &kp0, &pub1).unwrap();
                t0.send(sent_b).unwrap();
            });
            let h1 = s.spawn(move || {
                let (stream, _) = listener.accept().unwrap();
                let mut t1 = EncryptedTcp::handshake(stream, 1, &kp1, &pub0).unwrap();
                t1.recv(30_000).unwrap()
            });
            (h0.join().unwrap(), h1.join().unwrap())
        });
        assert_eq!(got_b, large);
    }

    /// Dealer::split produces isolated per-party views with distinct nonzero MAC keys.
    #[test]
    fn dealer_split_isolates_party_views() {
        let d = Dealer::fresh();
        assert!(d.party_view(2).is_err());
        let (p0, p1) = d.split();
        assert_eq!(p0.party_id(), 0);
        assert_eq!(p1.party_id(), 1);
        assert_ne!(p0.delta(), 0);
        assert_ne!(p1.delta(), 0);
    }

    /// Post-rename transient sync_dir failure keeps in-memory and on-disk revisions in step
    /// so the signing key is NOT bricked, while genuine rollback is still caught.
    #[test]
    fn rollback_post_rename_sync_dir_error_does_not_brick_key() {
        struct FlakySyncGuard {
            inner: FileRollbackGuard,
            fail_sync_once: AtomicBool,
        }

        impl RollbackGuard for FlakySyncGuard {
            fn enroll(&self, id: [u8; 32]) -> Result<(), Abort> {
                self.inner.enroll(id)
            }
            fn advance(&self, id: [u8; 32], expected: u64) -> Result<(), Abort> {
                self.advance_atomic(id, expected)
                    .map_err(AdvanceError::into_abort)
            }
            fn advance_atomic(&self, id: [u8; 32], expected: u64) -> Result<(), AdvanceError> {
                self.inner.advance_with_sync_dir(id, expected, |dir| {
                    if self.fail_sync_once.swap(false, Ordering::SeqCst) {
                        Err(Abort("rollback authority fsync"))
                    } else {
                        std::fs::File::open(dir)
                            .and_then(|f| f.sync_all())
                            .map_err(|_| Abort("rollback authority fsync"))
                    }
                })
            }
        }

        let dir = std::env::temp_dir().join(format!("aker-sync-desync-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let guard = Arc::new(FlakySyncGuard {
            inner: FileRollbackGuard::open(&dir).unwrap(),
            fail_sync_once: AtomicBool::new(true),
        });
        let state = GuardedKeyState::bind(guard.clone(), &[0x42u8; 32], 0).unwrap();

        // First operation: rename succeeds on disk (0 -> 1), then transient sync_dir fails.
        assert_eq!(
            state.begin(SigningMode::Standard, None, 1),
            Err(Abort("rollback authority fsync"))
        );

        // Next operation MUST NOT see a false "key state rollback detected" — in-memory revision
        // stayed in step with disk (1 -> 2), so signing succeeds!
        assert!(state.begin(SigningMode::Standard, None, 1).is_ok());

        // Meanwhile, an actual rollback on disk is still strictly rejected!
        let key_id = crate::driver::rollback::id(&[0x42u8; 32], 0);
        let key_file: String = key_id.iter().map(|x| format!("{x:02x}")).collect();
        std::fs::write(
            dir.join(key_file),
            "0
",
        )
        .unwrap();
        assert_eq!(
            state.begin(SigningMode::Standard, None, 1),
            Err(Abort("key state rollback detected"))
        );

        let _ = std::fs::remove_dir_all(&dir);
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
                    Err(Abort(
                        "one-time subtrees require at least one cached layer (c > 0)"
                    ))
                );
                assert_eq!(
                    sign_prefix_ots(p, &k, &mut pre_bad, msg, b""),
                    Err(Abort(
                        "one-time subtrees require at least one cached layer (c > 0)"
                    ))
                );
                let mut pre_ok = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let s = sign_hybrid_ots(p, &k, &mut pre_ok, msg, b"").unwrap();
                (k.pk(), s)
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre_bad = test_prepare_prefix_clear(p, &k, 1, 0, 0).unwrap();
                assert_eq!(
                    sign_hybrid_ots(p, &k, &mut pre_bad, msg, b""),
                    Err(Abort(
                        "one-time subtrees require at least one cached layer (c > 0)"
                    ))
                );
                assert_eq!(
                    sign_prefix_ots(p, &k, &mut pre_bad, msg, b""),
                    Err(Abort(
                        "one-time subtrees require at least one cached layer (c > 0)"
                    ))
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

    /// Retrying signing on an already-aborted Party NEVER double-counts a single MAC abort
    /// against KeyState::MAX_MAC_ABORTS.
    #[test]
    fn aborted_party_retry_never_double_counts_mac_abort() {
        let msg = b"single-mac-abort-regression";
        let ((k0_aborts, k0_retired), (k1_aborts, k1_retired)) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                let res = sign_hybrid_ots(p, &k, &mut pre, msg, b"");
                assert_eq!(res, Err(Abort("MAC check failed")));
                assert_eq!(k.mac_aborts(), 1);
                assert!(!k.is_retired());
                // Retry repeatedly on the SAME already-aborted Party: mac_aborts MUST stay 1!
                for _ in 0..10 {
                    let retry = sign_hybrid_ots(p, &k, &mut pre, msg, b"");
                    assert_eq!(retry, Err(Abort("MAC check failed")));
                    assert_eq!(k.mac_aborts(), 1);
                    assert!(!k.is_retired());
                }
                (k.mac_aborts(), k.is_retired())
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let mut pre = test_prepare_prefix_clear(p, &k, 1, 1, 0).unwrap();
                p.set_cheat_round0_once(true);
                let res = sign_hybrid_ots(p, &k, &mut pre, msg, b"");
                assert_eq!(res, Err(Abort("MAC check failed")));
                assert_eq!(k.mac_aborts(), 1);
                assert!(!k.is_retired());
                for _ in 0..10 {
                    let retry = sign_hybrid_ots(p, &k, &mut pre, msg, b"");
                    assert_eq!(retry, Err(Abort("MAC check failed")));
                    assert_eq!(k.mac_aborts(), 1);
                    assert!(!k.is_retired());
                }
                (k.mac_aborts(), k.is_retired())
            },
        );
        assert_eq!(k0_aborts, 1);
        assert!(!k0_retired);
        assert_eq!(k1_aborts, 1);
        assert!(!k1_retired);
    }

    /// Simultaneous full-duplex large frames (> 512 KiB each direction) over loopback
    /// EncryptedTcp complete promptly without TCP socket-buffer deadlock.
    #[test]
    fn encrypted_tcp_full_duplex_large_frames_no_deadlock() {
        // 100,000 u64 words = 800,000 bytes (> 780 KiB) in BOTH directions simultaneously.
        let frame0: Vec<u64> = (0..100_000u64)
            .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xaaaa_5555_aaaa_5555)
            .collect();
        let frame1: Vec<u64> = (0..100_000u64)
            .map(|i| i.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0x5555_aaaa_5555_aaaa)
            .collect();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let kp0 = StaticKeypair::generate().unwrap();
        let kp1 = StaticKeypair::generate().unwrap();
        let pub0 = *kp0.public();
        let pub1 = *kp1.public();
        let timeout = std::time::Duration::from_secs(10);

        let f0_send = frame0.clone();
        let f1_send = frame1.clone();
        let (got0, got1) = std::thread::scope(|s| {
            let h0 = s.spawn(move || {
                let stream = TcpStream::connect(addr).unwrap();
                let mut t0 =
                    EncryptedTcp::with_timeouts(stream, 0, &kp0, &pub1, timeout, timeout).unwrap();
                t0.exchange(f0_send, 100_000).unwrap()
            });
            let h1 = s.spawn(move || {
                let (stream, _) = listener.accept().unwrap();
                let mut t1 =
                    EncryptedTcp::with_timeouts(stream, 1, &kp1, &pub0, timeout, timeout).unwrap();
                t1.exchange(f1_send, 100_000).unwrap()
            });
            (h0.join().unwrap(), h1.join().unwrap())
        });
        assert_eq!(got0, frame1);
        assert_eq!(got1, frame0);
    }

    /// Mismatched explicit opt_rand in sign_standard fails cleanly via the echo digest
    /// before mpc_prf_msg without triggering a spurious MAC check failure or retiring the key,
    /// and hedged mode (None) jointly agrees on opt_rand via open_rho.
    #[test]
    fn sign_standard_opt_rand_mismatch_never_causes_mac_abort() {
        let msg = b"opt-rand-mismatch-test";
        let ((r0, ab0), (r1, ab1)) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let r = sign_standard(p, &k, msg, b"", Some(&[0x11u8; 16]));
                (r, k.mac_aborts())
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let r = sign_standard(p, &k, msg, b"", Some(&[0x22u8; 16]));
                (r, k.mac_aborts())
            },
        );
        assert_eq!(r0, Err(Abort("peer opt_rand mismatch")));
        assert_eq!(r1, Err(Abort("peer opt_rand mismatch")));
        assert_eq!(ab0, 0);
        assert_eq!(ab1, 0);
    }

    /// Hedged opt_rand generation via open_rho + mpc_prf_msg produces identical randomizers
    /// across both honest parties with zero MAC failures.
    #[test]
    fn hedged_opt_rand_agreement_and_mpc_prf_msg() {
        let msg = b"hedged-opt-rand-test";
        let ((or0, r0, ab0), (or1, r1, ab1)) = run_pair(
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let orand = crate::driver::modes::open_rho(p, k.params().n).unwrap();
                let r_sh =
                    crate::driver::slhmpc::mpc_prf_msg(p, &k.sk_prf, k.params().n, &orand, msg)
                        .unwrap();
                let r = open_bytes(p, &[r_sh]).unwrap().pop().unwrap();
                (orand, r, k.mac_aborts())
            },
            |p| {
                let k = test_keygen_fast(p, SHAKE_128F).unwrap();
                let orand = crate::driver::modes::open_rho(p, k.params().n).unwrap();
                let r_sh =
                    crate::driver::slhmpc::mpc_prf_msg(p, &k.sk_prf, k.params().n, &orand, msg)
                        .unwrap();
                let r = open_bytes(p, &[r_sh]).unwrap().pop().unwrap();
                (orand, r, k.mac_aborts())
            },
        );
        assert_eq!(or0.len(), 16);
        assert_eq!(or0, or1);
        assert_eq!(r0.len(), 16);
        assert_eq!(r0, r1);
        assert_eq!(ab0, 0);
        assert_eq!(ab1, 0);
    }

    /// Crash + reload preserves WOTS+ leaf claims so signing a conflicting root for the
    /// same (layer, tree, leaf) after restart is permanently rejected.
    #[test]
    fn crash_reload_preserves_wots_claims_against_grafting() {
        let dir = std::env::temp_dir().join(format!("aker-wots-reload-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let pk = [0x11u8; 32];
        let key_id = crate::driver::rollback::id(&pk, 0);
        let guard: Arc<dyn RollbackGuard> = Arc::new(FileRollbackGuard::open(&dir).unwrap());
        let state = GuardedKeyState::bind(guard.clone(), &pk, 0).unwrap();

        let addr = (2usize, 0x1234_5678u64, 7u32);
        let root1 = vec![0xabu8; 16];
        let root2 = vec![0xcdu8; 16];
        state.reserve(&[(addr, root1.clone())]).unwrap();
        let rev_before_crash = state.revision();
        assert_eq!(rev_before_crash, 1);

        // Simulate process crash by dropping in-memory GuardedKeyState and reloading from disk.
        drop(state);
        let guard_restarted: Arc<dyn RollbackGuard> =
            Arc::new(FileRollbackGuard::open(&dir).unwrap());
        let reloaded = GuardedKeyState::reload(guard_restarted, key_id, rev_before_crash).unwrap();
        assert_eq!(reloaded.revision(), rev_before_crash);

        // Re-claiming the same root is idempotent, while any distinct root is rejected!
        assert_eq!(
            reloaded.reserve(&[(addr, root2)]),
            Err(Abort("WOTS address already signed another root"))
        );
        assert!(reloaded.reserve(&[(addr, root1)]).is_ok());

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Crash + reload preserves MAX_MAC_ABORTS retirement and dual attempt/candidate budgets.
    #[test]
    fn crash_reload_preserves_retirement_and_budgets() {
        let dir = std::env::temp_dir().join(format!("aker-retire-reload-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Part A: Dual candidate budget persists across crash and reload.
        let pk_bud = [0x22u8; 32];
        let id_bud = crate::driver::rollback::id(&pk_bud, 0);
        let guard: Arc<dyn RollbackGuard> = Arc::new(FileRollbackGuard::open(&dir).unwrap());
        let state_bud = GuardedKeyState::bind(guard.clone(), &pk_bud, 0).unwrap();
        // Consume almost the entire 2^64 candidate budget (leaving only 10 candidates).
        state_bud
            .begin(SigningMode::Standard, None, u64::MAX - 9)
            .unwrap();
        let rev_bud = state_bud.revision();
        drop(state_bud);

        let reloaded_bud = GuardedKeyState::reload(guard.clone(), id_bud, rev_bud).unwrap();
        // Requesting 11 more candidates exceeds 2^64 and MUST fail after reload!
        assert_eq!(
            reloaded_bud.begin(SigningMode::Standard, None, 11),
            Err(Abort("per-key signing budget exhausted"))
        );
        // Requesting 10 candidates fits exactly (u64::MAX - 9 + 10 == 2^64).
        assert!(reloaded_bud.begin(SigningMode::Standard, None, 10).is_ok());
        // Mode pin also persisted: switching away from Standard fails.
        assert_eq!(
            reloaded_bud.begin(SigningMode::Cached, Some((1, 0)), 1),
            Err(Abort("key is pinned to another signing mode"))
        );

        // Part B: MAX_MAC_ABORTS retirement persists across crash and reload.
        let pk_ret = [0x33u8; 32];
        let id_ret = crate::driver::rollback::id(&pk_ret, 1);
        let state_ret = GuardedKeyState::bind(guard.clone(), &pk_ret, 1).unwrap();
        for _ in 0..(slh_dsa_aker_core::key_state::MAX_MAC_ABORTS - 1) {
            assert!(state_ret.record_mac_abort().is_ok());
        }
        assert_eq!(
            state_ret.record_mac_abort(),
            Err(Abort("key retired after repeated MAC check failures"))
        );
        assert!(state_ret.is_retired());
        let rev_ret = state_ret.revision();
        drop(state_ret);

        let reloaded_ret = GuardedKeyState::reload(guard, id_ret, rev_ret).unwrap();
        assert!(reloaded_ret.is_retired());
        assert_eq!(
            reloaded_ret.mac_aborts(),
            slh_dsa_aker_core::key_state::MAX_MAC_ABORTS
        );
        assert_eq!(
            reloaded_ret.begin(SigningMode::Standard, None, 1),
            Err(Abort("key retired after repeated MAC check failures"))
        );
        assert_eq!(
            reloaded_ret.prefix(1, 1, 0),
            Err(Abort("key retired after repeated MAC check failures"))
        );
        assert_eq!(
            reloaded_ret.reserve(&[((0, 0, 0), vec![1u8; 16])]),
            Err(Abort("key retired after repeated MAC check failures"))
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Rolling back the on-disk file to an older snapshot revision is rejected by reload.
    #[test]
    fn reload_rejects_rolled_back_snapshot_revision() {
        let dir = std::env::temp_dir().join(format!("aker-rollback-reload-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let pk = [0x44u8; 32];
        let key_id = crate::driver::rollback::id(&pk, 0);
        let key_file: String = key_id.iter().map(|x| format!("{x:02x}")).collect();
        let guard: Arc<dyn RollbackGuard> = Arc::new(FileRollbackGuard::open(&dir).unwrap());
        let state = GuardedKeyState::bind(guard.clone(), &pk, 0).unwrap();

        // Snapshot at revision 1
        state.begin(SigningMode::Standard, None, 1).unwrap();
        let snap_rev1 = std::fs::read(dir.join(&key_file)).unwrap();
        // Advance to revision 2
        state.begin(SigningMode::Standard, None, 1).unwrap();
        assert_eq!(state.revision(), 2);
        drop(state);

        // Attacker restores older snapshot from revision 1 on disk.
        std::fs::write(dir.join(&key_file), &snap_rev1).unwrap();
        assert_eq!(
            GuardedKeyState::reload(guard, key_id, 2).err(),
            Some(Abort("key state rollback detected"))
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Append-only WAL persistence under CommittedSyncFailed keeps in-memory and on-disk
    /// revisions and KeyState synchronized so subsequent edits and crash reloads succeed.
    #[test]
    fn committed_sync_failed_keeps_snapshot_and_revision_in_sync() {
        struct FlakyWalGuard {
            inner: FileRollbackGuard,
            fail_sync_once: AtomicBool,
        }

        impl RollbackGuard for FlakyWalGuard {
            fn enroll(&self, id: [u8; 32]) -> Result<(), Abort> {
                self.inner.enroll(id)
            }
            fn advance(&self, id: [u8; 32], expected: u64) -> Result<(), Abort> {
                self.inner.advance(id, expected)
            }
            fn append_wal_atomic(
                &self,
                id: [u8; 32],
                expected: u64,
                record_count: u64,
                frames: &[u8],
            ) -> Result<(), AdvanceError> {
                self.inner
                    .append_wal_with_sync(id, expected, record_count, frames, |f| {
                        if self.fail_sync_once.swap(false, Ordering::SeqCst) {
                            Err(Abort("rollback authority fsync"))
                        } else {
                            f.sync_all().map_err(|_| Abort("rollback authority fsync"))
                        }
                    })
            }
            fn load_state(&self, id: [u8; 32]) -> Result<Vec<u8>, Abort> {
                self.inner.load_state(id)
            }
        }

        let dir = std::env::temp_dir().join(format!("aker-sync-wal-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let pk = [0x55u8; 32];
        let key_id = crate::driver::rollback::id(&pk, 0);
        let guard: Arc<dyn RollbackGuard> = Arc::new(FlakyWalGuard {
            inner: FileRollbackGuard::open(&dir).unwrap(),
            fail_sync_once: AtomicBool::new(true),
        });
        let state = GuardedKeyState::bind(guard.clone(), &pk, 0).unwrap();

        // First edit appends WAL frame (rev 0 -> 1 with WOTS claim) then fails fsync.
        let addr1 = (1usize, 10u64, 2u32);
        assert_eq!(
            state.reserve(&[(addr1, vec![0x11u8; 16])]),
            Err(Abort("rollback authority fsync"))
        );
        assert_eq!(state.revision(), 1);

        // Next edit succeeds cleanly (rev 1 -> 2) without revision desync!
        let addr2 = (1usize, 10u64, 3u32);
        assert!(state.reserve(&[(addr2, vec![0x22u8; 16])]).is_ok());
        assert_eq!(state.revision(), 2);

        // Reload confirms BOTH claims survived in the WAL at revision 2.
        drop(state);
        let reloaded = GuardedKeyState::reload(guard, key_id, 2).unwrap();
        assert_eq!(reloaded.revision(), 2);
        assert_eq!(
            reloaded.reserve(&[(addr1, vec![0x99u8; 16])]),
            Err(Abort("WOTS address already signed another root"))
        );
        assert_eq!(
            reloaded.reserve(&[(addr2, vec![0x88u8; 16])]),
            Err(Abort("WOTS address already signed another root"))
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// O(1) WAL append size per edit: 100 edits append exactly WAL_FRAME_LEN bytes per edit
    /// (O(1) per edit, O(n) total file size — never O(n^2) full-history rewrites), and crash +
    /// reload replays all 100 edits faithfully.
    #[test]
    fn wal_append_is_o1_per_edit() {
        use slh_dsa_aker_core::durability::{WAL_FRAME_LEN, WAL_HEADER_LEN};

        let dir = std::env::temp_dir().join(format!("aker-wal-o1-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let pk = [0x66u8; 32];
        let key_id = crate::driver::rollback::id(&pk, 0);
        let key_file: String = key_id.iter().map(|x| format!("{x:02x}")).collect();
        let wal_path = dir.join(&key_file);

        let guard: Arc<dyn RollbackGuard> = Arc::new(FileRollbackGuard::open(&dir).unwrap());
        let state = GuardedKeyState::bind(guard.clone(), &pk, 0).unwrap();

        let mut prev_len = std::fs::metadata(&wal_path).unwrap().len() as usize;
        assert_eq!(prev_len, WAL_HEADER_LEN);

        // Edit 1: begin
        state.begin(SigningMode::Standard, None, 1).unwrap();
        let cur_len = std::fs::metadata(&wal_path).unwrap().len() as usize;
        assert_eq!(cur_len - prev_len, WAL_FRAME_LEN);
        prev_len = cur_len;

        // Edits 2..=100: 99 distinct WOTS+ leaf claims, each appending strictly WAL_FRAME_LEN bytes.
        for i in 0u32..99 {
            let mut root = vec![0u8; 16];
            root[..4].copy_from_slice(&i.to_le_bytes());
            state.reserve(&[((1usize, 42u64, i), root)]).unwrap();
            let next_len = std::fs::metadata(&wal_path).unwrap().len() as usize;
            assert_eq!(
                next_len - prev_len,
                WAL_FRAME_LEN,
                "edit {} appended {} bytes instead of O(1) WAL_FRAME_LEN ({})",
                i + 2,
                next_len - prev_len,
                WAL_FRAME_LEN
            );
            prev_len = next_len;
        }
        assert_eq!(prev_len, WAL_HEADER_LEN + 100 * WAL_FRAME_LEN);
        assert_eq!(state.revision(), 100);
        drop(state);

        // Crash + reload replays all 100 records and rejects grafting any of the 99 WOTS+ roots.
        let reloaded = GuardedKeyState::reload(guard, key_id, 100).unwrap();
        assert_eq!(reloaded.revision(), 100);
        for i in [0u32, 49, 98] {
            let mut good_root = vec![0u8; 16];
            good_root[..4].copy_from_slice(&i.to_le_bytes());
            let mut bad_root = good_root.clone();
            bad_root[15] ^= 0xff;
            assert_eq!(
                reloaded.reserve(&[((1usize, 42u64, i), bad_root)]),
                Err(Abort("WOTS address already signed another root"))
            );
            assert!(reloaded.reserve(&[((1usize, 42u64, i), good_root)]).is_ok());
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrupt, bit-flipped, truncated, or trailing-garbage WAL tails are rejected fail-closed.
    #[test]
    fn reload_rejects_corrupt_and_truncated_wal_tail() {
        let dir = std::env::temp_dir().join(format!("aker-wal-corrupt-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let pk = [0x77u8; 32];
        let key_id = crate::driver::rollback::id(&pk, 0);
        let key_file: String = key_id.iter().map(|x| format!("{x:02x}")).collect();
        let wal_path = dir.join(&key_file);

        let guard: Arc<dyn RollbackGuard> = Arc::new(FileRollbackGuard::open(&dir).unwrap());
        let state = GuardedKeyState::bind(guard.clone(), &pk, 0).unwrap();
        state.begin(SigningMode::Standard, None, 1).unwrap();
        state
            .reserve(&[((0usize, 1u64, 2u32), vec![0xabu8; 16])])
            .unwrap();
        let good_wal = std::fs::read(&wal_path).unwrap();
        drop(state);

        // 1. Truncated WAL tail (simulating torn write mid-frame) -> fail-closed
        std::fs::write(&wal_path, &good_wal[..good_wal.len() - 7]).unwrap();
        assert_eq!(
            GuardedKeyState::reload(guard.clone(), key_id, 0).err(),
            Some(Abort("rollback authority corrupt"))
        );

        // 2. Trailing garbage byte -> fail-closed
        let mut trailing = good_wal.clone();
        trailing.push(0x00);
        std::fs::write(&wal_path, &trailing).unwrap();
        assert_eq!(
            GuardedKeyState::reload(guard.clone(), key_id, 0).err(),
            Some(Abort("rollback authority corrupt"))
        );

        // 3. Single bit-flip in WAL tail payload -> caught by SHAKE256 frame checksum
        let mut flipped = good_wal.clone();
        let flip_idx = flipped.len() - 25;
        flipped[flip_idx] ^= 0x01;
        std::fs::write(&wal_path, &flipped).unwrap();
        assert_eq!(
            GuardedKeyState::reload(guard.clone(), key_id, 0).err(),
            Some(Abort("rollback authority corrupt"))
        );

        // 4. Restoring intact WAL succeeds at revision 2
        std::fs::write(&wal_path, &good_wal).unwrap();
        let ok = GuardedKeyState::reload(guard, key_id, 2).unwrap();
        assert_eq!(ok.revision(), 2);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
