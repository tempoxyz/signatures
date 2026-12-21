use slh_dsa_aker_core::durability::{
    apply_commit_outcome, apply_wal_record, decode_header, decode_snapshot, decode_wal_frame,
    decode_wal_record, encode_header, encode_snapshot, encode_wal_frame, encode_wal_header,
    encode_wal_record, recover_state, replay_wal, signing_mode_to_u8, CommitOutcome,
    DurabilityError, DurabilityFsm, HeaderLayout, SnapshotHeader, WalRecord, HEADER_LEN,
    WAL_ERR_KEY_RETIRED, WAL_ERR_WOTS_ROOT_CONFLICT, WAL_FRAME_LEN, WAL_HEADER_LEN, WAL_RECORD_LEN,
};
use slh_dsa_aker_core::gf::{clmul, gf_inner, gf_mul, gf_mul_clmul, reduce};
use slh_dsa_aker_core::keccak;
use slh_dsa_aker_core::key_state::{
    KeyState, KeyStateError, PrefixLayout, SigningMode, WotsAddress, ATTEMPTS, CANDIDATES,
    MAX_MAC_ABORTS,
};
use slh_dsa_aker_core::mpc_keccak;
use slh_dsa_aker_core::params::{SHAKE_128F, SHAKE_128S, SHAKE_256F};
use slh_dsa_aker_core::party_fsm::{FsmError, OpenAuthStep, PartyFsm};
use slh_dsa_aker_core::prefix_alloc::{allocate_prefix_next, PrefixAllocError, MAX_PREFIX_SKIP};
use slh_dsa_aker_core::prep::{triples_from_words, TRIPLE_WORDS};
use slh_dsa_aker_core::pure_msg::{pure_message, PureMsgError};
use slh_dsa_aker_core::randomizer::{candidate, joint_seed_len, max_counter, JOINT_SEED_LEN};
use slh_dsa_aker_core::share::{self, zeroize_lanes, Lanes};

#[test]
fn gf_mul_matches_branchless_clmul() {
    let vals: [u64; 8] = [
        0,
        1,
        2,
        0x1b,
        0xffff_ffff_ffff_ffff,
        0x0123_4567_89ab_cdef,
        0xfedc_ba98_7654_3210,
        0x8000_0000_0000_0001,
    ];
    for &a in &vals {
        for &b in &vals {
            let m1 = gf_mul(a, b);
            let m2 = gf_mul_clmul(a, b);
            let (hi, lo) = clmul(a, b);
            assert_eq!(m1, m2);
            assert_eq!(m1, reduce(hi, lo));
            assert_eq!(m1, gf_mul(b, a));
        }
    }
    let coef = [vals[5], vals[6], vals[7]];
    let tag = [vals[1], vals[4], vals[3]];
    let expected = gf_mul(coef[0], tag[0]) ^ gf_mul(coef[1], tag[1]) ^ gf_mul(coef[2], tag[2]);
    assert_eq!(gf_inner(&coef, &tag), expected);
}

#[test]
fn mpc_keccak_round2_matches_plain_round() {
    let mut s = [0u64; 25];
    for (i, slot) in s.iter_mut().enumerate() {
        *slot = 0x1111_2222_3333_4444u64.wrapping_mul((i + 1) as u64);
    }
    let delta0 = 0xdead_beef_cafe_babe;
    let delta1 = 0x1234_5678_9abc_def1;
    let mut w = vec![0u64; TRIPLE_WORDS];
    for (i, slot) in w.iter_mut().enumerate() {
        *slot = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    let (t0, t1) = triples_from_words(delta0, delta1, &w);
    let mut s0 = mpc_keccak::kstate_zero();
    let mut s1 = mpc_keccak::kstate_zero();
    for (i, &si) in s.iter().enumerate() {
        let mask = 0x5555_aaaa_3333_ccccu64.wrapping_mul((i + 3) as u64);
        s0.bits[i] = si ^ mask;
        s1.bits[i] = mask;
        for z in 0..64 {
            let j = 64 * i + z;
            s0.key[j] = (j as u64).wrapping_mul(3);
            s1.key[j] = (j as u64).wrapping_mul(7);
            s0.mac[j] = s1.key[j] ^ share::sel(share::bit(s0.bits[i], z), delta1);
            s1.mac[j] = s0.key[j] ^ share::sel(share::bit(s1.bits[i], z), delta0);
        }
    }
    let rc0 = mpc_keccak::rc(0);
    let (r0, r1) = mpc_keccak::round2(&s0, &s1, &t0, &t1, delta0, delta1, rc0);
    let plain = keccak::round(&s, rc0);
    for (i, &pi) in plain.iter().enumerate() {
        assert_eq!(r0.bits[i] ^ r1.bits[i], pi);
    }
}

#[test]
fn party_fsm_blocks_emit_while_pending() {
    let mut fsm = PartyFsm::new(0);
    assert_eq!(fsm.open_auth_step(), Ok(OpenAuthStep::EmitShares));
    fsm.on_exchange(false).unwrap();
    fsm.on_expect().unwrap();
    assert!(fsm.has_pending_macs());
    assert_eq!(fsm.open_auth_step(), Ok(OpenAuthStep::FlushCheckFirst));
    assert_eq!(
        fsm.open_auth_emit_guard(),
        Err(FsmError::PendingMacsUnchecked)
    );
    // Flush check succeeds -> now emit is allowed
    fsm.on_check_start(true).unwrap();
    fsm.on_check_finish(true).unwrap();
    assert!(!fsm.has_pending_macs());
    assert_eq!(fsm.open_auth_step(), Ok(OpenAuthStep::EmitShares));
    // Failed check aborts permanently and reports a MAC abort at most once
    assert!(!fsm.take_unreported_mac_abort());
    fsm.on_exchange(false).unwrap();
    fsm.on_check_start(true).unwrap();
    assert_eq!(fsm.on_check_finish(false), Err(FsmError::MacCheckFailed));
    assert!(fsm.take_unreported_mac_abort());
    assert!(!fsm.take_unreported_mac_abort());
    assert_eq!(fsm.on_check_finish(false), Err(FsmError::SessionAborted));
    assert!(!fsm.take_unreported_mac_abort());
    assert_eq!(fsm.open_auth_step(), Err(FsmError::SessionAborted));
}

#[test]
fn mpc_keccak_close_bits_reconstructs_beaver_and() {
    let b0 = 0x1111_2222_3333_4444u64;
    let b1 = 0x5555_6666_7777_8888u64;
    let ta0 = 0x0123_4567_89ab_cdefu64;
    let ta1 = 0xfedc_ba98_7654_3210u64;
    let tb0 = 0xaaaa_bbbb_cccc_ddddu64;
    let tb1 = 0x1357_9bdf_2468_ace0u64;
    let c = (ta0 ^ ta1) & (tb0 ^ tb1);
    let tc0 = 0x9999_8888_7777_6666u64;
    let tc1 = c ^ tc0;
    let u = 0xdead_beef_cafe_babeu64;
    let v = 0x0f0f_f0f0_3333_ccccu64;
    let d = u ^ (ta0 ^ ta1);
    let e = v ^ (tb0 ^ tb1);
    let out0 = mpc_keccak::close_bits(0, b0, ta0, tb0, tc0, d, e);
    let out1 = mpc_keccak::close_bits(1, b1, ta1, tb1, tc1, d, e);
    assert_eq!(out0 ^ out1, (b0 ^ b1) ^ (u & v));
}

#[test]
fn key_state_retirement_layout_and_budgets() {
    // OTS modes require c > 0 and reject c == 0 WITHOUT pinning mode/layout
    let mut ks = KeyState::new();
    assert_eq!(
        ks.begin(SigningMode::Hybrid, Some(PrefixLayout { l: 1, c: 0 }), 16),
        Err(KeyStateError::MissingCachedLayers)
    );
    assert_eq!(ks.mode, None);
    assert!(ks.layout.is_none());
    assert_eq!(ks.attempts, 0);
    // Subsequent Standard mode still works because key was NOT bricked
    assert_eq!(ks.begin(SigningMode::Standard, None, 1), Ok(()));

    // Key retires permanently after MAX_MAC_ABORTS
    let mut ks2 = KeyState::new();
    for _ in 0..(MAX_MAC_ABORTS - 1) {
        assert_eq!(ks2.record_mac_abort(), Ok(()));
        assert!(!ks2.is_retired());
    }
    assert_eq!(ks2.record_mac_abort(), Err(KeyStateError::KeyRetired));
    assert!(ks2.is_retired());
    assert_eq!(
        ks2.begin(SigningMode::Standard, None, 1),
        Err(KeyStateError::KeyRetired)
    );

    // Dual budgets & WOTS uniqueness
    let mut ks3 = KeyState::new();
    ks3.attempts = ATTEMPTS;
    assert_eq!(
        ks3.begin(SigningMode::Standard, None, 1),
        Err(KeyStateError::BudgetExhausted)
    );
    let mut ks4 = KeyState::new();
    ks4.candidates = CANDIDATES - 5;
    assert_eq!(
        ks4.begin(SigningMode::Standard, None, 6),
        Err(KeyStateError::BudgetExhausted)
    );
    let addr = WotsAddress {
        layer: 1,
        tree: 2,
        leaf: 3,
    };
    assert_eq!(ks4.reserve_wots(addr, &[1, 2, 3]), Ok(()));
    assert_eq!(ks4.reserve_wots(addr, &[1, 2, 3]), Ok(()));
    assert_eq!(
        ks4.reserve_wots(addr, &[1, 2, 4]),
        Err(KeyStateError::WotsRootConflict)
    );
}

#[test]
fn randomizer_prefix_skip_and_pure_msg_framing() {
    assert_eq!(JOINT_SEED_LEN, 32);
    assert_eq!(joint_seed_len(), 32);
    let r1 = candidate(SHAKE_128F.n, &[1u8; 16], &[2u8; 32], 0);
    let r2 = candidate(SHAKE_128F.n, &[3u8; 16], &[2u8; 32], 0);
    assert_eq!(r1.len(), 16);
    assert_ne!(r1, r2, "candidate must bind PK.seed");
    assert_eq!(max_counter(1, SHAKE_128F.hp), 1u64 << (3 + 8));
    assert_eq!(max_counter(1, SHAKE_128S.hp), 1u64 << (9 + 8));
    assert_eq!(max_counter(16, SHAKE_256F.hp), 0); // 16*4 + 8 = 72 >= 64

    // Bounded peer prefix skip
    assert_eq!(
        allocate_prefix_next(0, MAX_PREFIX_SKIP, 5, 3),
        Ok(MAX_PREFIX_SKIP)
    );
    assert_eq!(
        allocate_prefix_next(0, MAX_PREFIX_SKIP + 1, 5, 3),
        Err(PrefixAllocError::PeerSkipTooLarge)
    );
    assert_eq!(
        allocate_prefix_next(0, 0, 14, 4),
        Err(PrefixAllocError::InvalidParams) // 14*4 + 8 = 64 >= 64
    );

    // FIPS 205 Alg. 22 pure message framing
    let mp = pure_message(b"hello", b"ctx").unwrap();
    assert_eq!(mp, b"\x00\x03ctxhello");
    assert_eq!(pure_message(b"m", &[0u8; 255]).unwrap().len(), 258);
    assert_eq!(
        pure_message(b"m", &[0u8; 256]),
        Err(PureMsgError::ContextTooLong)
    );

    // Share zeroization
    let mut s = Lanes {
        bits: vec![0xdead_beef],
        mac: vec![42; 64],
        key: vec![99; 64],
    };
    zeroize_lanes(&mut s);
    assert!(s.bits.iter().all(|&x| x == 0));
    assert!(s.mac.iter().all(|&x| x == 0));
    assert!(s.key.iter().all(|&x| x == 0));
}

#[test]
fn durability_fsm_header_codec_and_recover_state() {
    // 1. Two-phase commit outcome handler
    assert_eq!(apply_commit_outcome(7, CommitOutcome::Uncommitted), Some(7));
    assert_eq!(
        apply_commit_outcome(7, CommitOutcome::CommittedSyncFailed),
        Some(8)
    );
    assert_eq!(apply_commit_outcome(7, CommitOutcome::Durable), Some(8));
    assert_eq!(
        apply_commit_outcome(u64::MAX, CommitOutcome::Uncommitted),
        Some(u64::MAX)
    );
    assert_eq!(
        apply_commit_outcome(u64::MAX, CommitOutcome::CommittedSyncFailed),
        None
    );
    assert_eq!(apply_commit_outcome(u64::MAX, CommitOutcome::Durable), None);

    let mut fsm = DurabilityFsm::new(0);
    assert_eq!(fsm.apply(CommitOutcome::Uncommitted), Ok(0));
    assert_eq!(fsm.apply(CommitOutcome::CommittedSyncFailed), Ok(1));
    assert_eq!(fsm.apply(CommitOutcome::Durable), Ok(2));
    assert_eq!(fsm.revision, 2);

    // 2. Canonical header codec roundtrip across modes/layouts/flags
    let hdr = SnapshotHeader {
        revision: 0x0123_4567_89ab_cdef,
        mode: Some(SigningMode::Hybrid),
        layout: Some(HeaderLayout { l: 2, c: 3 }),
        retired: true,
        attempts: 42,
        candidates: (1u128 << 63) + 99,
        mac_aborts: MAX_MAC_ABORTS,
        prefix_count: 5,
        wots_count: 11,
    };
    let enc = encode_header(&hdr);
    assert_eq!(enc.len(), HEADER_LEN);
    assert_eq!(decode_header(&enc), Ok(hdr));

    let hdr_none = SnapshotHeader {
        revision: 0,
        mode: None,
        layout: None,
        retired: false,
        attempts: 0,
        candidates: 0,
        mac_aborts: 0,
        prefix_count: 0,
        wots_count: 0,
    };
    assert_eq!(decode_header(&encode_header(&hdr_none)), Ok(hdr_none));

    // Corrupted magic, mode, layout, and retired tags are rejected
    let mut bad = enc;
    bad[0] ^= 0xff;
    assert_eq!(decode_header(&bad), Err(DurabilityError::InvalidMagic));
    let mut bad_mode = enc;
    bad_mode[4] = 9;
    assert_eq!(
        decode_header(&bad_mode),
        Err(DurabilityError::InvalidModeTag)
    );
    let mut bad_ret = enc;
    bad_ret[6] = 2;
    assert_eq!(
        decode_header(&bad_ret),
        Err(DurabilityError::InvalidRetiredFlag)
    );

    // 3. Full snapshot roundtrip + recover_state rollback and invariant validation
    let mut ks = KeyState::new();
    ks.begin(SigningMode::Hybrid, Some(PrefixLayout { l: 1, c: 1 }), 16)
        .unwrap();
    ks.register_prefix(1, 1, 7).unwrap();
    let addr = WotsAddress {
        layer: 1,
        tree: 99,
        leaf: 4,
    };
    ks.reserve_wots(addr, &[0xaa; 16]).unwrap();
    let snap = encode_snapshot(5, &ks).unwrap();
    assert_eq!(
        decode_snapshot(&snap, 6).err(),
        Some(DurabilityError::RollbackDetected)
    );
    let (rev, mut recovered) = decode_snapshot(&snap, 5).unwrap();
    assert_eq!(rev, 5);
    assert_eq!(recovered.mode, Some(SigningMode::Hybrid));
    assert_eq!(recovered.attempts, 1);
    assert_eq!(recovered.candidates, 16);
    assert_eq!(recovered.prefixes, vec![7]);
    assert_eq!(
        recovered.reserve_wots(addr, &[0xbb; 16]),
        Err(KeyStateError::WotsRootConflict)
    );
    assert_eq!(recovered.reserve_wots(addr, &[0xaa; 16]), Ok(()));

    // Trailing bytes and truncated snapshots rejected
    let mut trailing = snap.clone();
    trailing.push(0);
    assert_eq!(
        decode_snapshot(&trailing, 0).err(),
        Some(DurabilityError::TrailingBytes)
    );
    assert_eq!(
        decode_snapshot(&snap[..snap.len() - 1], 0).err(),
        Some(DurabilityError::TruncatedSnapshot)
    );

    // recover_state rejects inconsistent retired flag and out-of-bounds budgets
    let mut retired_ks = KeyState::new();
    retired_ks.mac_aborts = MAX_MAC_ABORTS;
    assert_eq!(
        recover_state(10, 10, false, retired_ks).err(),
        Some(DurabilityError::InvalidRetiredFlag)
    );
    let mut over_att = KeyState::new();
    over_att.attempts = ATTEMPTS + 1;
    assert_eq!(
        recover_state(10, 10, false, over_att).err(),
        Some(DurabilityError::BudgetOutOfBounds)
    );
    let mut over_cand = KeyState::new();
    over_cand.candidates = CANDIDATES + 1;
    assert_eq!(
        recover_state(10, 10, false, over_cand).err(),
        Some(DurabilityError::BudgetOutOfBounds)
    );
}

#[test]
fn wal_record_codec_frame_and_replay() {
    // 1. Codec roundtrip for all 4 WalRecord variants
    let records = [
        WalRecord::Begin {
            attempts_delta: 1,
            cand_delta: 1024,
            mode: signing_mode_to_u8(SigningMode::Hybrid),
            l: 1,
            c: 2,
        },
        WalRecord::Prefix {
            l: 1,
            pv_lo: 0x0123_4567_89ab_cdef,
            pv_hi: 2,
        },
        WalRecord::WotsClaim {
            layer: 3,
            tree: 0xfedc_ba98_7654_3210,
            leaf: 99,
            root: [0x5au8; 32],
        },
        WalRecord::MacAbort,
    ];
    for rec in &records {
        let enc = encode_wal_record(rec);
        assert_eq!(enc.len(), WAL_RECORD_LEN);
        assert_eq!(decode_wal_record(&enc), Ok(*rec));
    }

    // Unknown tag and non-zero canonical padding are rejected fail-closed
    let mut bad_tag = encode_wal_record(&WalRecord::MacAbort);
    bad_tag[0] = 99;
    assert_eq!(
        decode_wal_record(&bad_tag),
        Err(DurabilityError::InvalidWalRecord)
    );
    let mut bad_pad = encode_wal_record(&WalRecord::MacAbort);
    bad_pad[47] = 1;
    assert_eq!(
        decode_wal_record(&bad_pad),
        Err(DurabilityError::InvalidWalRecord)
    );
    let mut bad_begin_pad = encode_wal_record(&records[0]);
    bad_begin_pad[20] = 0x80;
    assert_eq!(
        decode_wal_record(&bad_begin_pad),
        Err(DurabilityError::InvalidWalRecord)
    );

    // 2. Frame integrity checksum catches any single bit flip
    let frame = encode_wal_frame(1, &records[2]);
    assert_eq!(frame.len(), WAL_FRAME_LEN);
    assert_eq!(decode_wal_frame(&frame), Ok((1, records[2])));
    let mut flipped = frame;
    flipped[15] ^= 1;
    assert_eq!(decode_wal_frame(&flipped), Err(DurabilityError::CorruptWal));

    // 3. WAL replay preserves WOTS+ uniqueness and rejects rollback/truncation/gaps
    let mut wal = encode_wal_header().to_vec();
    assert_eq!(wal.len(), WAL_HEADER_LEN);
    wal.extend_from_slice(&encode_wal_frame(1, &records[0]));
    wal.extend_from_slice(&encode_wal_frame(2, &records[1]));
    wal.extend_from_slice(&encode_wal_frame(3, &records[2]));

    assert_eq!(
        replay_wal(&wal, 4).err(),
        Some(DurabilityError::RollbackDetected)
    );
    assert_eq!(
        replay_wal(&wal[..wal.len() - 1], 0).err(),
        Some(DurabilityError::TruncatedWal)
    );
    let mut with_gap = encode_wal_header().to_vec();
    with_gap.extend_from_slice(&encode_wal_frame(2, &records[0]));
    assert_eq!(
        replay_wal(&with_gap, 0).err(),
        Some(DurabilityError::CorruptWal)
    );

    let (rev, mut st) = replay_wal(&wal, 3).unwrap();
    assert_eq!(rev, 3);
    assert_eq!(
        apply_wal_record(
            &mut st,
            &WalRecord::WotsClaim {
                layer: 3,
                tree: 0xfedc_ba98_7654_3210,
                leaf: 99,
                root: [0xa5u8; 32],
            }
        ),
        Err(WAL_ERR_WOTS_ROOT_CONFLICT)
    );
    assert_eq!(apply_wal_record(&mut st, &records[2]), Ok(()));

    // 4. Applying MAX_MAC_ABORTS MacAbort records retires the key permanently
    for _ in 0..MAX_MAC_ABORTS {
        assert_eq!(apply_wal_record(&mut st, &WalRecord::MacAbort), Ok(()));
    }
    assert!(st.is_retired());
    assert_eq!(
        apply_wal_record(&mut st, &records[0]),
        Err(WAL_ERR_KEY_RETIRED)
    );
    assert_eq!(
        apply_wal_record(&mut st, &records[1]),
        Err(WAL_ERR_KEY_RETIRED)
    );
    assert_eq!(
        apply_wal_record(&mut st, &records[2]),
        Err(WAL_ERR_KEY_RETIRED)
    );
}
