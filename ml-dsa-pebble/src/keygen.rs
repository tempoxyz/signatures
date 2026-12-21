//! Key generation: trusted dealer (Alg. 8) and hardened commit-reveal DKG.
//!
//! DKG invariants enforced here (and driven by `ml_dsa_pebble_core::dkg_fsm`):
//! 1. Rejects unverified singleton / N-of-N DKG (`|I| = N - T + 1 < 2`) without a trusted dealer or ZKPoK.
//! 2. Full DKG commitment domain binding:
//!    `(domain, dkg_sid, level, N, T, participants, rho, subset_mask, sender, payload)`.
//! 3. Joint commit-reveal seed among ALL members of subset `I` (`|I| >= 2`), eliminating leader bias.
//! 4. Echo verification of BOTH `pk` AND `t0` agreement across all `N` parties.

use crate::fips204::{
    IPoly, Poly, expand_a, hash_tr, mat_vec, pk_encode, vec_add, vec_power2round,
};
use crate::gauss::seeded_shake_rng;
use crate::hash::{H, h_dkg_bound};
use crate::msg::{dec_vec, enc_t0, enc_vec, vec_bytes};
use crate::net::Net;
use crate::params::ApprovedParams;
use crate::poly::{add_i_assign, vec_to_mod, zeroize_ipoly_slice, zeroize_poly_slice};
use crate::{Abort, Res, abort};
use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit,
    aead::{Aead, Payload},
};
use ctutils::CtEq;
use ml_dsa_pebble_core::checks::ct_eq_32;
use ml_dsa_pebble_core::dkg_fsm::{
    ComplaintVerdict, dkg_advance_echo_verify, dkg_advance_rho_cmt, dkg_advance_rho_reveal,
    dkg_advance_subset_seed_cmt, dkg_advance_subset_seed_reveal, dkg_advance_t_reveal, dkg_new,
    dkg_resolve_subset_complaint, dkg_subset_echo_ok,
};
use ml_dsa_pebble_core::rss::share_subsets;
use rand::{RngCore, TryRngCore};
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use std::fs::{File, OpenOptions};
use std::io::{self, Read as IoRead, Write as IoWrite};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

/// One party's long-term key share; secret shares are zeroized on drop.
#[derive(Clone)]
pub struct KeyShare {
    pub i: usize,
    pub rho: [u8; 32],
    pub pk: Vec<u8>,
    pub tr: [u8; 64],
    pub t0: Vec<Poly>,
    pub(crate) shares: Vec<(u32, Vec<IPoly>)>,
}

impl Zeroize for KeyShare {
    fn zeroize(&mut self) {
        for (mask, vec_s) in self.shares.iter_mut() {
            mask.zeroize();
            zeroize_ipoly_slice(vec_s);
        }
        self.shares.clear();
        for p in self.t0.iter_mut() {
            p.zeroize();
        }
        self.rho.zeroize();
        self.tr.zeroize();
    }
}

impl Drop for KeyShare {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for KeyShare {}

const KEYSHARE_MAGIC: &[u8; 8] = b"PEBKS001";
const KEYSHARE_VERSION: u32 = 1;
const KEYSHARE_HEADER_LEN: usize = 8 + 4 + 12; // magic || version || nonce
const KEYSHARE_MAX_FILE_BYTES: usize = 16 * 1024 * 1024;

fn derive_keyshare_aead_key(
    wrapping_key: &[u8; 32],
    header: &[u8; KEYSHARE_HEADER_LEN],
) -> Zeroizing<[u8; 32]> {
    let mut shake = Shake256::default();
    shake.update(b"pebble/keyshare-aead-key/v1");
    shake.update(wrapping_key);
    shake.update(header);
    let mut subkey = Zeroizing::new([0u8; 32]);
    shake.finalize_xof().read(&mut *subkey);
    subkey
}

fn invalid_keyshare(msg: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg)
}

impl KeyShare {
    #[cfg(feature = "test-utils")]
    pub fn shares(&self) -> &[(u32, Vec<IPoly>)] {
        &self.shares
    }

    fn encode_plaintext(&self) -> io::Result<Zeroizing<Vec<u8>>> {
        let mut pt = Zeroizing::new(Vec::new());
        pt.extend_from_slice(&(self.i as u64).to_le_bytes());
        pt.extend_from_slice(&self.rho);
        let pk_len = u32::try_from(self.pk.len()).map_err(|_| invalid_keyshare("pk too large"))?;
        pt.extend_from_slice(&pk_len.to_le_bytes());
        pt.extend_from_slice(&self.pk);
        pt.extend_from_slice(&self.tr);
        let t0_k = u32::try_from(self.t0.len()).map_err(|_| invalid_keyshare("t0 too large"))?;
        pt.extend_from_slice(&t0_k.to_le_bytes());
        let t0_enc = Zeroizing::new(enc_vec(&self.t0));
        pt.extend_from_slice(&t0_enc);
        let num_shares =
            u32::try_from(self.shares.len()).map_err(|_| invalid_keyshare("too many shares"))?;
        pt.extend_from_slice(&num_shares.to_le_bytes());
        for (mask, polys) in &self.shares {
            pt.extend_from_slice(&mask.to_le_bytes());
            let num_polys =
                u32::try_from(polys.len()).map_err(|_| invalid_keyshare("share too large"))?;
            pt.extend_from_slice(&num_polys.to_le_bytes());
            for poly in polys {
                for &coeff in poly {
                    pt.extend_from_slice(&coeff.to_le_bytes());
                }
            }
        }
        Ok(pt)
    }

    fn decode_plaintext(pt: &[u8]) -> io::Result<Self> {
        let mut off = 0usize;
        let take = |off: &mut usize, n: usize| -> io::Result<&[u8]> {
            let end = off
                .checked_add(n)
                .ok_or_else(|| invalid_keyshare("length overflow"))?;
            if end > pt.len() {
                return Err(invalid_keyshare("truncated keyshare plaintext"));
            }
            let slice = &pt[*off..end];
            *off = end;
            Ok(slice)
        };
        let i = u64::from_le_bytes(take(&mut off, 8)?.try_into().unwrap()) as usize;
        let rho: [u8; 32] = take(&mut off, 32)?.try_into().unwrap();
        let pk_len = u32::from_le_bytes(take(&mut off, 4)?.try_into().unwrap()) as usize;
        let pk = take(&mut off, pk_len)?.to_vec();
        let tr: [u8; 64] = take(&mut off, 64)?.try_into().unwrap();
        let t0_k = u32::from_le_bytes(take(&mut off, 4)?.try_into().unwrap()) as usize;
        let t0_len = vec_bytes(t0_k);
        let t0_raw = take(&mut off, t0_len)?;
        let t0 = dec_vec(t0_raw, t0_k).ok_or_else(|| invalid_keyshare("invalid t0 encoding"))?;
        let num_shares = u32::from_le_bytes(take(&mut off, 4)?.try_into().unwrap()) as usize;
        if num_shares > 1024 {
            return Err(invalid_keyshare("excessive share count"));
        }
        let mut shares = Vec::with_capacity(num_shares);
        for _ in 0..num_shares {
            let mask = u32::from_le_bytes(take(&mut off, 4)?.try_into().unwrap());
            let num_polys = u32::from_le_bytes(take(&mut off, 4)?.try_into().unwrap()) as usize;
            if num_polys > 64 {
                return Err(invalid_keyshare("excessive polynomial count"));
            }
            let mut polys = Vec::with_capacity(num_polys);
            for _ in 0..num_polys {
                let mut poly = [0i32; 256];
                for c in poly.iter_mut() {
                    *c = i32::from_le_bytes(take(&mut off, 4)?.try_into().unwrap());
                }
                polys.push(poly);
            }
            shares.push((mask, polys));
        }
        if off != pt.len() {
            return Err(invalid_keyshare("trailing bytes in keyshare plaintext"));
        }
        if pk.get(..32) != Some(&rho[..]) || !hash_tr(&pk).ct_eq(&tr).to_bool() {
            return Err(invalid_keyshare(
                "keyshare pk/rho/tr consistency check failed",
            ));
        }
        Ok(Self {
            i,
            rho,
            pk,
            tr,
            t0,
            shares,
        })
    }

    /// Persist this `KeyShare` using ChaCha20-Poly1305 AEAD (SHAKE256 subkey KDF + OS 96-bit
    /// nonce + authenticated header), written atomically via sibling temp file with `0o600` mode.
    pub fn save_encrypted(&self, path: impl AsRef<Path>, key: &[u8; 32]) -> io::Result<()> {
        let path = path.as_ref();
        let mut nonce = [0u8; 12];
        rand::rngs::OsRng
            .try_fill_bytes(&mut nonce)
            .map_err(io::Error::other)?;
        let mut header = [0u8; KEYSHARE_HEADER_LEN];
        header[0..8].copy_from_slice(KEYSHARE_MAGIC);
        header[8..12].copy_from_slice(&KEYSHARE_VERSION.to_le_bytes());
        header[12..24].copy_from_slice(&nonce);

        let subkey = derive_keyshare_aead_key(key, &header);
        let pt = self.encode_plaintext()?;
        let cipher = ChaCha20Poly1305::new((&*subkey).into());
        let ct = cipher
            .encrypt(
                (&nonce).into(),
                Payload {
                    msg: &pt,
                    aad: &header,
                },
            )
            .map_err(|_| invalid_keyshare("keyshare encryption failed"))?;

        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let mut rand_suffix = [0u8; 8];
        rand::rngs::OsRng
            .try_fill_bytes(&mut rand_suffix)
            .map_err(io::Error::other)?;
        let suffix_u64 = u64::from_le_bytes(rand_suffix);
        let file_name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("keyshare");
        let tmp_path = parent.join(format!(".{file_name}.tmp-{suffix_u64:016x}"));

        let write_res = (|| -> io::Result<()> {
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .custom_flags(libc::O_NOFOLLOW)
                .open(&tmp_path)?;
            file.write_all(&header)?;
            file.write_all(&ct)?;
            file.sync_all()?;
            drop(file);
            std::fs::rename(&tmp_path, path)?;
            File::open(parent)?.sync_all()?;
            Ok(())
        })();
        if write_res.is_err() {
            let _ = std::fs::remove_file(&tmp_path);
        }
        write_res
    }

    /// Load and authenticate an encrypted `KeyShare` written by `KeyShare::save_encrypted`.
    pub fn load_encrypted(path: impl AsRef<Path>, key: &[u8; 32]) -> io::Result<Self> {
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW)
            .open(path.as_ref())?;
        let mut raw = Vec::new();
        file.take((KEYSHARE_MAX_FILE_BYTES + 1) as u64)
            .read_to_end(&mut raw)?;
        if raw.len() > KEYSHARE_MAX_FILE_BYTES || raw.len() < KEYSHARE_HEADER_LEN + 16 {
            return Err(invalid_keyshare("invalid encrypted keyshare file size"));
        }
        let header: [u8; KEYSHARE_HEADER_LEN] = raw[..KEYSHARE_HEADER_LEN].try_into().unwrap();
        if &header[0..8] != KEYSHARE_MAGIC {
            return Err(invalid_keyshare("invalid keyshare magic"));
        }
        let version = u32::from_le_bytes(header[8..12].try_into().unwrap());
        if version != KEYSHARE_VERSION {
            return Err(invalid_keyshare("unsupported keyshare version"));
        }
        let nonce: [u8; 12] = header[12..24].try_into().unwrap();
        let subkey = derive_keyshare_aead_key(key, &header);
        let cipher = ChaCha20Poly1305::new((&*subkey).into());
        let pt = Zeroizing::new(
            cipher
                .decrypt(
                    (&nonce).into(),
                    Payload {
                        msg: &raw[KEYSHARE_HEADER_LEN..],
                        aad: &header,
                    },
                )
                .map_err(|_| invalid_keyshare("keyshare authentication failed"))?,
        );
        Self::decode_plaintext(&pt)
    }
}

/// `eta`-bounded uniform coefficients by rejection on `bitlen(2 eta)` bits.
pub fn sample_eta<R: RngCore + ?Sized>(rng: &mut R, eta: u32, len: usize) -> Vec<IPoly> {
    let bits = 32 - (2 * eta).leading_zeros();
    let mask = (1u32 << bits) - 1;
    (0..len)
        .map(|_| {
            let mut p = [0i32; 256];
            for c in p.iter_mut() {
                loop {
                    let v = rng.next_u32() & mask;
                    if v <= 2 * eta {
                        *c = v as i32 - eta as i32;
                        break;
                    }
                }
            }
            p
        })
        .collect()
}

/// `A s_1 + s_2 mod q`.
pub fn t_of(p: &ApprovedParams, a_hat: &[Poly], s: &[IPoly]) -> Vec<Poly> {
    let (k, l) = (p.k(), p.l());
    let sm = Zeroizing::new(vec_to_mod(s));
    vec_add(&mat_vec(a_hat, &sm[..l], k, l), &sm[l..])
}

fn finish(p: &ApprovedParams, rho: [u8; 32], t: &[Poly]) -> (Vec<u8>, [u8; 64], Vec<Poly>) {
    let core = p.core();
    let (t1, t0) = vec_power2round(t);
    let pk = pk_encode(&core, &rho, &t1);
    let tr = hash_tr(&pk);
    (pk, tr, t0)
}

fn shares_of(i: usize, all: &[(u32, Vec<IPoly>)]) -> Vec<(u32, Vec<IPoly>)> {
    all.iter()
        .filter(|(m, _)| (m >> i) & 1 == 1)
        .cloned()
        .collect()
}

/// `Pebble.KeyGen` (Alg. 8): trusted dealer.
pub fn dealer<R: RngCore + ?Sized>(p: &ApprovedParams, rng: &mut R) -> (Vec<u8>, Vec<KeyShare>) {
    let (k, l) = (p.k(), p.l());
    let mut rho = [0u8; 32];
    rng.fill_bytes(&mut rho);
    let a_hat = expand_a(&rho, k, l);
    let subsets = share_subsets(p.n() as u32, p.t() as u32);
    let mut all: Vec<(u32, Vec<IPoly>)> = subsets
        .iter()
        .map(|&m| (m, sample_eta(rng, p.eta(), l + k)))
        .collect();
    let mut s = Zeroizing::new(vec![[0i32; 256]; l + k]);
    for (_, si) in &all {
        add_i_assign(&mut s, si);
    }
    let t = Zeroizing::new(t_of(p, &a_hat, &s));
    drop(s);
    let (pk, tr, t0_raw) = finish(p, rho, &t);
    let t0 = Zeroizing::new(t0_raw);
    let keys = (0..p.n())
        .map(|i| KeyShare {
            i,
            rho,
            pk: pk.clone(),
            tr,
            t0: (*t0).clone(),
            shares: shares_of(i, &all),
        })
        .collect();
    for (_, si) in all.iter_mut() {
        zeroize_ipoly_slice(si);
    }
    (pk, keys)
}

fn subset_members(mask: u32, n: usize) -> Vec<usize> {
    (0..n).filter(|&i| (mask >> i) & 1 == 1).collect()
}

/// Hardened 6-round commit-reveal DKG:
/// - Rejects singleton / N-of-N (`|I| < 2`) without trusted dealer or ZKPoK via `dkg_fsm::dkg_new`.
/// - Domain-binds every commitment to `(domain, dkg_sid, level, N, T, participants, rho, subset_mask, sender)`.
/// - Joint commit-reveal seed among ALL members of every subset `I` (`|I| >= 2`) eliminating leader bias.
/// - Final echo round checks BOTH `pk` AND `t0` agreement across all `N` parties.
pub fn dkg<R: RngCore>(
    p: &ApprovedParams,
    dkg_sid: &[u8; 32],
    net: &mut Net,
    rngs: &mut [R],
) -> Res<(Vec<u8>, Vec<KeyShare>)> {
    let (k, l, n, t_thr, level) = (p.k(), p.l(), p.n(), p.t(), p.level());
    if rngs.len() != n {
        return abort(usize::MAX, "wrong number of DKG RNGs");
    }
    // Reject singleton and N-of-N DKG (|I| = N - T + 1 < 2) without a trusted dealer or ZKPoK.
    let mut fsm = dkg_new(level, n as u32, t_thr as u32).ok_or(Abort {
        by: usize::MAX,
        what: "DKG requires |I| = N - T + 1 >= 2 (singleton/N-of-N DKG rejected without trusted dealer or ZKPoK)",
    })?;
    let participants: u32 = (1u32 << n) - 1;
    let zero_rho = [0u8; 32];
    net.set_phase("dkg");

    // RAII scrubber ensuring all intermediate DKG secret shares are zeroized on any early abort.
    struct ZeroizingMine(Vec<Vec<(u32, Vec<IPoly>)>>);
    impl Drop for ZeroizingMine {
        fn drop(&mut self) {
            for party_shares in self.0.iter_mut() {
                for (mask, polys) in party_shares.iter_mut() {
                    mask.zeroize();
                    zeroize_ipoly_slice(polys);
                }
            }
        }
    }

    // Round 1: every party commits to its rho seed share.
    net.set_round(1);
    let rho_seeds = Zeroizing::new(
        rngs.iter_mut()
            .map(|r| {
                let mut s = [0u8; 32];
                r.fill_bytes(&mut s);
                s
            })
            .collect::<Vec<[u8; 32]>>(),
    );
    let rho_cmts: Vec<[u8; 32]> = (0..n)
        .map(|i| {
            h_dkg_bound(
                b"rho-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &zero_rho,
                0,
                i,
                &rho_seeds[i],
            )
        })
        .collect();
    let mut seen_rho_cmt = vec![vec![[0u8; 32]; n]; n];
    for (i, &cmt) in rho_cmts.iter().enumerate().take(n) {
        for (j, seen_j) in seen_rho_cmt.iter_mut().enumerate().take(n) {
            seen_j[i] = if i == j {
                cmt
            } else {
                net.send(i, j, "dkg-rho-cmt", cmt.to_vec())?
                    .try_into()
                    .map_err(|_| Abort {
                        by: i,
                        what: "bad DKG rho commitment",
                    })?
            };
        }
    }
    fsm = dkg_advance_rho_cmt(fsm, n as u32).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM rho-commit transition failed",
    })?;

    // Round 2: reveal rho seed shares and derive joint rho.
    net.set_round(2);
    let mut rhos = vec![[0u8; 32]; n];
    for i in 0..n {
        let mut seen = Zeroizing::new(vec![[0u8; 32]; n]);
        for j in 0..n {
            seen[j] = if i == j {
                rho_seeds[j]
            } else {
                let raw = Zeroizing::new(net.send(j, i, "dkg-rho-rev", rho_seeds[j].to_vec())?);
                raw.as_slice().try_into().map_err(|_| Abort {
                    by: j,
                    what: "bad DKG rho seed",
                })?
            };
            let expect = h_dkg_bound(
                b"rho-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &zero_rho,
                0,
                j,
                &seen[j],
            );
            if !ct_eq_32(&expect, &seen_rho_cmt[i][j]) {
                return abort(j, "DKG rho seed does not open its commitment");
            }
        }
        let mut h = H::new(b"pebble/dkg-rho/v2")
            .field(dkg_sid)
            .u64(level as u64)
            .u64(n as u64)
            .u64(t_thr as u64)
            .u64(participants as u64);
        for s in seen.iter() {
            h = h.field(s);
        }
        rhos[i] = h.out();
    }
    drop(rho_seeds);
    fsm = dkg_advance_rho_reveal(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM rho-reveal transition failed",
    })?;

    // Round 3: joint commit-reveal seed among ALL members of every subset I (|I| >= 2).
    // Broadcast every member's seed commitment to ALL N parties and echo the per-subset
    // commitment digest so every party shares an identical, authenticated commitment view.
    let subsets = share_subsets(n as u32, t_thr as u32);
    let num_sub = subsets.len();
    net.set_round(3);
    // sub_seeds[si][member_pos] = 32-byte secret contribution from that member of subset I.
    let mut sub_seeds: Vec<Zeroizing<Vec<[u8; 32]>>> = Vec::with_capacity(num_sub);
    // seen_sub_cmt[receiver][si][member_pos]
    let mut seen_sub_cmt: Vec<Vec<Vec<[u8; 32]>>> = vec![vec![Vec::new(); num_sub]; n];
    for (si, &mask) in subsets.iter().enumerate() {
        let mems = subset_members(mask, n);
        debug_assert!(mems.len() >= 2);
        let mut s_vec = Zeroizing::new(Vec::with_capacity(mems.len()));
        let mut c_vec = Vec::with_capacity(mems.len());
        for &m_id in &mems {
            let mut seed = Zeroizing::new([0u8; 32]);
            rngs[m_id].fill_bytes(&mut *seed);
            let cmt = h_dkg_bound(
                b"subset-seed-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[m_id],
                mask,
                m_id,
                &*seed,
            );
            s_vec.push(*seed);
            c_vec.push(cmt);
        }
        for (recv, seen_recv) in seen_sub_cmt.iter_mut().enumerate().take(n) {
            let mut rec_cmts = Vec::with_capacity(mems.len());
            for (pos, &sender) in mems.iter().enumerate() {
                let c = if sender == recv {
                    c_vec[pos]
                } else {
                    net.send(sender, recv, "dkg-sub-seed-cmt", c_vec[pos].to_vec())?
                        .try_into()
                        .map_err(|_| Abort {
                            by: sender,
                            what: "bad subset seed commitment",
                        })?
                };
                rec_cmts.push(c);
            }
            seen_recv[si] = rec_cmts;
        }
        // Per-subset commitment echo across all N parties to detect commitment equivocation.
        let sub_echo: Vec<[u8; 32]> = (0..n)
            .map(|j| {
                let mut flat = Vec::with_capacity(seen_sub_cmt[j][si].len() * 32);
                for c in &seen_sub_cmt[j][si] {
                    flat.extend_from_slice(c);
                }
                h_dkg_bound(
                    b"subset-seed-echo",
                    dkg_sid,
                    level,
                    n as u32,
                    t_thr as u32,
                    participants,
                    &rhos[j],
                    mask,
                    0,
                    &flat,
                )
            })
            .collect();
        for (sender, &echo_s) in sub_echo.iter().enumerate().take(n) {
            for (recv, &echo_r) in sub_echo.iter().enumerate().take(n) {
                let got: [u8; 32] = if sender == recv {
                    echo_s
                } else {
                    net.send(sender, recv, "dkg-sub-seed-echo", echo_s.to_vec())?
                        .try_into()
                        .map_err(|_| Abort {
                            by: sender,
                            what: "bad subset seed echo digest",
                        })?
                };
                if !dkg_subset_echo_ok(ct_eq_32(&got, &echo_r), true, true) {
                    return abort(usize::MAX, "DKG subset seed commitment echo mismatch");
                }
            }
        }
        sub_seeds.push(s_vec);
    }
    fsm = dkg_advance_subset_seed_cmt(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM subset-seed-commit transition failed",
    })?;

    // Round 4: members of I reveal their seed shares privately over EncryptedChannel,
    // verify ALL member commitments, derive unbiased joint s_I, and broadcast commitment to t_I.
    net.set_round(4);
    let mut mine = ZeroizingMine(vec![Vec::new(); n]);
    // verified_seeds[member][si] holds the verified seed tuple for verifiable complaint resolution
    // if Round 5 reveals conflicting t_I values; scrubbed immediately after Round 5.
    type SubsetSeeds = Zeroizing<Vec<[u8; 32]>>;
    let mut verified_seeds: Vec<Vec<Option<SubsetSeeds>>> = vec![vec![None; num_sub]; n];
    // computed_t[si][member_pos] = t_I computed by that member of I
    let mut computed_t: Vec<Vec<Vec<Poly>>> = Vec::with_capacity(num_sub);
    // seen_t_cmt[receiver][si][member_pos]
    let mut seen_t_cmt: Vec<Vec<Vec<[u8; 32]>>> = vec![vec![Vec::new(); num_sub]; n];

    for (si, &mask) in subsets.iter().enumerate() {
        let mems = subset_members(mask, n);
        let mut t_by_member = Vec::with_capacity(mems.len());
        let mut t_cmts_by_member = Vec::with_capacity(mems.len());

        for &recv in &mems {
            let mut revealed = Zeroizing::new(Vec::with_capacity(mems.len()));
            for (pos, &sender) in mems.iter().enumerate() {
                let seed: [u8; 32] = if sender == recv {
                    sub_seeds[si][pos]
                } else {
                    let raw = Zeroizing::new(net.send(
                        sender,
                        recv,
                        "dkg-sub-seed-rev",
                        sub_seeds[si][pos].to_vec(),
                    )?);
                    raw.as_slice().try_into().map_err(|_| Abort {
                        by: sender,
                        what: "bad subset seed reveal",
                    })?
                };
                let expect = h_dkg_bound(
                    b"subset-seed-cmt",
                    dkg_sid,
                    level,
                    n as u32,
                    t_thr as u32,
                    participants,
                    &rhos[recv],
                    mask,
                    sender,
                    &seed,
                );
                if !ct_eq_32(&expect, &seen_sub_cmt[recv][si][pos]) {
                    return abort(sender, "subset seed does not open its commitment");
                }
                revealed.push(seed);
            }
            let mut h = H::new(b"pebble/dkg-subset-seed/v2")
                .field(dkg_sid)
                .u64(level as u64)
                .u64(n as u64)
                .u64(t_thr as u32 as u64)
                .u64(participants as u64)
                .field(&rhos[recv])
                .u64(mask as u64);
            for s in revealed.iter() {
                h = h.field(s);
            }
            let joint_seed = Zeroizing::new(h.out::<32>());
            let mut sub_rng = seeded_shake_rng(b"pebble/dkg-share-eta/v2", &*joint_seed);
            let s_i = sample_eta(&mut sub_rng, p.eta(), l + k);
            let a_hat = expand_a(&rhos[recv], k, l);
            let t_i = t_of(p, &a_hat, &s_i);
            let t_cmt = h_dkg_bound(
                b"t-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[recv],
                mask,
                recv,
                &enc_vec(&t_i),
            );
            verified_seeds[recv][si] = Some(revealed);
            mine.0[recv].push((mask, s_i));
            t_by_member.push(t_i);
            t_cmts_by_member.push(t_cmt);
        }

        // Broadcast every member's t_I commitment to ALL N parties.
        for (j, seen_j) in seen_t_cmt.iter_mut().enumerate().take(n) {
            let mut rec_t_cmts = Vec::with_capacity(mems.len());
            for (pos, &sender) in mems.iter().enumerate() {
                let c = if j == sender {
                    t_cmts_by_member[pos]
                } else {
                    net.send(sender, j, "dkg-t-cmt", t_cmts_by_member[pos].to_vec())?
                        .try_into()
                        .map_err(|_| Abort {
                            by: sender,
                            what: "bad t_I commitment",
                        })?
                };
                rec_t_cmts.push(c);
            }
            seen_j[si] = rec_t_cmts;
        }
        computed_t.push(t_by_member);
    }
    drop(sub_seeds);
    fsm = dkg_advance_subset_seed_reveal(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM subset-seed-reveal transition failed",
    })?;

    // Round 5: EVERY member of subset I broadcasts its own t_I reveal.
    // Every party verifies each member's reveal against that member's OWN Round-4 commitment,
    // checks subset agreement, and resolves any disagreement via verifiable seed complaint
    // attribution so a subset leader cannot frame an honest member.
    net.set_round(5);
    let mut t_rev: Vec<Vec<Vec<Poly>>> = vec![Vec::with_capacity(num_sub); n];
    for (si, &mask) in subsets.iter().enumerate() {
        let mems = subset_members(mask, n);
        let lead = mems[0];
        let mem_bytes: Vec<Vec<u8>> = computed_t[si].iter().map(|tv| enc_vec(tv)).collect();
        for j in 0..n {
            let mut t_by_mem: Vec<Vec<Poly>> = Vec::with_capacity(mems.len());
            for (pos, &member) in mems.iter().enumerate() {
                let tm = if j == member {
                    computed_t[si][pos].clone()
                } else {
                    match dec_vec(
                        &net.send(member, j, "dkg-t-rev", mem_bytes[pos].clone())?,
                        k,
                    ) {
                        Some(x) => x,
                        None => return abort(member, "malformed t_I reveal"),
                    }
                };
                let tm_bytes = enc_vec(&tm);
                let expect = h_dkg_bound(
                    b"t-cmt",
                    dkg_sid,
                    level,
                    n as u32,
                    t_thr as u32,
                    participants,
                    &rhos[j],
                    mask,
                    member,
                    &tm_bytes,
                );
                if !ct_eq_32(&expect, &seen_t_cmt[j][si][pos]) {
                    return abort(member, "t_I does not open own commitment");
                }
                t_by_mem.push(tm);
            }

            // Check that every member of I revealed the exact same t_I; on disagreement,
            // resolve fault verifiably from the committed Round-3 seeds.
            for (pos, &member) in mems.iter().enumerate().skip(1) {
                let agree = t_by_mem[pos] == t_by_mem[0];
                if !dkg_subset_echo_ok(true, true, agree) {
                    let candidate_seeds = verified_seeds[member][si]
                        .as_deref()
                        .or_else(|| verified_seeds[lead][si].as_deref());
                    let mut seeds_open = false;
                    let mut t_expected: Option<Vec<Poly>> = None;
                    if let Some(seeds) = candidate_seeds
                        && seeds.len() == mems.len()
                    {
                        seeds_open = mems.iter().enumerate().all(|(p_idx, &m_id)| {
                            let exp_c = h_dkg_bound(
                                b"subset-seed-cmt",
                                dkg_sid,
                                level,
                                n as u32,
                                t_thr as u32,
                                participants,
                                &rhos[j],
                                mask,
                                m_id,
                                &seeds[p_idx],
                            );
                            ct_eq_32(&exp_c, &seen_sub_cmt[j][si][p_idx])
                        });
                        if seeds_open {
                            let mut h = H::new(b"pebble/dkg-subset-seed/v2")
                                .field(dkg_sid)
                                .u64(level as u64)
                                .u64(n as u64)
                                .u64(t_thr as u32 as u64)
                                .u64(participants as u64)
                                .field(&rhos[j])
                                .u64(mask as u64);
                            for s in seeds {
                                h = h.field(s);
                            }
                            let joint_seed = Zeroizing::new(h.out::<32>());
                            let mut sub_rng =
                                seeded_shake_rng(b"pebble/dkg-share-eta/v2", &*joint_seed);
                            let s_exp = Zeroizing::new(sample_eta(&mut sub_rng, p.eta(), l + k));
                            let a_hat = expand_a(&rhos[j], k, l);
                            t_expected = Some(t_of(p, &a_hat, &s_exp));
                        }
                    }
                    let leader_ok = t_expected.as_ref().is_some_and(|te| *te == t_by_mem[0]);
                    let member_ok = t_expected.as_ref().is_some_and(|te| *te == t_by_mem[pos]);
                    match dkg_resolve_subset_complaint(seeds_open, leader_ok, member_ok) {
                        ComplaintVerdict::BlameLeader => {
                            return abort(
                                lead,
                                "subset leader t_I inconsistent with committed seeds",
                            );
                        }
                        ComplaintVerdict::BlameMember => {
                            return abort(
                                member,
                                "subset member t_I inconsistent with committed seeds",
                            );
                        }
                        ComplaintVerdict::BlameBoth => {
                            return abort(lead, "subset members inconsistent with committed seeds");
                        }
                        ComplaintVerdict::InvalidComplaint => {
                            return abort(usize::MAX, "unverified subset complaint");
                        }
                        ComplaintVerdict::Consistent => {
                            return abort(usize::MAX, "subset t_I disagreement");
                        }
                    }
                }
            }

            // Members of I also verify t_I == A s_I locally.
            let tj = t_by_mem.swap_remove(0);
            if (mask >> j) & 1 == 1 {
                let a_hat = expand_a(&rhos[j], k, l);
                let s_local = &mine.0[j].iter().find(|(mm, _)| *mm == mask).unwrap().1;
                if t_of(p, &a_hat, s_local) != tj {
                    return abort(lead, "share inconsistent with t_I");
                }
            }
            t_rev[j].push(tj);
        }
    }
    drop(verified_seeds);
    fsm = dkg_advance_t_reveal(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM t-reveal transition failed",
    })?;

    // Compute (pk, tr, t0) per party.
    let mut party_pks = Vec::with_capacity(n);
    let mut party_trs = Vec::with_capacity(n);
    let mut party_t0s = Vec::with_capacity(n);
    for j in 0..n {
        let mut t_sum = vec![[0u32; 256]; k];
        for x in &t_rev[j] {
            t_sum = vec_add(&t_sum, x);
        }
        let (pk, tr, t0) = finish(p, rhos[j], &t_sum);
        party_pks.push(pk);
        party_trs.push(tr);
        party_t0s.push(t0);
    }

    // Round 6 (Echo): check BOTH pk AND t0 agreement across ALL N parties.
    net.set_round(6);
    let pk_echo_local: Vec<[u8; 32]> = (0..n)
        .map(|i| {
            h_dkg_bound(
                b"echo-pk",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[i],
                0,
                0, // sender-independent digest so all honest parties compute the exact same value
                &party_pks[i],
            )
        })
        .collect();
    let t0_echo_local: Vec<[u8; 32]> = (0..n)
        .map(|i| {
            let t0_enc = Zeroizing::new(enc_t0(&party_t0s[i]));
            h_dkg_bound(
                b"echo-t0",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[i],
                0,
                0,
                &t0_enc,
            )
        })
        .collect();

    for i in 0..n {
        let mut payload = Vec::with_capacity(64);
        payload.extend_from_slice(&pk_echo_local[i]);
        payload.extend_from_slice(&t0_echo_local[i]);
        for j in 0..n {
            let rec = if i == j {
                payload.clone()
            } else {
                net.send(i, j, "dkg-echo", payload.clone())?
            };
            if rec.len() != 64 {
                return abort(i, "malformed DKG echo message");
            }
            let rec_pk: [u8; 32] = rec[..32].try_into().unwrap();
            let rec_t0: [u8; 32] = rec[32..64].try_into().unwrap();
            let pk_ok = ct_eq_32(&rec_pk, &pk_echo_local[j]);
            let t0_ok = ct_eq_32(&rec_t0, &t0_echo_local[j]);
            if dkg_advance_echo_verify(fsm, pk_ok, t0_ok).is_none() {
                return abort(
                    i,
                    if !pk_ok {
                        "DKG echo pk disagreement"
                    } else {
                        "DKG echo t0 disagreement"
                    },
                );
            }
        }
    }
    let _completed = dkg_advance_echo_verify(fsm, true, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM echo completion failed",
    })?;

    let pk0 = party_pks[0].clone();
    let mut keys = Vec::with_capacity(n);
    for j in 0..n {
        keys.push(KeyShare {
            i: j,
            rho: rhos[j],
            pk: std::mem::take(&mut party_pks[j]),
            tr: party_trs[j],
            t0: std::mem::take(&mut party_t0s[j]),
            shares: std::mem::take(&mut mine.0[j]),
        });
    }
    for t0_rem in party_t0s.iter_mut() {
        zeroize_poly_slice(t0_rem);
    }
    Ok((pk0, keys))
}
