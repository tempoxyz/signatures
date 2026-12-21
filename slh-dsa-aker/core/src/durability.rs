//! Pure extractable durability FSM, canonical snapshot header/state codec, and crash/restart
//! recovery validation for `KeyState`.
//!
//! Written in the clean Charon+Aeneas Rust subset so that post-rename revision synchronization,
//! header codec roundtrip, rollback rejection, and WOTS+/retirement preservation across crash
//! and restart are formally verified directly on the extracted Rust source.
use crate::key_state::{
    layout_eq, mode_eq, mode_requires_cached_layers, wots_addr_eq, KeyState, KeyStateError,
    PrefixLayout, SigningMode, WotsAddress, WotsClaim, ATTEMPTS, CANDIDATES, MAX_MAC_ABORTS,
};
use crate::shake::Sponge;

/// 4-byte canonical snapshot magic prefix ("AKR1").
pub const SNAPSHOT_MAGIC: [u8; 4] = [0x41, 0x4b, 0x52, 0x31];

/// Fixed canonical snapshot header size in bytes.
pub const HEADER_LEN: usize = 64;

/// Maximum serialized length of a single WOTS+ root binding in bytes.
pub const MAX_WOTS_ROOT_LEN: usize = 256;

/// Outcome of a two-phase atomic rename + directory fsync commit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CommitOutcome {
    /// Failed before the atomic rename; on-disk revision remains unchanged.
    Uncommitted,
    /// Atomic rename succeeded (on-disk revision advanced by 1), but directory fsync failed.
    CommittedSyncFailed,
    /// Atomic rename and directory fsync both succeeded.
    Durable,
}

impl core::fmt::Debug for CommitOutcome {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            CommitOutcome::Uncommitted => f.write_str("Uncommitted"),
            CommitOutcome::CommittedSyncFailed => f.write_str("CommittedSyncFailed"),
            CommitOutcome::Durable => f.write_str("Durable"),
        }
    }
}

/// Errors produced by durability state transitions, snapshot decoding, and crash recovery.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DurabilityError {
    RevisionOverflow,
    RollbackDetected,
    InvalidMagic,
    TruncatedSnapshot,
    TrailingBytes,
    InvalidModeTag,
    InvalidLayoutFlag,
    InvalidRetiredFlag,
    BudgetOutOfBounds,
    CountOverflow,
    RootTooLong,
    InvalidWalRecord,
    TruncatedWal,
    CorruptWal,
}

impl core::fmt::Debug for DurabilityError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DurabilityError::RevisionOverflow => f.write_str("RevisionOverflow"),
            DurabilityError::RollbackDetected => f.write_str("RollbackDetected"),
            DurabilityError::InvalidMagic => f.write_str("InvalidMagic"),
            DurabilityError::TruncatedSnapshot => f.write_str("TruncatedSnapshot"),
            DurabilityError::TrailingBytes => f.write_str("TrailingBytes"),
            DurabilityError::InvalidModeTag => f.write_str("InvalidModeTag"),
            DurabilityError::InvalidLayoutFlag => f.write_str("InvalidLayoutFlag"),
            DurabilityError::InvalidRetiredFlag => f.write_str("InvalidRetiredFlag"),
            DurabilityError::BudgetOutOfBounds => f.write_str("BudgetOutOfBounds"),
            DurabilityError::CountOverflow => f.write_str("CountOverflow"),
            DurabilityError::RootTooLong => f.write_str("RootTooLong"),
            DurabilityError::InvalidWalRecord => f.write_str("InvalidWalRecord"),
            DurabilityError::TruncatedWal => f.write_str("TruncatedWal"),
            DurabilityError::CorruptWal => f.write_str("CorruptWal"),
        }
    }
}

/// Pure two-phase commit outcome handler.
///
/// - On `CommitOutcome::Uncommitted`, the rename never landed, so the revision stays `mem_rev`.
/// - On `CommitOutcome::CommittedSyncFailed` or `CommitOutcome::Durable`, the rename has landed
///   and advanced disk to `mem_rev + 1`, so this returns `mem_rev.checked_add(1)` (rejecting
///   `u64::MAX` with `None`), keeping in-memory and on-disk revisions equal.
pub fn apply_commit_outcome(mem_rev: u64, outcome: CommitOutcome) -> Option<u64> {
    match outcome {
        CommitOutcome::Uncommitted => Some(mem_rev),
        CommitOutcome::CommittedSyncFailed | CommitOutcome::Durable => mem_rev.checked_add(1),
    }
}

/// Stateful wrapper around `apply_commit_outcome` tracking the synchronized revision.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DurabilityFsm {
    pub revision: u64,
}

impl core::fmt::Debug for DurabilityFsm {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("DurabilityFsm")
    }
}

impl DurabilityFsm {
    pub fn new(revision: u64) -> DurabilityFsm {
        DurabilityFsm { revision }
    }

    pub fn apply(&mut self, outcome: CommitOutcome) -> Result<u64, DurabilityError> {
        match apply_commit_outcome(self.revision, outcome) {
            Some(next) => {
                self.revision = next;
                Ok(next)
            }
            None => Err(DurabilityError::RevisionOverflow),
        }
    }
}

/// Fixed-width prefix layout fields stored in a `SnapshotHeader`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HeaderLayout {
    pub l: u32,
    pub c: u32,
}

impl core::fmt::Debug for HeaderLayout {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HeaderLayout")
    }
}

/// Canonical fixed-size header for a persisted `(revision, KeyState)` snapshot.
#[derive(Clone, Copy)]
pub struct SnapshotHeader {
    pub revision: u64,
    pub mode: Option<SigningMode>,
    pub layout: Option<HeaderLayout>,
    pub retired: bool,
    pub attempts: u64,
    pub candidates: u128,
    pub mac_aborts: u64,
    pub prefix_count: u32,
    pub wots_count: u32,
}

impl PartialEq for SnapshotHeader {
    fn eq(&self, other: &Self) -> bool {
        let same_mode = match (self.mode, other.mode) {
            (None, None) => true,
            (Some(a), Some(b)) => mode_eq(a, b),
            _ => false,
        };
        let same_layout = match (self.layout, other.layout) {
            (None, None) => true,
            (Some(a), Some(b)) => a.l == b.l && a.c == b.c,
            _ => false,
        };
        self.revision == other.revision
            && same_mode
            && same_layout
            && self.retired == other.retired
            && self.attempts == other.attempts
            && self.candidates == other.candidates
            && self.mac_aborts == other.mac_aborts
            && self.prefix_count == other.prefix_count
            && self.wots_count == other.wots_count
    }
}

impl Eq for SnapshotHeader {}

impl core::fmt::Debug for SnapshotHeader {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SnapshotHeader")
    }
}

#[allow(clippy::too_many_arguments)]
fn read_u64_le(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8) -> u64 {
    (b0 as u64)
        | ((b1 as u64) << 8)
        | ((b2 as u64) << 16)
        | ((b3 as u64) << 24)
        | ((b4 as u64) << 32)
        | ((b5 as u64) << 40)
        | ((b6 as u64) << 48)
        | ((b7 as u64) << 56)
}

fn read_u32_le(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

fn read_u128_le(lo: u64, hi: u64) -> u128 {
    (lo as u128) | ((hi as u128) << 64)
}

fn push_u32_le(out: &mut Vec<u8>, v: u32) {
    out.push(v as u8);
    out.push((v >> 8) as u8);
    out.push((v >> 16) as u8);
    out.push((v >> 24) as u8);
}

fn push_u64_le(out: &mut Vec<u8>, v: u64) {
    out.push(v as u8);
    out.push((v >> 8) as u8);
    out.push((v >> 16) as u8);
    out.push((v >> 24) as u8);
    out.push((v >> 32) as u8);
    out.push((v >> 40) as u8);
    out.push((v >> 48) as u8);
    out.push((v >> 56) as u8);
}

/// Canonical fixed-64-byte serializer for `SnapshotHeader`.
pub fn encode_header(h: &SnapshotHeader) -> [u8; HEADER_LEN] {
    let mode_tag: u8 = match h.mode {
        None => 0,
        Some(SigningMode::Standard) => 1,
        Some(SigningMode::Cached) => 2,
        Some(SigningMode::Hybrid) => 3,
        Some(SigningMode::PrefixOts) => 4,
    };
    let (layout_flag, ll, lc): (u8, u32, u32) = match h.layout {
        None => (0, 0, 0),
        Some(x) => (1, x.l, x.c),
    };
    let retired_flag: u8 = if h.retired { 1 } else { 0 };
    let rev = h.revision;
    let att = h.attempts;
    let cand_lo = h.candidates as u64;
    let cand_hi = (h.candidates >> 64) as u64;
    let mac = h.mac_aborts;
    let pcnt = h.prefix_count;
    let wcnt = h.wots_count;
    [
        SNAPSHOT_MAGIC[0],
        SNAPSHOT_MAGIC[1],
        SNAPSHOT_MAGIC[2],
        SNAPSHOT_MAGIC[3],
        mode_tag,
        layout_flag,
        retired_flag,
        0u8,
        rev as u8,
        (rev >> 8) as u8,
        (rev >> 16) as u8,
        (rev >> 24) as u8,
        (rev >> 32) as u8,
        (rev >> 40) as u8,
        (rev >> 48) as u8,
        (rev >> 56) as u8,
        ll as u8,
        (ll >> 8) as u8,
        (ll >> 16) as u8,
        (ll >> 24) as u8,
        lc as u8,
        (lc >> 8) as u8,
        (lc >> 16) as u8,
        (lc >> 24) as u8,
        att as u8,
        (att >> 8) as u8,
        (att >> 16) as u8,
        (att >> 24) as u8,
        (att >> 32) as u8,
        (att >> 40) as u8,
        (att >> 48) as u8,
        (att >> 56) as u8,
        cand_lo as u8,
        (cand_lo >> 8) as u8,
        (cand_lo >> 16) as u8,
        (cand_lo >> 24) as u8,
        (cand_lo >> 32) as u8,
        (cand_lo >> 40) as u8,
        (cand_lo >> 48) as u8,
        (cand_lo >> 56) as u8,
        cand_hi as u8,
        (cand_hi >> 8) as u8,
        (cand_hi >> 16) as u8,
        (cand_hi >> 24) as u8,
        (cand_hi >> 32) as u8,
        (cand_hi >> 40) as u8,
        (cand_hi >> 48) as u8,
        (cand_hi >> 56) as u8,
        mac as u8,
        (mac >> 8) as u8,
        (mac >> 16) as u8,
        (mac >> 24) as u8,
        (mac >> 32) as u8,
        (mac >> 40) as u8,
        (mac >> 48) as u8,
        (mac >> 56) as u8,
        pcnt as u8,
        (pcnt >> 8) as u8,
        (pcnt >> 16) as u8,
        (pcnt >> 24) as u8,
        wcnt as u8,
        (wcnt >> 8) as u8,
        (wcnt >> 16) as u8,
        (wcnt >> 24) as u8,
    ]
}

fn decode_mode_tag(tag: u8) -> Result<Option<SigningMode>, DurabilityError> {
    match tag {
        0 => Ok(None),
        1 => Ok(Some(SigningMode::Standard)),
        2 => Ok(Some(SigningMode::Cached)),
        3 => Ok(Some(SigningMode::Hybrid)),
        4 => Ok(Some(SigningMode::PrefixOts)),
        _ => Err(DurabilityError::InvalidModeTag),
    }
}

fn decode_layout_tag(flag: u8, ll: u32, lc: u32) -> Result<Option<HeaderLayout>, DurabilityError> {
    match flag {
        0 => {
            if ll != 0 || lc != 0 {
                Err(DurabilityError::InvalidLayoutFlag)
            } else {
                Ok(None)
            }
        }
        1 => Ok(Some(HeaderLayout { l: ll, c: lc })),
        _ => Err(DurabilityError::InvalidLayoutFlag),
    }
}

fn decode_retired_tag(flag: u8) -> Result<bool, DurabilityError> {
    match flag {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(DurabilityError::InvalidRetiredFlag),
    }
}

/// Canonical fixed-64-byte deserializer for `SnapshotHeader`.
#[allow(clippy::question_mark)]
pub fn decode_header(buf: &[u8; HEADER_LEN]) -> Result<SnapshotHeader, DurabilityError> {
    if buf[0] != SNAPSHOT_MAGIC[0]
        || buf[1] != SNAPSHOT_MAGIC[1]
        || buf[2] != SNAPSHOT_MAGIC[2]
        || buf[3] != SNAPSHOT_MAGIC[3]
        || buf[7] != 0
    {
        return Err(DurabilityError::InvalidMagic);
    }
    let mode = match decode_mode_tag(buf[4]) {
        Ok(m) => m,
        Err(e) => return Err(e),
    };
    let ll = read_u32_le(buf[16], buf[17], buf[18], buf[19]);
    let lc = read_u32_le(buf[20], buf[21], buf[22], buf[23]);
    let layout = match decode_layout_tag(buf[5], ll, lc) {
        Ok(l) => l,
        Err(e) => return Err(e),
    };
    let retired = match decode_retired_tag(buf[6]) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let revision = read_u64_le(
        buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15],
    );
    let attempts = read_u64_le(
        buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31],
    );
    let cand_lo = read_u64_le(
        buf[32], buf[33], buf[34], buf[35], buf[36], buf[37], buf[38], buf[39],
    );
    let cand_hi = read_u64_le(
        buf[40], buf[41], buf[42], buf[43], buf[44], buf[45], buf[46], buf[47],
    );
    let candidates = read_u128_le(cand_lo, cand_hi);
    let mac_aborts = read_u64_le(
        buf[48], buf[49], buf[50], buf[51], buf[52], buf[53], buf[54], buf[55],
    );
    let prefix_count = read_u32_le(buf[56], buf[57], buf[58], buf[59]);
    let wots_count = read_u32_le(buf[60], buf[61], buf[62], buf[63]);
    Ok(SnapshotHeader {
        revision,
        mode,
        layout,
        retired,
        attempts,
        candidates,
        mac_aborts,
        prefix_count,
        wots_count,
    })
}

/// Pure crash/restart state recovery validator.
///
/// Rejects any rollback (`disk_rev < min_rev`), any mismatch between the persisted `retired_flag`
/// and `state.mac_aborts >= MAX_MAC_ABORTS`, and any out-of-bounds dual signing budgets.
/// On success, returns `state` intact so all WOTS+ claims and retirement status persist.
pub fn recover_state(
    disk_rev: u64,
    min_rev: u64,
    retired_flag: bool,
    state: KeyState,
) -> Result<KeyState, DurabilityError> {
    if disk_rev < min_rev {
        return Err(DurabilityError::RollbackDetected);
    }
    let expected_retired = state.mac_aborts >= MAX_MAC_ABORTS;
    if retired_flag != expected_retired {
        return Err(DurabilityError::InvalidRetiredFlag);
    }
    if state.attempts > ATTEMPTS || state.candidates > CANDIDATES {
        return Err(DurabilityError::BudgetOutOfBounds);
    }
    Ok(state)
}

/// Pure deep copy of `KeyState` so drivers can stage candidate mutations before atomic commit.
pub fn clone_key_state(s: &KeyState) -> KeyState {
    let mut prefixes = Vec::new();
    let mut i: usize = 0;
    while i < s.prefixes.len() {
        prefixes.push(s.prefixes[i]);
        i += 1;
    }
    let mut wots = Vec::new();
    let mut j: usize = 0;
    while j < s.wots.len() {
        let mut root = Vec::new();
        let mut k: usize = 0;
        while k < s.wots[j].root.len() {
            root.push(s.wots[j].root[k]);
            k += 1;
        }
        wots.push(WotsClaim {
            addr: s.wots[j].addr,
            root,
        });
        j += 1;
    }
    KeyState {
        mode: s.mode,
        layout: s.layout,
        prefixes,
        attempts: s.attempts,
        candidates: s.candidates,
        mac_aborts: s.mac_aborts,
        wots,
    }
}

/// Decode just the canonical 64-byte header from a snapshot byte slice.
pub fn decode_snapshot_header(bytes: &[u8]) -> Result<SnapshotHeader, DurabilityError> {
    if bytes.len() < HEADER_LEN {
        return Err(DurabilityError::TruncatedSnapshot);
    }
    let mut hdr_buf = [0u8; HEADER_LEN];
    let mut i: usize = 0;
    while i < HEADER_LEN {
        hdr_buf[i] = bytes[i];
        i += 1;
    }
    decode_header(&hdr_buf)
}

fn copy_range(bytes: &[u8], off: usize, len: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < len {
        out.push(bytes[off + i]);
        i += 1;
    }
    out
}

fn validate_one_wots_claim(claim: &WotsClaim) -> u8 {
    if claim.addr.layer > (u32::MAX as usize) {
        1
    } else if claim.root.len() > MAX_WOTS_ROOT_LEN {
        2
    } else {
        0
    }
}

fn validate_wots_claims(wots: &[WotsClaim]) -> Option<DurabilityError> {
    let mut code: u8 = 0;
    let mut w: usize = 0;
    while w < wots.len() {
        let c = validate_one_wots_claim(&wots[w]);
        code = if code == 0 { c } else { code };
        w += 1;
    }
    match code {
        1 => Some(DurabilityError::CountOverflow),
        2 => Some(DurabilityError::RootTooLong),
        _ => None,
    }
}

fn encode_wots_claim(out: &mut Vec<u8>, claim: &WotsClaim) {
    push_u32_le(out, claim.addr.layer as u32);
    push_u64_le(out, claim.addr.tree);
    push_u32_le(out, claim.addr.leaf);
    push_u32_le(out, claim.root.len() as u32);
    let mut r: usize = 0;
    while r < claim.root.len() {
        out.push(claim.root[r]);
        r += 1;
    }
}

fn decode_prefixes(
    bytes: &[u8],
    start_off: usize,
    count: usize,
) -> Result<(Vec<u64>, usize), DurabilityError> {
    let needed = match count.checked_mul(8) {
        Some(n) => n,
        None => return Err(DurabilityError::TruncatedSnapshot),
    };
    if bytes.len() - start_off < needed {
        return Err(DurabilityError::TruncatedSnapshot);
    }
    let mut prefixes = Vec::new();
    let mut off = start_off;
    let mut p: usize = 0;
    while p < count {
        let pv = read_u64_le(
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        );
        prefixes.push(pv);
        off += 8;
        p += 1;
    }
    Ok((prefixes, off))
}

fn decode_one_wots(bytes: &[u8], off: usize) -> Result<(WotsClaim, usize), DurabilityError> {
    if bytes.len() - off < 20 {
        return Err(DurabilityError::TruncatedSnapshot);
    }
    let layer = read_u32_le(bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]);
    let tree = read_u64_le(
        bytes[off + 4],
        bytes[off + 5],
        bytes[off + 6],
        bytes[off + 7],
        bytes[off + 8],
        bytes[off + 9],
        bytes[off + 10],
        bytes[off + 11],
    );
    let leaf = read_u32_le(
        bytes[off + 12],
        bytes[off + 13],
        bytes[off + 14],
        bytes[off + 15],
    );
    let root_len = read_u32_le(
        bytes[off + 16],
        bytes[off + 17],
        bytes[off + 18],
        bytes[off + 19],
    ) as usize;
    let root_off = off + 20;
    if root_len > MAX_WOTS_ROOT_LEN {
        return Err(DurabilityError::RootTooLong);
    }
    if bytes.len() - root_off < root_len {
        return Err(DurabilityError::TruncatedSnapshot);
    }
    let root = copy_range(bytes, root_off, root_len);
    Ok((
        WotsClaim {
            addr: WotsAddress {
                layer: layer as usize,
                tree,
                leaf,
            },
            root,
        },
        root_off + root_len,
    ))
}

/// Serialize a full `(revision, KeyState)` snapshot (header + prefixes + WOTS+ claims).
pub fn encode_snapshot(revision: u64, state: &KeyState) -> Result<Vec<u8>, DurabilityError> {
    let max_u32 = u32::MAX as usize;
    if state.prefixes.len() > max_u32 || state.wots.len() > max_u32 {
        return Err(DurabilityError::CountOverflow);
    }
    let hdr_layout = match state.layout {
        None => None,
        Some(lc) => {
            if lc.l > max_u32 || lc.c > max_u32 {
                return Err(DurabilityError::CountOverflow);
            }
            Some(HeaderLayout {
                l: lc.l as u32,
                c: lc.c as u32,
            })
        }
    };
    if let Some(e) = validate_wots_claims(&state.wots) {
        return Err(e);
    }
    let hdr = SnapshotHeader {
        revision,
        mode: state.mode,
        layout: hdr_layout,
        retired: state.is_retired(),
        attempts: state.attempts,
        candidates: state.candidates,
        mac_aborts: state.mac_aborts,
        prefix_count: state.prefixes.len() as u32,
        wots_count: state.wots.len() as u32,
    };
    let hdr_bytes = encode_header(&hdr);
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < HEADER_LEN {
        out.push(hdr_bytes[i]);
        i += 1;
    }
    let mut p: usize = 0;
    while p < state.prefixes.len() {
        push_u64_le(&mut out, state.prefixes[p]);
        p += 1;
    }
    let mut w: usize = 0;
    while w < state.wots.len() {
        encode_wots_claim(&mut out, &state.wots[w]);
        w += 1;
    }
    Ok(out)
}

/// Deserialize and validate a full `(revision, KeyState)` snapshot against `min_rev`.
#[allow(clippy::question_mark, clippy::manual_map)]
pub fn decode_snapshot(bytes: &[u8], min_rev: u64) -> Result<(u64, KeyState), DurabilityError> {
    let hdr = match decode_snapshot_header(bytes) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let (prefixes, mut off) = match decode_prefixes(bytes, HEADER_LEN, hdr.prefix_count as usize) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let wcnt = hdr.wots_count as usize;
    let mut wots = Vec::new();
    let mut w: usize = 0;
    let mut decode_err: Option<DurabilityError> = None;
    while w < wcnt && decode_err.is_none() {
        match decode_one_wots(bytes, off) {
            Ok((claim, next_off)) => {
                wots.push(claim);
                off = next_off;
                w += 1;
            }
            Err(e) => {
                decode_err = Some(e);
            }
        }
    }
    if let Some(e) = decode_err {
        return Err(e);
    }
    if off != bytes.len() {
        return Err(DurabilityError::TrailingBytes);
    }
    let layout = match hdr.layout {
        None => None,
        Some(hl) => Some(PrefixLayout {
            l: hl.l as usize,
            c: hl.c as usize,
        }),
    };
    let state = KeyState {
        mode: hdr.mode,
        layout,
        prefixes,
        attempts: hdr.attempts,
        candidates: hdr.candidates,
        mac_aborts: hdr.mac_aborts,
        wots,
    };
    match recover_state(hdr.revision, min_rev, hdr.retired, state) {
        Ok(recovered) => Ok((hdr.revision, recovered)),
        Err(e) => Err(e),
    }
}

/// 4-byte append-only WAL file header magic prefix ("AKW1").
pub const WAL_HEADER_MAGIC: [u8; 4] = [0x41, 0x4b, 0x57, 0x31];

/// Fixed WAL file header size in bytes ("AKW1" followed by 4 reserved zero bytes).
pub const WAL_HEADER_LEN: usize = 8;

/// 4-byte WAL record frame magic prefix ("AWF1").
pub const WAL_FRAME_MAGIC: [u8; 4] = [0x41, 0x57, 0x46, 0x31];

/// 4-byte revision-only WAL advance frame magic prefix ("AWR1").
pub const WAL_REV_FRAME_MAGIC: [u8; 4] = [0x41, 0x57, 0x52, 0x31];

/// Fixed canonical WAL record payload size in bytes.
pub const WAL_RECORD_LEN: usize = 48;

/// SHAKE256 integrity tag length per WAL frame in bytes.
pub const WAL_CHECKSUM_LEN: usize = 16;

/// Fixed total WAL frame size in bytes: 4 (magic) + 8 (revision) + 48 (record) + 16 (tag).
pub const WAL_FRAME_LEN: usize = 4 + 8 + WAL_RECORD_LEN + WAL_CHECKSUM_LEN;

/// Domain separation tag for WAL frame SHAKE256 integrity checksums.
pub const WAL_CHECKSUM_DOMAIN: [u8; 11] = [
    0x41, 0x6b, 0x65, 0x72, 0x2f, 0x57, 0x41, 0x4c, 0x2f, 0x76, 0x31,
];

/// Error codes returned by `apply_wal_record` and `validate_wal_record`.
pub const WAL_ERR_KEY_RETIRED: u8 = 1;
pub const WAL_ERR_MODE_PINNED: u8 = 2;
pub const WAL_ERR_LAYOUT_CHANGED: u8 = 3;
pub const WAL_ERR_MISSING_CACHED_LAYERS: u8 = 4;
pub const WAL_ERR_BUDGET_EXHAUSTED: u8 = 5;
pub const WAL_ERR_PREFIX_ALREADY_USED: u8 = 6;
pub const WAL_ERR_WOTS_ROOT_CONFLICT: u8 = 7;
pub const WAL_ERR_INVALID_RECORD: u8 = 8;

/// Compact fixed-width WAL delta record for O(1) append-only `KeyState` persistence.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WalRecord {
    Begin {
        attempts_delta: u64,
        cand_delta: u64,
        mode: u8,
        l: u8,
        c: u8,
    },
    Prefix {
        l: u8,
        pv_lo: u64,
        pv_hi: u64,
    },
    WotsClaim {
        layer: u8,
        tree: u64,
        leaf: u32,
        root: [u8; 32],
    },
    MacAbort,
}

impl core::fmt::Debug for WalRecord {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            WalRecord::Begin { .. } => f.write_str("WalRecord::Begin"),
            WalRecord::Prefix { .. } => f.write_str("WalRecord::Prefix"),
            WalRecord::WotsClaim { .. } => f.write_str("WalRecord::WotsClaim"),
            WalRecord::MacAbort => f.write_str("WalRecord::MacAbort"),
        }
    }
}

/// Map a `KeyStateError` to its canonical `u8` WAL error code.
pub fn key_state_err_to_u8(e: KeyStateError) -> u8 {
    match e {
        KeyStateError::KeyRetired => WAL_ERR_KEY_RETIRED,
        KeyStateError::ModePinned => WAL_ERR_MODE_PINNED,
        KeyStateError::LayoutChanged => WAL_ERR_LAYOUT_CHANGED,
        KeyStateError::MissingCachedLayers => WAL_ERR_MISSING_CACHED_LAYERS,
        KeyStateError::BudgetExhausted => WAL_ERR_BUDGET_EXHAUSTED,
        KeyStateError::PrefixAlreadyUsed => WAL_ERR_PREFIX_ALREADY_USED,
        KeyStateError::WotsRootConflict => WAL_ERR_WOTS_ROOT_CONFLICT,
    }
}

/// Encode a `SigningMode` into its canonical 1-byte WAL mode tag (`1..=4`).
pub fn signing_mode_to_u8(mode: SigningMode) -> u8 {
    match mode {
        SigningMode::Standard => 1,
        SigningMode::Cached => 2,
        SigningMode::Hybrid => 3,
        SigningMode::PrefixOts => 4,
    }
}

fn decode_wal_mode(tag: u8) -> Option<SigningMode> {
    match tag {
        1 => Some(SigningMode::Standard),
        2 => Some(SigningMode::Cached),
        3 => Some(SigningMode::Hybrid),
        4 => Some(SigningMode::PrefixOts),
        _ => None,
    }
}

fn nonzero2(b0: u8, b1: u8) -> bool {
    (b0 | b1) != 0
}

fn nonzero4(b0: u8, b1: u8, b2: u8, b3: u8) -> bool {
    (b0 | b1 | b2 | b3) != 0
}

#[allow(clippy::too_many_arguments)]
fn nonzero8(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8) -> bool {
    (b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7) != 0
}

/// Canonical fixed-48-byte serializer for `WalRecord`.
pub fn encode_wal_record(rec: &WalRecord) -> [u8; WAL_RECORD_LEN] {
    match rec {
        WalRecord::Begin {
            attempts_delta,
            cand_delta,
            mode,
            l,
            c,
        } => {
            let ad = *attempts_delta;
            let cd = *cand_delta;
            [
                1u8,
                *mode,
                *l,
                *c,
                ad as u8,
                (ad >> 8) as u8,
                (ad >> 16) as u8,
                (ad >> 24) as u8,
                (ad >> 32) as u8,
                (ad >> 40) as u8,
                (ad >> 48) as u8,
                (ad >> 56) as u8,
                cd as u8,
                (cd >> 8) as u8,
                (cd >> 16) as u8,
                (cd >> 24) as u8,
                (cd >> 32) as u8,
                (cd >> 40) as u8,
                (cd >> 48) as u8,
                (cd >> 56) as u8,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ]
        }
        WalRecord::Prefix { l, pv_lo, pv_hi } => {
            let lo = *pv_lo;
            let hi = *pv_hi;
            [
                2u8,
                *l,
                0,
                0,
                lo as u8,
                (lo >> 8) as u8,
                (lo >> 16) as u8,
                (lo >> 24) as u8,
                (lo >> 32) as u8,
                (lo >> 40) as u8,
                (lo >> 48) as u8,
                (lo >> 56) as u8,
                hi as u8,
                (hi >> 8) as u8,
                (hi >> 16) as u8,
                (hi >> 24) as u8,
                (hi >> 32) as u8,
                (hi >> 40) as u8,
                (hi >> 48) as u8,
                (hi >> 56) as u8,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ]
        }
        WalRecord::WotsClaim {
            layer,
            tree,
            leaf,
            root,
        } => {
            let t = *tree;
            let lf = *leaf;
            [
                3u8,
                *layer,
                0,
                0,
                t as u8,
                (t >> 8) as u8,
                (t >> 16) as u8,
                (t >> 24) as u8,
                (t >> 32) as u8,
                (t >> 40) as u8,
                (t >> 48) as u8,
                (t >> 56) as u8,
                lf as u8,
                (lf >> 8) as u8,
                (lf >> 16) as u8,
                (lf >> 24) as u8,
                root[0],
                root[1],
                root[2],
                root[3],
                root[4],
                root[5],
                root[6],
                root[7],
                root[8],
                root[9],
                root[10],
                root[11],
                root[12],
                root[13],
                root[14],
                root[15],
                root[16],
                root[17],
                root[18],
                root[19],
                root[20],
                root[21],
                root[22],
                root[23],
                root[24],
                root[25],
                root[26],
                root[27],
                root[28],
                root[29],
                root[30],
                root[31],
            ]
        }
        WalRecord::MacAbort => [
            4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
    }
}

/// Canonical fixed-48-byte deserializer for `WalRecord`, rejecting unknown tags and
/// non-canonical padding bytes fail-closed.
pub fn decode_wal_record(buf: &[u8; WAL_RECORD_LEN]) -> Result<WalRecord, DurabilityError> {
    match buf[0] {
        1 => {
            if nonzero4(buf[20], buf[21], buf[22], buf[23])
                || nonzero8(
                    buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31],
                )
                || nonzero8(
                    buf[32], buf[33], buf[34], buf[35], buf[36], buf[37], buf[38], buf[39],
                )
                || nonzero8(
                    buf[40], buf[41], buf[42], buf[43], buf[44], buf[45], buf[46], buf[47],
                )
            {
                return Err(DurabilityError::InvalidWalRecord);
            }
            let attempts_delta = read_u64_le(
                buf[4], buf[5], buf[6], buf[7], buf[8], buf[9], buf[10], buf[11],
            );
            let cand_delta = read_u64_le(
                buf[12], buf[13], buf[14], buf[15], buf[16], buf[17], buf[18], buf[19],
            );
            Ok(WalRecord::Begin {
                attempts_delta,
                cand_delta,
                mode: buf[1],
                l: buf[2],
                c: buf[3],
            })
        }
        2 => {
            if nonzero2(buf[2], buf[3])
                || nonzero4(buf[20], buf[21], buf[22], buf[23])
                || nonzero8(
                    buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31],
                )
                || nonzero8(
                    buf[32], buf[33], buf[34], buf[35], buf[36], buf[37], buf[38], buf[39],
                )
                || nonzero8(
                    buf[40], buf[41], buf[42], buf[43], buf[44], buf[45], buf[46], buf[47],
                )
            {
                return Err(DurabilityError::InvalidWalRecord);
            }
            let pv_lo = read_u64_le(
                buf[4], buf[5], buf[6], buf[7], buf[8], buf[9], buf[10], buf[11],
            );
            let pv_hi = read_u64_le(
                buf[12], buf[13], buf[14], buf[15], buf[16], buf[17], buf[18], buf[19],
            );
            Ok(WalRecord::Prefix {
                l: buf[1],
                pv_lo,
                pv_hi,
            })
        }
        3 => {
            if nonzero2(buf[2], buf[3]) {
                return Err(DurabilityError::InvalidWalRecord);
            }
            let tree = read_u64_le(
                buf[4], buf[5], buf[6], buf[7], buf[8], buf[9], buf[10], buf[11],
            );
            let leaf = read_u32_le(buf[12], buf[13], buf[14], buf[15]);
            let root = [
                buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23], buf[24],
                buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31], buf[32], buf[33],
                buf[34], buf[35], buf[36], buf[37], buf[38], buf[39], buf[40], buf[41], buf[42],
                buf[43], buf[44], buf[45], buf[46], buf[47],
            ];
            Ok(WalRecord::WotsClaim {
                layer: buf[1],
                tree,
                leaf,
                root,
            })
        }
        4 => {
            if buf[1] != 0
                || nonzero2(buf[2], buf[3])
                || nonzero4(buf[4], buf[5], buf[6], buf[7])
                || nonzero8(
                    buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15],
                )
                || nonzero8(
                    buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23],
                )
                || nonzero8(
                    buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31],
                )
                || nonzero8(
                    buf[32], buf[33], buf[34], buf[35], buf[36], buf[37], buf[38], buf[39],
                )
                || nonzero8(
                    buf[40], buf[41], buf[42], buf[43], buf[44], buf[45], buf[46], buf[47],
                )
            {
                return Err(DurabilityError::InvalidWalRecord);
            }
            Ok(WalRecord::MacAbort)
        }
        _ => Err(DurabilityError::InvalidWalRecord),
    }
}

/// Apply one `WalRecord` directly to `KeyState`, enforcing all per-key security invariants
/// (MAC-abort retirement, dual budgets, mode/layout pinning, prefix uniqueness, and WOTS+
/// address-to-root uniqueness).
pub fn apply_wal_record(st: &mut KeyState, rec: &WalRecord) -> Result<(), u8> {
    match rec {
        WalRecord::Begin {
            attempts_delta,
            cand_delta,
            mode,
            l,
            c,
        } => {
            if st.mac_aborts >= MAX_MAC_ABORTS {
                return Err(WAL_ERR_KEY_RETIRED);
            }
            if *attempts_delta != 1 {
                return Err(WAL_ERR_INVALID_RECORD);
            }
            let signing_mode = match decode_wal_mode(*mode) {
                Some(m) => m,
                None => return Err(WAL_ERR_INVALID_RECORD),
            };
            let layout = if *l == 0 && *c == 0 {
                None
            } else {
                Some(PrefixLayout {
                    l: *l as usize,
                    c: *c as usize,
                })
            };
            match st.begin(signing_mode, layout, *cand_delta) {
                Ok(()) => Ok(()),
                Err(e) => Err(key_state_err_to_u8(e)),
            }
        }
        WalRecord::Prefix { l, pv_lo, pv_hi } => {
            if st.mac_aborts >= MAX_MAC_ABORTS {
                return Err(WAL_ERR_KEY_RETIRED);
            }
            if *pv_hi > (u32::MAX as u64) {
                return Err(WAL_ERR_INVALID_RECORD);
            }
            match st.register_prefix(*l as usize, *pv_hi as usize, *pv_lo) {
                Ok(()) => Ok(()),
                Err(e) => Err(key_state_err_to_u8(e)),
            }
        }
        WalRecord::WotsClaim {
            layer,
            tree,
            leaf,
            root,
        } => {
            if st.mac_aborts >= MAX_MAC_ABORTS {
                return Err(WAL_ERR_KEY_RETIRED);
            }
            let addr = WotsAddress {
                layer: *layer as usize,
                tree: *tree,
                leaf: *leaf,
            };
            match st.reserve_wots(addr, root) {
                Ok(()) => Ok(()),
                Err(e) => Err(key_state_err_to_u8(e)),
            }
        }
        WalRecord::MacAbort => {
            let _ = st.record_mac_abort();
            Ok(())
        }
    }
}

fn root_matches_32(stored: &[u8], expected: &[u8; 32]) -> bool {
    if stored.len() != 32 {
        return false;
    }
    let mut i: usize = 0;
    while i < 32 {
        if stored[i] != expected[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Pure read-only precondition check mirroring `apply_wal_record` without cloning `KeyState`.
pub fn validate_wal_record(st: &KeyState, rec: &WalRecord) -> Result<(), u8> {
    match rec {
        WalRecord::Begin {
            attempts_delta,
            cand_delta,
            mode,
            l,
            c,
        } => {
            if st.mac_aborts >= MAX_MAC_ABORTS {
                return Err(WAL_ERR_KEY_RETIRED);
            }
            if *attempts_delta != 1 {
                return Err(WAL_ERR_INVALID_RECORD);
            }
            let signing_mode = match decode_wal_mode(*mode) {
                Some(m) => m,
                None => return Err(WAL_ERR_INVALID_RECORD),
            };
            let layout = if *l == 0 && *c == 0 {
                None
            } else {
                Some(PrefixLayout {
                    l: *l as usize,
                    c: *c as usize,
                })
            };
            if mode_requires_cached_layers(signing_mode) {
                match layout {
                    Some(lc) => {
                        if lc.l == 0 || lc.c == 0 {
                            return Err(WAL_ERR_MISSING_CACHED_LAYERS);
                        }
                    }
                    None => return Err(WAL_ERR_MISSING_CACHED_LAYERS),
                }
            } else if mode_eq(signing_mode, SigningMode::Cached) {
                match layout {
                    Some(lc) => {
                        if lc.l == 0 {
                            return Err(WAL_ERR_LAYOUT_CHANGED);
                        }
                    }
                    None => return Err(WAL_ERR_LAYOUT_CHANGED),
                }
            } else if layout.is_some() || st.layout.is_some() {
                return Err(WAL_ERR_MODE_PINNED);
            }
            if let Some(old_mode) = st.mode {
                if !mode_eq(old_mode, signing_mode) {
                    return Err(WAL_ERR_MODE_PINNED);
                }
            }
            if let Some(lc) = layout {
                if let Some(old_lc) = st.layout {
                    if !layout_eq(&old_lc, &lc) {
                        return Err(WAL_ERR_LAYOUT_CHANGED);
                    }
                }
            }
            if *cand_delta == 0 || st.attempts >= ATTEMPTS {
                return Err(WAL_ERR_BUDGET_EXHAUSTED);
            }
            let next_candidates = match st.candidates.checked_add(*cand_delta as u128) {
                Some(v) => v,
                None => return Err(WAL_ERR_BUDGET_EXHAUSTED),
            };
            if next_candidates > CANDIDATES {
                return Err(WAL_ERR_BUDGET_EXHAUSTED);
            }
            Ok(())
        }
        WalRecord::Prefix { l, pv_lo, pv_hi } => {
            if st.mac_aborts >= MAX_MAC_ABORTS {
                return Err(WAL_ERR_KEY_RETIRED);
            }
            if *pv_hi > (u32::MAX as u64) {
                return Err(WAL_ERR_INVALID_RECORD);
            }
            let lu = *l as usize;
            let cu = *pv_hi as usize;
            if lu == 0 {
                return Err(WAL_ERR_LAYOUT_CHANGED);
            }
            if let Some(old_mode) = st.mode {
                if mode_eq(old_mode, SigningMode::Standard) {
                    return Err(WAL_ERR_MODE_PINNED);
                }
                if mode_requires_cached_layers(old_mode) && cu == 0 {
                    return Err(WAL_ERR_MISSING_CACHED_LAYERS);
                }
            }
            let lc = PrefixLayout { l: lu, c: cu };
            if let Some(old_lc) = st.layout {
                if !layout_eq(&old_lc, &lc) {
                    return Err(WAL_ERR_LAYOUT_CHANGED);
                }
            }
            let mut i: usize = 0;
            while i < st.prefixes.len() {
                if st.prefixes[i] == *pv_lo {
                    return Err(WAL_ERR_PREFIX_ALREADY_USED);
                }
                i += 1;
            }
            Ok(())
        }
        WalRecord::WotsClaim {
            layer,
            tree,
            leaf,
            root,
        } => {
            if st.mac_aborts >= MAX_MAC_ABORTS {
                return Err(WAL_ERR_KEY_RETIRED);
            }
            let addr = WotsAddress {
                layer: *layer as usize,
                tree: *tree,
                leaf: *leaf,
            };
            let mut i: usize = 0;
            while i < st.wots.len() {
                if wots_addr_eq(&st.wots[i].addr, &addr) {
                    if root_matches_32(&st.wots[i].root, root) {
                        return Ok(());
                    } else {
                        return Err(WAL_ERR_WOTS_ROOT_CONFLICT);
                    }
                }
                i += 1;
            }
            Ok(())
        }
        WalRecord::MacAbort => Ok(()),
    }
}

/// Canonical 8-byte WAL file header ("AKW1" + 4 zero bytes).
pub fn encode_wal_header() -> [u8; WAL_HEADER_LEN] {
    [
        WAL_HEADER_MAGIC[0],
        WAL_HEADER_MAGIC[1],
        WAL_HEADER_MAGIC[2],
        WAL_HEADER_MAGIC[3],
        0,
        0,
        0,
        0,
    ]
}

fn wal_frame_checksum(body: &[u8; 60]) -> [u8; WAL_CHECKSUM_LEN] {
    let mut sp = Sponge::new();
    sp.absorb(&WAL_CHECKSUM_DOMAIN);
    sp.absorb(body);
    let mut tag = [0u8; WAL_CHECKSUM_LEN];
    sp.finish(&mut tag);
    tag
}

fn assemble_wal_frame(
    magic: [u8; 4],
    revision: u64,
    rec_bytes: &[u8; WAL_RECORD_LEN],
) -> [u8; WAL_FRAME_LEN] {
    let mut body = [0u8; 60];
    body[0] = magic[0];
    body[1] = magic[1];
    body[2] = magic[2];
    body[3] = magic[3];
    body[4] = revision as u8;
    body[5] = (revision >> 8) as u8;
    body[6] = (revision >> 16) as u8;
    body[7] = (revision >> 24) as u8;
    body[8] = (revision >> 32) as u8;
    body[9] = (revision >> 40) as u8;
    body[10] = (revision >> 48) as u8;
    body[11] = (revision >> 56) as u8;
    let mut i: usize = 0;
    while i < WAL_RECORD_LEN {
        body[12 + i] = rec_bytes[i];
        i += 1;
    }
    let tag = wal_frame_checksum(&body);
    let mut frame = [0u8; WAL_FRAME_LEN];
    let mut j: usize = 0;
    while j < 60 {
        frame[j] = body[j];
        j += 1;
    }
    let mut k: usize = 0;
    while k < WAL_CHECKSUM_LEN {
        frame[60 + k] = tag[k];
        k += 1;
    }
    frame
}

/// Encode one fixed-width integrity-checked WAL record frame tagged with `revision`.
pub fn encode_wal_frame(revision: u64, rec: &WalRecord) -> [u8; WAL_FRAME_LEN] {
    let rec_bytes = encode_wal_record(rec);
    assemble_wal_frame(WAL_FRAME_MAGIC, revision, &rec_bytes)
}

/// Encode one fixed-width integrity-checked revision-only WAL advance frame.
pub fn encode_wal_rev_frame(revision: u64) -> [u8; WAL_FRAME_LEN] {
    let zero_rec = [0u8; WAL_RECORD_LEN];
    assemble_wal_frame(WAL_REV_FRAME_MAGIC, revision, &zero_rec)
}

fn verify_wal_frame_checksum(frame: &[u8; WAL_FRAME_LEN]) -> bool {
    let mut body = [0u8; 60];
    let mut i: usize = 0;
    while i < 60 {
        body[i] = frame[i];
        i += 1;
    }
    let expected = wal_frame_checksum(&body);
    let mut diff: u8 = 0;
    let mut k: usize = 0;
    while k < WAL_CHECKSUM_LEN {
        diff |= frame[60 + k] ^ expected[k];
        k += 1;
    }
    diff == 0
}

/// Decode and integrity-check one fixed-width WAL record frame.
#[allow(clippy::question_mark)]
pub fn decode_wal_frame(frame: &[u8; WAL_FRAME_LEN]) -> Result<(u64, WalRecord), DurabilityError> {
    if frame[0] != WAL_FRAME_MAGIC[0]
        || frame[1] != WAL_FRAME_MAGIC[1]
        || frame[2] != WAL_FRAME_MAGIC[2]
        || frame[3] != WAL_FRAME_MAGIC[3]
    {
        return Err(DurabilityError::CorruptWal);
    }
    if !verify_wal_frame_checksum(frame) {
        return Err(DurabilityError::CorruptWal);
    }
    let rev = read_u64_le(
        frame[4], frame[5], frame[6], frame[7], frame[8], frame[9], frame[10], frame[11],
    );
    let mut rec_buf = [0u8; WAL_RECORD_LEN];
    let mut i: usize = 0;
    while i < WAL_RECORD_LEN {
        rec_buf[i] = frame[12 + i];
        i += 1;
    }
    let rec = match decode_wal_record(&rec_buf) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    Ok((rev, rec))
}

/// Decode and integrity-check the revision of the last frame in a WAL file in O(1).
pub fn decode_wal_tail_revision(frame: &[u8; WAL_FRAME_LEN]) -> Result<u64, DurabilityError> {
    let is_rec = frame[0] == WAL_FRAME_MAGIC[0]
        && frame[1] == WAL_FRAME_MAGIC[1]
        && frame[2] == WAL_FRAME_MAGIC[2]
        && frame[3] == WAL_FRAME_MAGIC[3];
    let is_rev = frame[0] == WAL_REV_FRAME_MAGIC[0]
        && frame[1] == WAL_REV_FRAME_MAGIC[1]
        && frame[2] == WAL_REV_FRAME_MAGIC[2]
        && frame[3] == WAL_REV_FRAME_MAGIC[3];
    if !is_rec && !is_rev {
        return Err(DurabilityError::CorruptWal);
    }
    if !verify_wal_frame_checksum(frame) {
        return Err(DurabilityError::CorruptWal);
    }
    if is_rec {
        let mut rec_buf = [0u8; WAL_RECORD_LEN];
        let mut i: usize = 0;
        while i < WAL_RECORD_LEN {
            rec_buf[i] = frame[12 + i];
            i += 1;
        }
        match decode_wal_record(&rec_buf) {
            Ok(_) => {}
            Err(_) => return Err(DurabilityError::CorruptWal),
        }
    }
    Ok(read_u64_le(
        frame[4], frame[5], frame[6], frame[7], frame[8], frame[9], frame[10], frame[11],
    ))
}

/// Replay an entire WAL byte buffer from revision 0 in strict monotonic revision order,
/// rejecting truncated/corrupt frames and any rollback (`final_rev < min_rev`) fail-closed.
#[allow(clippy::question_mark, clippy::manual_is_multiple_of)]
pub fn replay_wal(bytes: &[u8], min_rev: u64) -> Result<(u64, KeyState), DurabilityError> {
    if bytes.len() < WAL_HEADER_LEN {
        return Err(DurabilityError::TruncatedWal);
    }
    if bytes[0] != WAL_HEADER_MAGIC[0]
        || bytes[1] != WAL_HEADER_MAGIC[1]
        || bytes[2] != WAL_HEADER_MAGIC[2]
        || bytes[3] != WAL_HEADER_MAGIC[3]
        || bytes[4] != 0
        || bytes[5] != 0
        || bytes[6] != 0
        || bytes[7] != 0
    {
        return Err(DurabilityError::InvalidMagic);
    }
    let body_len = bytes.len() - WAL_HEADER_LEN;
    if body_len % WAL_FRAME_LEN != 0 {
        return Err(DurabilityError::TruncatedWal);
    }
    let mut state = KeyState::new();
    let mut rev: u64 = 0;
    let mut off: usize = WAL_HEADER_LEN;
    let mut err: Option<DurabilityError> = None;
    while off < bytes.len() && err.is_none() {
        let mut frame = [0u8; WAL_FRAME_LEN];
        let mut i: usize = 0;
        while i < WAL_FRAME_LEN {
            frame[i] = bytes[off + i];
            i += 1;
        }
        match decode_wal_frame(&frame) {
            Ok((frame_rev, rec)) => match rev.checked_add(1) {
                None => {
                    err = Some(DurabilityError::RevisionOverflow);
                }
                Some(expected_rev) => {
                    if frame_rev != expected_rev {
                        if frame_rev <= rev {
                            err = Some(DurabilityError::RollbackDetected);
                        } else {
                            err = Some(DurabilityError::CorruptWal);
                        }
                    } else {
                        match apply_wal_record(&mut state, &rec) {
                            Err(_) => {
                                err = Some(DurabilityError::CorruptWal);
                            }
                            Ok(()) => {
                                rev = frame_rev;
                                off += WAL_FRAME_LEN;
                            }
                        }
                    }
                }
            },
            Err(e) => {
                err = Some(e);
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    let retired = state.is_retired();
    match recover_state(rev, min_rev, retired, state) {
        Ok(recovered) => Ok((rev, recovered)),
        Err(e) => Err(e),
    }
}
