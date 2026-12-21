//! O(1) durable `MonotonicEpochGuard` driving `ml_dsa_pebble_core::epoch_fsm`.
//!
//! Properties:
//! - Atomic `0o700` directory creation via `DirBuilderExt::mode(0o700)` (no umask TOCTOU window).
//! - Pinned directory file descriptor (`O_DIRECTORY | O_NOFOLLOW`) + `openat` for `epoch.bin`.
//! - Single fixed-size 1024-byte ping-pong A/B file (2 x 512-byte slots, SHAKE256-MACed):
//!   O(1) disk space forever and **exactly 2 fsyncs per attempt regardless of K**
//!   (1 fsync in `begin_attempt` at Sign0, 1 fsync in `consume_attempt` at Sign2).
//! - Enforces strict monotonicity, single-use epoch consumption (anti-rollback),
//!   active-attempt crash fence, `Q_Sign` lifetime cap, and irreversible halt.

use ml_dsa_pebble_core::checks::ct_eq_32;
use ml_dsa_pebble_core::epoch_fsm::{
    EpochState, begin_attempt as fsm_begin, consume_attempt as fsm_consume, epoch_new,
    epoch_state_valid, halt_state as fsm_halt,
};
use rand::TryRngCore;
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use std::ffi::CString;
use std::fs::{DirBuilder, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::fs::{DirBuilderExt, FileExt, OpenOptionsExt};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

const FORMAT: &[u8] = b"pebble-monotonic-epoch-v1
";
const SLOT_STRIDE: u64 = 512;
const SLOT_BODY_LEN: usize = 80;
const SLOT_LEN: usize = 112;
const FILE_LEN: u64 = 1024;
const MAGIC: &[u8; 8] = b"PEBEP001";

fn denied(msg: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg)
}

#[derive(Clone, Copy)]
struct SlotRecord {
    seq: u64,
    state: EpochState,
}

fn slot_mac(identity: &[u8; 32], body: &[u8]) -> [u8; 32] {
    let mut shake = Shake256::default();
    shake.update(b"pebble/monotonic-slot/v1");
    shake.update(identity);
    shake.update(body);
    let mut out = [0u8; 32];
    shake.finalize_xof().read(&mut out);
    out
}

fn encode_slot(identity: &[u8; 32], rec: SlotRecord) -> [u8; SLOT_LEN] {
    let mut buf = [0u8; SLOT_LEN];
    buf[0..8].copy_from_slice(MAGIC);
    buf[8..40].copy_from_slice(identity);
    buf[40..48].copy_from_slice(&rec.seq.to_le_bytes());
    buf[48..56].copy_from_slice(&rec.state.epoch.to_le_bytes());
    buf[56..64].copy_from_slice(&rec.state.spent_epoch.to_le_bytes());
    buf[64..72].copy_from_slice(&rec.state.max_epochs.to_le_bytes());
    buf[72] = u8::from(rec.state.active);
    buf[73] = u8::from(rec.state.halted);
    let mac = slot_mac(identity, &buf[..SLOT_BODY_LEN]);
    buf[SLOT_BODY_LEN..SLOT_LEN].copy_from_slice(&mac);
    buf
}

fn decode_slot(expected_identity: &[u8; 32], buf: &[u8; SLOT_LEN]) -> Option<SlotRecord> {
    let slot_id: [u8; 32] = buf[8..40].try_into().ok()?;
    if &buf[0..8] != MAGIC || !ct_eq_32(&slot_id, expected_identity) {
        return None;
    }
    if buf[72] > 1 || buf[73] > 1 || buf[74..80] != [0u8; 6] {
        return None;
    }
    let expected_mac = slot_mac(expected_identity, &buf[..SLOT_BODY_LEN]);
    let actual_mac: [u8; 32] = buf[SLOT_BODY_LEN..SLOT_LEN].try_into().ok()?;
    if !ct_eq_32(&actual_mac, &expected_mac) {
        return None;
    }
    let seq = u64::from_le_bytes(buf[40..48].try_into().ok()?);
    let epoch = u64::from_le_bytes(buf[48..56].try_into().ok()?);
    let spent_epoch = u64::from_le_bytes(buf[56..64].try_into().ok()?);
    let max_epochs = u64::from_le_bytes(buf[64..72].try_into().ok()?);
    let state = EpochState {
        epoch,
        spent_epoch,
        max_epochs,
        active: buf[72] == 1,
        halted: buf[73] == 1,
    };
    if !epoch_state_valid(state) {
        return None;
    }
    Some(SlotRecord { seq, state })
}

/// RAII exclusive advisory file lock backed by safe `std::fs::File::lock` / `unlock`.
struct FileLockGuard<'a>(&'a File);

impl<'a> FileLockGuard<'a> {
    fn acquire(file: &'a File) -> io::Result<Self> {
        file.lock()?;
        Ok(Self(file))
    }
}

impl Drop for FileLockGuard<'_> {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

/// O(1) durable monotonic epoch guard backed by a single ping-pong file inside an atomic `0o700` directory.
pub struct MonotonicEpochGuard {
    dir: File,
    file: File,
    identity: [u8; 32],
    lock: Mutex<()>,
    fsyncs: AtomicU64,
}

impl MonotonicEpochGuard {
    /// Provision a brand-new guard directory atomically with `0o700` permissions and `Q_Sign` cap `max_epochs`.
    pub fn create(path: impl AsRef<Path>, max_epochs: u64) -> io::Result<Self> {
        let init_state =
            epoch_new(max_epochs).ok_or_else(|| denied("max_epochs outside [1, MAX_Q_SIGN]"))?;
        let path = path.as_ref();
        let mut identity = [0u8; 32];
        rand::rngs::OsRng
            .try_fill_bytes(&mut identity)
            .map_err(io::Error::other)?;

        // Atomic 0o700 directory creation (avoids umask permission TOCTOU window).
        DirBuilder::new().mode(0o700).create(path)?;

        let dir = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(path)?;

        let mut id_file = Self::open_entry_raw(
            &dir,
            "identity",
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL,
        )?;
        id_file.write_all(&identity)?;
        id_file.sync_all()?;

        let mut fmt_file = Self::open_entry_raw(
            &dir,
            "format",
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL,
        )?;
        fmt_file.write_all(FORMAT)?;
        fmt_file.sync_all()?;

        let file = Self::open_entry_raw(
            &dir,
            "epoch.bin",
            libc::O_RDWR | libc::O_CREAT | libc::O_EXCL,
        )?;
        file.set_len(FILE_LEN)?;
        let slot0 = encode_slot(
            &identity,
            SlotRecord {
                seq: 0,
                state: init_state,
            },
        );
        file.write_all_at(&slot0, 0)?;
        file.sync_all()?;
        dir.sync_all()?;

        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            File::open(parent)?.sync_all()?;
        }

        Ok(Self {
            dir,
            file,
            identity,
            lock: Mutex::new(()),
            fsyncs: AtomicU64::new(0),
        })
    }

    /// Reopen an existing guard directory, verifying its pinned identity, format, and MACed state.
    pub fn open(path: impl AsRef<Path>, expected_identity: [u8; 32]) -> io::Result<Self> {
        let dir = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(path)?;
        let file = Self::open_entry_raw(&dir, "epoch.bin", libc::O_RDWR)?;
        let guard = Self {
            dir,
            file,
            identity: expected_identity,
            lock: Mutex::new(()),
            fsyncs: AtomicU64::new(0),
        };
        guard.verify_markers()?;
        let _ = guard.read_latest_locked()?;
        Ok(guard)
    }

    pub fn identity(&self) -> [u8; 32] {
        self.identity
    }

    /// Total fsyncs executed since creation/open (used to verify O(1) = 2 fsyncs/attempt).
    pub fn fsync_count(&self) -> u64 {
        self.fsyncs.load(Ordering::SeqCst)
    }

    /// Read current durable `EpochState`.
    pub fn current_state(&self) -> io::Result<EpochState> {
        let _g = self
            .lock
            .lock()
            .map_err(|_| denied("guard lock poisoned"))?;
        self.verify_markers()?;
        Ok(self.read_latest_locked()?.state)
    }

    /// Begin a signing attempt (`Sign0`): advances monotonic epoch and sets active fence (1 fsync).
    pub fn begin_attempt(&self) -> io::Result<u64> {
        let _g = self
            .lock
            .lock()
            .map_err(|_| denied("guard lock poisoned"))?;
        let _flock = FileLockGuard::acquire(&self.file)?;
        self.verify_markers()?;
        let cur = self.read_latest_locked()?;
        let next_state = fsm_begin(cur.state).ok_or_else(|| {
            denied(
                "monotonic epoch guard refused begin_attempt (halted, active, or Q_Sign cap reached)",
            )
        })?;
        let next = SlotRecord {
            seq: cur
                .seq
                .checked_add(1)
                .ok_or_else(|| denied("sequence overflow"))?,
            state: next_state,
        };
        self.write_slot_locked(next)?;
        Ok(next_state.epoch)
    }

    /// Consume the active epoch (`Sign2` or safe abort): marks `expected_epoch` spent and clears fence (1 fsync).
    pub fn consume_attempt(&self, expected_epoch: u64) -> io::Result<()> {
        let _g = self
            .lock
            .lock()
            .map_err(|_| denied("guard lock poisoned"))?;
        let _flock = FileLockGuard::acquire(&self.file)?;
        self.verify_markers()?;
        let cur = self.read_latest_locked()?;
        let next_state = fsm_consume(cur.state, expected_epoch).ok_or_else(|| {
            denied(
                "monotonic epoch guard refused consume_attempt (rollback/replay or mismatched epoch)",
            )
        })?;
        let next = SlotRecord {
            seq: cur
                .seq
                .checked_add(1)
                .ok_or_else(|| denied("sequence overflow"))?,
            state: next_state,
        };
        self.write_slot_locked(next)?;
        Ok(())
    }

    /// Irreversibly halt this guard (1 fsync).
    pub fn halt(&self) -> io::Result<()> {
        let _g = self
            .lock
            .lock()
            .map_err(|_| denied("guard lock poisoned"))?;
        let _flock = FileLockGuard::acquire(&self.file)?;
        self.verify_markers()?;
        let cur = self.read_latest_locked()?;
        let next_state = fsm_halt(cur.state);
        let next = SlotRecord {
            seq: cur
                .seq
                .checked_add(1)
                .ok_or_else(|| denied("sequence overflow"))?,
            state: next_state,
        };
        self.write_slot_locked(next)
    }

    fn open_entry_raw(dir: &File, name: &str, flags: i32) -> io::Result<File> {
        let cname = CString::new(name).map_err(|_| denied("invalid entry name"))?;
        // SAFETY: dir is a valid open directory fd; cname is NUL-terminated.
        let fd = unsafe {
            libc::openat(
                dir.as_raw_fd(),
                cname.as_ptr(),
                flags | libc::O_CLOEXEC | libc::O_NOFOLLOW,
                0o600,
            )
        };
        if fd < 0 {
            Err(io::Error::last_os_error())
        } else {
            // SAFETY: fd was freshly opened above.
            Ok(unsafe { File::from_raw_fd(fd) })
        }
    }

    fn verify_markers(&self) -> io::Result<()> {
        let mut id = [0u8; 33];
        let mut f = Self::open_entry_raw(&self.dir, "identity", libc::O_RDONLY)?;
        f.read_exact(&mut id[..32])?;
        let id_bytes: [u8; 32] = id[..32]
            .try_into()
            .map_err(|_| denied("guard identity mismatch"))?;
        if f.read(&mut id[32..])? != 0 || !ct_eq_32(&id_bytes, &self.identity) {
            return Err(denied("guard identity mismatch"));
        }
        let mut fmt = Vec::new();
        Self::open_entry_raw(&self.dir, "format", libc::O_RDONLY)?
            .take(64)
            .read_to_end(&mut fmt)?;
        if fmt != FORMAT {
            return Err(denied("guard format mismatch"));
        }
        Ok(())
    }

    fn read_latest_locked(&self) -> io::Result<SlotRecord> {
        let mut b0 = [0u8; SLOT_LEN];
        let mut b1 = [0u8; SLOT_LEN];
        self.file.read_exact_at(&mut b0, 0)?;
        self.file.read_exact_at(&mut b1, SLOT_STRIDE)?;
        let s0 = decode_slot(&self.identity, &b0);
        let s1 = decode_slot(&self.identity, &b1);
        match (s0, s1) {
            (Some(a), Some(b)) => Ok(if b.seq >= a.seq { b } else { a }),
            (Some(a), None) => Ok(a),
            (None, Some(b)) => Ok(b),
            (None, None) => Err(denied("corrupted monotonic epoch state")),
        }
    }

    fn write_slot_locked(&self, rec: SlotRecord) -> io::Result<()> {
        let offset = (rec.seq & 1) * SLOT_STRIDE;
        let bytes = encode_slot(&self.identity, rec);
        self.file.write_all_at(&bytes, offset)?;
        self.file.sync_all()?;
        self.fsyncs.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
}
