//! Monotonic rollback-protection guard with O(1) append-only WAL persistence and
//! collision-free lock and temp file naming.
//!
//! Each key state edit appends fixed-width integrity-checked WAL frames tagged with strict
//! monotonic revisions and fsyncs the append in O(1) time and O(1) bytes per record, avoiding
//! full-state rewrites while distinguishing uncommitted failures (`AdvanceError::Uncommitted`)
//! from post-write fsync failures (`AdvanceError::CommittedSyncFailed`).
use crate::driver::net::Abort;
use shake::digest::{ExtendableOutput, Update};
use shake::Shake256;
use slh_dsa_aker_core::durability::{
    apply_commit_outcome, decode_snapshot, decode_snapshot_header, decode_wal_frame,
    decode_wal_tail_revision, encode_snapshot, encode_wal_header, encode_wal_rev_frame,
    CommitOutcome, HEADER_LEN, SNAPSHOT_MAGIC, WAL_FRAME_LEN, WAL_HEADER_LEN,
};
use std::ffi::OsString;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Append a suffix directly to a path's filename without clobbering existing extensions.
pub(crate) fn append_suffix(path: &Path, suffix: &str) -> PathBuf {
    let mut s: OsString = path.as_os_str().to_os_string();
    s.push(suffix);
    PathBuf::from(s)
}

/// Unique temporary file path in the same directory: `<path>.tmp.<pid>.<seq>`.
pub(crate) fn unique_tmp_path(path: &Path) -> PathBuf {
    let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    append_suffix(path, &format!(".tmp.{pid}.{seq}"))
}

fn parse_revision(bytes: &[u8]) -> Result<u64, Abort> {
    if bytes.len() >= HEADER_LEN && bytes[0..4] == SNAPSHOT_MAGIC {
        decode_snapshot_header(bytes)
            .map(|h| h.revision)
            .map_err(|_| Abort("rollback authority corrupt"))
    } else {
        std::str::from_utf8(bytes)
            .map_err(|_| Abort("rollback authority corrupt"))?
            .trim()
            .parse::<u64>()
            .map_err(|_| Abort("rollback authority corrupt"))
    }
}

fn validate_incoming_wal_frames(
    expected: u64,
    record_count: u64,
    frames: &[u8],
) -> Result<u64, Abort> {
    if record_count == 0 {
        return Err(Abort("rollback authority corrupt"));
    }
    let count_usize =
        usize::try_from(record_count).map_err(|_| Abort("rollback authority corrupt"))?;
    let expected_len = count_usize
        .checked_mul(WAL_FRAME_LEN)
        .ok_or(Abort("rollback authority corrupt"))?;
    if frames.len() != expected_len {
        return Err(Abort("rollback authority corrupt"));
    }
    let mut cur = expected;
    for i in 0..count_usize {
        let next = apply_commit_outcome(cur, CommitOutcome::Durable)
            .ok_or(Abort("key state revision exhausted"))?;
        let start = i * WAL_FRAME_LEN;
        let frame_arr: &[u8; WAL_FRAME_LEN] = frames[start..start + WAL_FRAME_LEN]
            .try_into()
            .map_err(|_| Abort("rollback authority corrupt"))?;
        let (frame_rev, _) =
            decode_wal_frame(frame_arr).map_err(|_| Abort("rollback authority corrupt"))?;
        if frame_rev != next {
            return Err(Abort("rollback authority corrupt"));
        }
        cur = next;
    }
    Ok(cur)
}

/// Error returned when advancing a rollback guard fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdvanceError {
    /// Failed before committing bytes to disk; on-disk revision is still `expected`.
    Uncommitted(Abort),
    /// Bytes were already committed on disk (advancing the on-disk revision),
    /// but the subsequent `fsync` failed. Callers MUST advance their in-memory
    /// revision and state to match disk while failing closed on the current operation.
    CommittedSyncFailed(Abort),
}

impl AdvanceError {
    pub fn into_abort(self) -> Abort {
        match self {
            AdvanceError::Uncommitted(a) | AdvanceError::CommittedSyncFailed(a) => a,
        }
    }
}

pub trait RollbackGuard: Send + Sync {
    fn enroll(&self, id: [u8; 32]) -> Result<(), Abort>;
    fn advance(&self, id: [u8; 32], expected: u64) -> Result<(), Abort>;

    /// Advance the revision while distinguishing pre-commit failures from post-commit
    /// fsync failures so callers keep in-memory and on-disk revisions in step.
    fn advance_atomic(&self, id: [u8; 32], expected: u64) -> Result<(), AdvanceError> {
        self.advance(id, expected)
            .map_err(AdvanceError::Uncommitted)
    }

    /// Append one or more fixed-width integrity-checked WAL frames with strict monotonic
    /// revisions `expected + 1 ..= expected + record_count` and fsync the append in O(1)
    /// bytes per record.
    fn append_wal_atomic(
        &self,
        id: [u8; 32],
        expected: u64,
        record_count: u64,
        _frames: &[u8],
    ) -> Result<(), AdvanceError> {
        let mut cur = expected;
        for _ in 0..record_count {
            self.advance_atomic(id, cur)?;
            cur = apply_commit_outcome(cur, CommitOutcome::Durable).ok_or(
                AdvanceError::Uncommitted(Abort("key state revision exhausted")),
            )?;
        }
        Ok(())
    }

    /// Atomically advance the revision and persist a serialized `(revision, KeyState)`
    /// snapshot in a single rename, distinguishing pre-rename failures from post-rename
    /// directory fsync failures.
    fn commit_state_atomic(
        &self,
        id: [u8; 32],
        expected: u64,
        _snapshot: &[u8],
    ) -> Result<(), AdvanceError> {
        self.advance_atomic(id, expected)
    }

    /// Read the persisted WAL or snapshot bytes for `id`.
    fn load_state(&self, _id: [u8; 32]) -> Result<Vec<u8>, Abort> {
        Err(Abort("rollback authority does not store key state"))
    }
}

pub struct FileRollbackGuard {
    dir: PathBuf,
}

impl FileRollbackGuard {
    pub fn open(dir: impl Into<PathBuf>) -> Result<Self, Abort> {
        let dir = dir.into();
        if !dir.is_dir() {
            return Err(Abort("rollback authority missing"));
        }
        Ok(Self { dir })
    }

    fn path(&self, id: [u8; 32]) -> PathBuf {
        let name: String = id.iter().map(|x| format!("{x:02x}")).collect();
        self.dir.join(name)
    }

    fn sync_dir(path: &Path) -> Result<(), Abort> {
        std::fs::File::open(path)
            .and_then(|f| f.sync_all())
            .map_err(|_| Abort("rollback authority fsync"))
    }

    fn acquire_lock(path: &Path) -> Result<std::fs::File, Abort> {
        let lock = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(append_suffix(path, ".lock"))
            .map_err(|_| Abort("rollback authority unavailable"))?;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
        loop {
            match lock.try_lock() {
                Ok(()) => return Ok(lock),
                Err(std::fs::TryLockError::WouldBlock) if std::time::Instant::now() < deadline => {
                    std::thread::sleep(std::time::Duration::from_millis(5))
                }
                Err(_) => return Err(Abort("rollback authority lock")),
            }
        }
    }

    fn write_and_rename(path: &Path, payload: &[u8]) -> Result<(), Abort> {
        let tmp = unique_tmp_path(path);
        let write_res = (|| -> std::io::Result<()> {
            let mut f = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp)?;
            f.write_all(payload)?;
            f.sync_all()?;
            std::fs::rename(&tmp, path)?;
            Ok(())
        })();
        if write_res.is_err() {
            let _ = std::fs::remove_file(&tmp);
            return Err(Abort("rollback authority unavailable"));
        }
        Ok(())
    }

    /// Inspect a WAL file's header and tail frame in O(1) disk I/O (at most 8 + 76 bytes read)
    /// without reading historical WAL records.
    fn read_wal_tail_revision(
        f: &mut std::fs::File,
        file_len: u64,
        expected: u64,
    ) -> Result<u64, Abort> {
        let wal_hdr = encode_wal_header();
        if file_len < WAL_HEADER_LEN as u64 {
            f.seek(SeekFrom::Start(0))
                .map_err(|_| Abort("rollback authority unavailable"))?;
            let mut raw = Vec::new();
            f.read_to_end(&mut raw)
                .map_err(|_| Abort("rollback authority unavailable"))?;
            if let Ok(rev) = parse_revision(&raw) {
                if rev != expected {
                    return Err(Abort("key state rollback detected"));
                }
            }
            return Err(Abort("rollback authority corrupt"));
        }
        f.seek(SeekFrom::Start(0))
            .map_err(|_| Abort("rollback authority unavailable"))?;
        let mut hdr = [0u8; WAL_HEADER_LEN];
        f.read_exact(&mut hdr)
            .map_err(|_| Abort("rollback authority unavailable"))?;
        if hdr != wal_hdr {
            f.seek(SeekFrom::Start(0))
                .map_err(|_| Abort("rollback authority unavailable"))?;
            let mut raw = Vec::new();
            f.read_to_end(&mut raw)
                .map_err(|_| Abort("rollback authority unavailable"))?;
            if let Ok(rev) = parse_revision(&raw) {
                if rev != expected {
                    return Err(Abort("key state rollback detected"));
                }
            }
            return Err(Abort("rollback authority corrupt"));
        }
        let body_len = file_len - WAL_HEADER_LEN as u64;
        if !body_len.is_multiple_of(WAL_FRAME_LEN as u64) {
            return Err(Abort("rollback authority corrupt"));
        }
        if body_len == 0 {
            return Ok(0);
        }
        f.seek(SeekFrom::End(-(WAL_FRAME_LEN as i64)))
            .map_err(|_| Abort("rollback authority unavailable"))?;
        let mut tail = [0u8; WAL_FRAME_LEN];
        f.read_exact(&mut tail)
            .map_err(|_| Abort("rollback authority unavailable"))?;
        decode_wal_tail_revision(&tail).map_err(|_| Abort("rollback authority corrupt"))
    }

    pub(crate) fn append_wal_with_sync(
        &self,
        id: [u8; 32],
        expected: u64,
        record_count: u64,
        frames: &[u8],
        sync_file: impl FnOnce(&std::fs::File) -> Result<(), Abort>,
    ) -> Result<(), AdvanceError> {
        validate_incoming_wal_frames(expected, record_count, frames)
            .map_err(AdvanceError::Uncommitted)?;
        let path = self.path(id);
        let lock = Self::acquire_lock(&path).map_err(AdvanceError::Uncommitted)?;
        let mut f = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&path)
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority unavailable")))?;
        let file_len = f
            .metadata()
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority unavailable")))?
            .len();
        let disk_rev = Self::read_wal_tail_revision(&mut f, file_len, expected)
            .map_err(AdvanceError::Uncommitted)?;
        if disk_rev != expected {
            return Err(AdvanceError::Uncommitted(Abort(
                "key state rollback detected",
            )));
        }
        let write_res = (|| -> std::io::Result<()> {
            f.seek(SeekFrom::End(0))?;
            f.write_all(frames)?;
            Ok(())
        })();
        if write_res.is_err() {
            let _ = f.set_len(file_len);
            let _ = f.sync_all();
            drop(lock);
            return Err(AdvanceError::Uncommitted(Abort(
                "rollback authority unavailable",
            )));
        }
        // Append landed on disk (advancing tail revision to expected + record_count).
        // Report any fsync failure as CommittedSyncFailed so callers synchronize in-memory
        // state and revision via apply_commit_outcome while failing closed on this operation.
        let sync_res = sync_file(&f).map_err(AdvanceError::CommittedSyncFailed);
        drop(lock);
        sync_res
    }

    pub(crate) fn commit_state_with_sync_dir(
        &self,
        id: [u8; 32],
        expected: u64,
        snapshot: &[u8],
        sync_dir: impl FnOnce(&Path) -> Result<(), Abort>,
    ) -> Result<(), AdvanceError> {
        let path = self.path(id);
        let lock = Self::acquire_lock(&path).map_err(AdvanceError::Uncommitted)?;
        let existing = std::fs::read(&path)
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority unavailable")))?;
        let revision = parse_revision(&existing).map_err(AdvanceError::Uncommitted)?;
        if revision != expected {
            return Err(AdvanceError::Uncommitted(Abort(
                "key state rollback detected",
            )));
        }
        let next = apply_commit_outcome(expected, CommitOutcome::Durable).ok_or(
            AdvanceError::Uncommitted(Abort("key state revision exhausted")),
        )?;
        let hdr = decode_snapshot_header(snapshot)
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority corrupt")))?;
        if hdr.revision != next {
            return Err(AdvanceError::Uncommitted(Abort(
                "rollback authority corrupt",
            )));
        }
        Self::write_and_rename(&path, snapshot).map_err(AdvanceError::Uncommitted)?;
        let sync_res = sync_dir(&self.dir).map_err(AdvanceError::CommittedSyncFailed);
        drop(lock);
        sync_res
    }

    pub(crate) fn advance_with_sync_dir(
        &self,
        id: [u8; 32],
        expected: u64,
        sync_dir: impl FnOnce(&Path) -> Result<(), Abort>,
    ) -> Result<(), AdvanceError> {
        let path = self.path(id);
        let lock = Self::acquire_lock(&path).map_err(AdvanceError::Uncommitted)?;
        let mut f = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&path)
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority unavailable")))?;
        let file_len = f
            .metadata()
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority unavailable")))?
            .len();
        let wal_hdr = encode_wal_header();
        let mut is_wal = false;
        if file_len >= WAL_HEADER_LEN as u64 {
            let mut hdr = [0u8; WAL_HEADER_LEN];
            if f.read_exact(&mut hdr).is_ok() && hdr == wal_hdr {
                is_wal = true;
            }
        }
        if is_wal {
            let disk_rev = Self::read_wal_tail_revision(&mut f, file_len, expected)
                .map_err(AdvanceError::Uncommitted)?;
            if disk_rev != expected {
                return Err(AdvanceError::Uncommitted(Abort(
                    "key state rollback detected",
                )));
            }
            let next = apply_commit_outcome(expected, CommitOutcome::Durable).ok_or(
                AdvanceError::Uncommitted(Abort("key state revision exhausted")),
            )?;
            let frame = encode_wal_rev_frame(next);
            let write_res = (|| -> std::io::Result<()> {
                f.seek(SeekFrom::End(0))?;
                f.write_all(&frame)?;
                Ok(())
            })();
            if write_res.is_err() {
                let _ = f.set_len(file_len);
                let _ = f.sync_all();
                drop(lock);
                return Err(AdvanceError::Uncommitted(Abort(
                    "rollback authority unavailable",
                )));
            }
            if f.sync_all().is_err() {
                drop(lock);
                return Err(AdvanceError::CommittedSyncFailed(Abort(
                    "rollback authority fsync",
                )));
            }
            let sync_res = sync_dir(&self.dir).map_err(AdvanceError::CommittedSyncFailed);
            drop(lock);
            return sync_res;
        }
        drop(f);
        let existing = std::fs::read(&path)
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority unavailable")))?;
        let revision = parse_revision(&existing).map_err(AdvanceError::Uncommitted)?;
        if revision != expected {
            return Err(AdvanceError::Uncommitted(Abort(
                "key state rollback detected",
            )));
        }
        let next = apply_commit_outcome(expected, CommitOutcome::Durable).ok_or(
            AdvanceError::Uncommitted(Abort("key state revision exhausted")),
        )?;
        let payload = if existing.len() >= HEADER_LEN && existing[0..4] == SNAPSHOT_MAGIC {
            let (_, state) = decode_snapshot(&existing, expected)
                .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority corrupt")))?;
            encode_snapshot(next, &state)
                .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority corrupt")))?
        } else {
            format!("{next}\n").into_bytes()
        };
        Self::write_and_rename(&path, &payload).map_err(AdvanceError::Uncommitted)?;
        let sync_res = sync_dir(&self.dir).map_err(AdvanceError::CommittedSyncFailed);
        drop(lock);
        sync_res
    }
}

impl RollbackGuard for FileRollbackGuard {
    fn enroll(&self, id: [u8; 32]) -> Result<(), Abort> {
        let path = self.path(id);
        let fail = |_| Abort("rollback authority enrollment");
        let initial = encode_wal_header();
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(fail)?;
        f.write_all(&initial).map_err(fail)?;
        f.sync_all().map_err(fail)?;
        let lock = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(append_suffix(&path, ".lock"))
            .map_err(fail)?;
        lock.sync_all().map_err(fail)?;
        Self::sync_dir(&self.dir)
    }

    fn advance(&self, id: [u8; 32], expected: u64) -> Result<(), Abort> {
        self.advance_atomic(id, expected)
            .map_err(AdvanceError::into_abort)
    }

    fn advance_atomic(&self, id: [u8; 32], expected: u64) -> Result<(), AdvanceError> {
        self.advance_with_sync_dir(id, expected, Self::sync_dir)
    }

    fn append_wal_atomic(
        &self,
        id: [u8; 32],
        expected: u64,
        record_count: u64,
        frames: &[u8],
    ) -> Result<(), AdvanceError> {
        self.append_wal_with_sync(id, expected, record_count, frames, |f| {
            f.sync_all().map_err(|_| Abort("rollback authority fsync"))
        })
    }

    fn commit_state_atomic(
        &self,
        id: [u8; 32],
        expected: u64,
        snapshot: &[u8],
    ) -> Result<(), AdvanceError> {
        self.commit_state_with_sync_dir(id, expected, snapshot, Self::sync_dir)
    }

    fn load_state(&self, id: [u8; 32]) -> Result<Vec<u8>, Abort> {
        let path = self.path(id);
        let lock = Self::acquire_lock(&path)?;
        let bytes = std::fs::read(&path).map_err(|_| Abort("rollback authority unavailable"))?;
        drop(lock);
        Ok(bytes)
    }
}

#[cfg(test)]
type EphemeralMap = std::collections::HashMap<[u8; 32], (u64, Vec<u8>)>;

#[cfg(test)]
#[derive(Default)]
pub(crate) struct EphemeralGuard(std::sync::Mutex<EphemeralMap>);

#[cfg(test)]
impl RollbackGuard for EphemeralGuard {
    fn enroll(&self, id: [u8; 32]) -> Result<(), Abort> {
        let mut m = self.0.lock().unwrap();
        if m.contains_key(&id) {
            return Err(Abort("rollback authority enrollment"));
        }
        m.insert(id, (0, encode_wal_header().to_vec()));
        Ok(())
    }

    fn advance(&self, id: [u8; 32], expected: u64) -> Result<(), Abort> {
        let mut m = self.0.lock().unwrap();
        let (r, wal) = m.get_mut(&id).ok_or(Abort("rollback authority missing"))?;
        if *r != expected {
            return Err(Abort("key state rollback detected"));
        }
        let next = apply_commit_outcome(expected, CommitOutcome::Durable)
            .ok_or(Abort("key state revision exhausted"))?;
        wal.extend_from_slice(&encode_wal_rev_frame(next));
        *r = next;
        Ok(())
    }

    fn append_wal_atomic(
        &self,
        id: [u8; 32],
        expected: u64,
        record_count: u64,
        frames: &[u8],
    ) -> Result<(), AdvanceError> {
        let next = validate_incoming_wal_frames(expected, record_count, frames)
            .map_err(AdvanceError::Uncommitted)?;
        let mut m = self.0.lock().unwrap();
        let (r, wal) = m.get_mut(&id).ok_or(AdvanceError::Uncommitted(Abort(
            "rollback authority missing",
        )))?;
        if *r != expected {
            return Err(AdvanceError::Uncommitted(Abort(
                "key state rollback detected",
            )));
        }
        wal.extend_from_slice(frames);
        *r = next;
        Ok(())
    }

    fn load_state(&self, id: [u8; 32]) -> Result<Vec<u8>, Abort> {
        let m = self.0.lock().unwrap();
        m.get(&id)
            .map(|(_, wal)| wal.clone())
            .ok_or(Abort("rollback authority missing"))
    }
}

pub(crate) fn id(pk: &[u8], party: u8) -> [u8; 32] {
    let mut hasher = Shake256::default();
    hasher.update(b"Aker/rollback-key/v2");
    hasher.update(&[party]);
    hasher.update(pk);
    let mut out = [0u8; 32];
    hasher.finalize_xof_into(&mut out);
    out
}

pub(crate) type Guard = Arc<dyn RollbackGuard>;
