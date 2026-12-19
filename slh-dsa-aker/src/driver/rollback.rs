//! Monotonic rollback-protection guard with collision-free lock and temp file naming.
//!
//! Distinguishes pre-rename failures (`AdvanceError::Uncommitted`) from post-rename
//! directory-fsync failures (`AdvanceError::CommittedSyncFailed`) so in-memory and
//! on-disk revisions stay in step and a transient `sync_dir` error never bricks a key.
use crate::driver::net::Abort;
use shake::digest::{ExtendableOutput, Update};
use shake::Shake256;
use std::ffi::OsString;
use std::io::Write;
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

/// Error returned when advancing a rollback guard fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdvanceError {
    /// Failed before the atomic rename; on-disk revision is still `expected`.
    Uncommitted(Abort),
    /// Atomic rename succeeded (on-disk revision is now `expected + 1`),
    /// but the subsequent directory `fsync` failed. Callers MUST advance their
    /// in-memory revision to match disk while failing closed on the current operation.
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

    /// Advance the revision while distinguishing pre-rename failures from post-rename
    /// directory sync failures so callers keep in-memory and on-disk revisions in step.
    fn advance_atomic(&self, id: [u8; 32], expected: u64) -> Result<(), AdvanceError> {
        self.advance(id, expected)
            .map_err(AdvanceError::Uncommitted)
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

    pub(crate) fn advance_with_sync_dir(
        &self,
        id: [u8; 32],
        expected: u64,
        sync_dir: impl FnOnce(&Path) -> Result<(), Abort>,
    ) -> Result<(), AdvanceError> {
        let path = self.path(id);
        let fail = |_| AdvanceError::Uncommitted(Abort("rollback authority unavailable"));
        let lock = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(append_suffix(&path, ".lock"))
            .map_err(fail)?;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
        loop {
            match lock.try_lock() {
                Ok(()) => break,
                Err(std::fs::TryLockError::WouldBlock) if std::time::Instant::now() < deadline => {
                    std::thread::sleep(std::time::Duration::from_millis(5))
                }
                Err(_) => return Err(AdvanceError::Uncommitted(Abort("rollback authority lock"))),
            }
        }
        let revision = std::fs::read_to_string(&path)
            .map_err(fail)?
            .trim()
            .parse::<u64>()
            .map_err(|_| AdvanceError::Uncommitted(Abort("rollback authority corrupt")))?;
        if revision != expected {
            return Err(AdvanceError::Uncommitted(Abort(
                "key state rollback detected",
            )));
        }
        let next = expected
            .checked_add(1)
            .ok_or(AdvanceError::Uncommitted(Abort(
                "key state revision exhausted",
            )))?;
        let tmp = unique_tmp_path(&path);
        let write_res = (|| -> std::io::Result<()> {
            let mut f = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp)?;
            writeln!(f, "{next}")?;
            f.sync_all()?;
            std::fs::rename(&tmp, &path)?;
            Ok(())
        })();
        if let Err(e) = write_res {
            let _ = std::fs::remove_file(&tmp);
            return Err(fail(e));
        }
        // Rename succeeded: on-disk revision is now `next`. Report any directory fsync
        // failure as `CommittedSyncFailed` so callers advance their in-memory revision
        // to match disk and never brick the signing key on a transient fsync error.
        let sync_res = sync_dir(&self.dir).map_err(AdvanceError::CommittedSyncFailed);
        drop(lock);
        sync_res
    }
}

impl RollbackGuard for FileRollbackGuard {
    fn enroll(&self, id: [u8; 32]) -> Result<(), Abort> {
        let path = self.path(id);
        let fail = |_| Abort("rollback authority enrollment");
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(fail)?;
        writeln!(f, "0").map_err(fail)?;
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
}

#[cfg(test)]
#[derive(Default)]
pub(crate) struct EphemeralGuard(std::sync::Mutex<std::collections::HashMap<[u8; 32], u64>>);

#[cfg(test)]
impl RollbackGuard for EphemeralGuard {
    fn enroll(&self, id: [u8; 32]) -> Result<(), Abort> {
        let mut m = self.0.lock().unwrap();
        if m.contains_key(&id) {
            return Err(Abort("rollback authority enrollment"));
        }
        m.insert(id, 0);
        Ok(())
    }

    fn advance(&self, id: [u8; 32], expected: u64) -> Result<(), Abort> {
        let mut m = self.0.lock().unwrap();
        let r = m.get_mut(&id).ok_or(Abort("rollback authority missing"))?;
        if *r != expected {
            return Err(Abort("key state rollback detected"));
        }
        *r += 1;
        Ok(())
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
