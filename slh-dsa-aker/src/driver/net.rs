//! Authenticated encrypted transports for two-party Aker.
//!
//! No plaintext TCP transport is exposed in the production API. All peer communication
//! over `EncryptedChannel` and `EncryptedTcp` is protected with ChaCha20-Poly1305 using
//! per-direction 256-bit keys derived from the shared 32-byte session key + party direction,
//! monotonic u64 sequence nonces, and AAD binding direction, sequence number, and word count.
use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{ChaCha20Poly1305, Key, Nonce};
use slh_dsa_aker_core::shake::Sponge;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::mpsc::{channel, Receiver, Sender};
use std::time::Duration;
use zeroize::Zeroize;

/// Protocol abort error (never panics on peer misbehavior or transport errors).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Abort(pub &'static str);

impl std::fmt::Display for Abort {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for Abort {}

/// Message-framed transport trait carrying vectors of u64 words.
pub trait Net: Send {
    fn send(&mut self, msg: Vec<u64>) -> Result<(), Abort>;
    fn recv(&mut self, max_words: usize) -> Result<Vec<u64>, Abort>;
    fn recv_long(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        self.recv(max_words)
    }
}

/// Raw byte-frame transport trait underlying `EncryptedChannel`.
pub trait ByteTransport: Send {
    fn send_bytes(&mut self, frame: Vec<u8>) -> Result<(), Abort>;
    fn recv_bytes(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort>;
    fn recv_bytes_long(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
        self.recv_bytes(max_bytes)
    }
}

#[derive(Default, Clone, Copy, Debug)]
pub struct Stats {
    pub messages: u64,
    pub bytes: u64,
}

/// Largest accepted plaintext frame in u64 words: 2^26 words = 512 MiB.
pub const MAX_FRAME_WORDS: u64 = 1 << 26;
/// Poly1305 authentication tag length in bytes.
pub const AEAD_TAG_LEN: usize = 16;
/// Overhead per encrypted frame: 8-byte seq + 8-byte word_count + 16-byte AEAD tag.
pub const FRAME_OVERHEAD: usize = 16 + AEAD_TAG_LEN;

/// Default per-operation TCP timeout.
pub const DEFAULT_TCP_TIMEOUT: Duration = Duration::from_secs(600);
/// Default long-wait timeout (P1 waiting for P0's randomizer search).
pub const DEFAULT_LONG_WAIT: Duration = Duration::from_secs(6 * 3600);

/// In-process byte-frame channel (for local testing and wrapping inside `EncryptedChannel`).
pub struct Chan {
    tx: Sender<Vec<u8>>,
    rx: Receiver<Vec<u8>>,
}

/// Create a connected pair of raw in-process byte channels.
pub fn raw_chan_pair() -> (Chan, Chan) {
    let (t0, r1) = channel();
    let (t1, r0) = channel();
    (Chan { tx: t0, rx: r0 }, Chan { tx: t1, rx: r1 })
}

impl ByteTransport for Chan {
    fn send_bytes(&mut self, frame: Vec<u8>) -> Result<(), Abort> {
        self.tx.send(frame).map_err(|_| Abort("peer hung up"))
    }

    fn recv_bytes(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
        let m = self.rx.recv().map_err(|_| Abort("peer hung up"))?;
        if m.len() > max_bytes {
            return Err(Abort("oversized frame"));
        }
        Ok(m)
    }
}

/// Internal length-prefixed TCP byte framer (NOT exported as a plaintext `Net`; only used
/// inside `EncryptedTcp` so plaintext TCP is impossible through the production API).
struct RawTcpBytes {
    s: TcpStream,
    timeout: Duration,
    long_wait: Duration,
}

fn io_abort(e: std::io::Error, other: &'static str) -> Abort {
    match e.kind() {
        std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut => Abort("tcp timeout"),
        _ => Abort(other),
    }
}

impl ByteTransport for RawTcpBytes {
    fn send_bytes(&mut self, frame: Vec<u8>) -> Result<(), Abort> {
        let mut header = [0u8; 8];
        header.copy_from_slice(&(frame.len() as u64).to_le_bytes());
        self.s.write_all(&header).map_err(|e| io_abort(e, "tcp send failed"))?;
        self.s.write_all(&frame).map_err(|e| io_abort(e, "tcp send failed"))
    }

    fn recv_bytes(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
        let mut header = [0u8; 8];
        self.s.read_exact(&mut header).map_err(|e| io_abort(e, "tcp recv failed"))?;
        let n = u64::from_le_bytes(header);
        if n > max_bytes as u64 {
            return Err(Abort("oversized frame"));
        }
        let mut buf = vec![0u8; n as usize];
        self.s.read_exact(&mut buf).map_err(|e| io_abort(e, "tcp recv failed"))?;
        Ok(buf)
    }

    fn recv_bytes_long(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
        self.s.set_read_timeout(Some(self.long_wait)).ok();
        let r = self.recv_bytes(max_bytes);
        self.s.set_read_timeout(Some(self.timeout)).ok();
        r
    }
}

fn derive_dir_key(session_key: &[u8; 32], dir_tag: &[u8]) -> [u8; 32] {
    let mut s = Sponge::new();
    s.absorb(b"Aker/EncryptedChannel/v2");
    s.absorb(dir_tag);
    s.absorb(session_key);
    let mut out = [0u8; 32];
    s.finish(&mut out);
    out
}

fn build_nonce(dir_byte: u8, seq: u64) -> [u8; 12] {
    let mut n = [0u8; 12];
    n[0] = dir_byte;
    n[1] = b'A';
    n[2] = b'K';
    n[3] = 2;
    n[4..12].copy_from_slice(&seq.to_le_bytes());
    n
}

fn build_aad(dir_byte: u8, seq: u64, word_count: u64) -> [u8; 25] {
    let mut aad = [0u8; 25];
    aad[0..8].copy_from_slice(b"AkerFrm2");
    aad[8] = dir_byte;
    aad[9..17].copy_from_slice(&seq.to_le_bytes());
    aad[17..25].copy_from_slice(&word_count.to_le_bytes());
    aad
}

/// Authenticated encrypted channel using ChaCha20-Poly1305 with per-direction keys
/// and monotonic 64-bit sequence nonces.
pub struct EncryptedChannel<T: ByteTransport> {
    inner: T,
    send_key: [u8; 32],
    recv_key: [u8; 32],
    send_dir: u8,
    recv_dir: u8,
    send_seq: u64,
    recv_seq: u64,
}

impl<T: ByteTransport> Drop for EncryptedChannel<T> {
    fn drop(&mut self) {
        self.send_key.zeroize();
        self.recv_key.zeroize();
    }
}

impl<T: ByteTransport> EncryptedChannel<T> {
    /// Wrap `inner` with ChaCha20-Poly1305 authenticated encryption derived from `session_key`
    /// and `party_id` (0 or 1).
    pub fn new(inner: T, session_key: &[u8; 32], party_id: u8) -> Result<Self, Abort> {
        if party_id > 1 {
            return Err(Abort("invalid party id for encrypted channel"));
        }
        let k01 = derive_dir_key(session_key, b"0->1");
        let k10 = derive_dir_key(session_key, b"1->0");
        let (send_key, recv_key, send_dir, recv_dir) = if party_id == 0 {
            (k01, k10, 0u8, 1u8)
        } else {
            (k10, k01, 1u8, 0u8)
        };
        Ok(Self {
            inner,
            send_key,
            recv_key,
            send_dir,
            recv_dir,
            send_seq: 0,
            recv_seq: 0,
        })
    }

    fn max_wire_bytes(max_words: usize) -> Result<usize, Abort> {
        let clamped = (max_words as u64).min(MAX_FRAME_WORDS) as usize;
        clamped
            .checked_mul(8)
            .and_then(|b| b.checked_add(FRAME_OVERHEAD))
            .ok_or(Abort("frame size overflow"))
    }

    fn decrypt_frame(&mut self, frame: Vec<u8>, max_words: usize) -> Result<Vec<u64>, Abort> {
        if frame.len() < FRAME_OVERHEAD {
            return Err(Abort("transport authentication failed"));
        }
        let seq = u64::from_le_bytes(frame[0..8].try_into().unwrap());
        let word_count = u64::from_le_bytes(frame[8..16].try_into().unwrap());
        if seq != self.recv_seq {
            return Err(Abort("transport authentication failed"));
        }
        if word_count > MAX_FRAME_WORDS || word_count > max_words as u64 {
            return Err(Abort("oversized frame"));
        }
        let expected_ct_len = (word_count as usize)
            .checked_mul(8)
            .and_then(|b| b.checked_add(AEAD_TAG_LEN))
            .ok_or(Abort("frame size overflow"))?;
        let ct = &frame[16..];
        if ct.len() != expected_ct_len {
            return Err(Abort("transport authentication failed"));
        }
        let cipher = ChaCha20Poly1305::new(Key::from_slice(&self.recv_key));
        let nonce_bytes = build_nonce(self.recv_dir, seq);
        let aad = build_aad(self.recv_dir, seq, word_count);
        let mut pt = cipher
            .decrypt(
                Nonce::from_slice(&nonce_bytes),
                Payload { msg: ct, aad: &aad },
            )
            .map_err(|_| Abort("transport authentication failed"))?;
        self.recv_seq = self
            .recv_seq
            .checked_add(1)
            .ok_or(Abort("transport nonce exhausted"))?;
        let words: Vec<u64> = pt
            .chunks_exact(8)
            .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
            .collect();
        pt.zeroize();
        Ok(words)
    }
}

impl<T: ByteTransport> Net for EncryptedChannel<T> {
    fn send(&mut self, msg: Vec<u64>) -> Result<(), Abort> {
        let word_count = msg.len() as u64;
        if word_count > MAX_FRAME_WORDS {
            return Err(Abort("oversized frame"));
        }
        let seq = self.send_seq;
        let next_seq = seq
            .checked_add(1)
            .ok_or(Abort("transport nonce exhausted"))?;
        let mut pt = Vec::with_capacity(msg.len() * 8);
        for w in &msg {
            pt.extend_from_slice(&w.to_le_bytes());
        }
        let cipher = ChaCha20Poly1305::new(Key::from_slice(&self.send_key));
        let nonce_bytes = build_nonce(self.send_dir, seq);
        let aad = build_aad(self.send_dir, seq, word_count);
        let ct = cipher
            .encrypt(
                Nonce::from_slice(&nonce_bytes),
                Payload { msg: &pt, aad: &aad },
            )
            .map_err(|_| Abort("transport encryption failed"))?;
        pt.zeroize();
        let mut frame = Vec::with_capacity(16 + ct.len());
        frame.extend_from_slice(&seq.to_le_bytes());
        frame.extend_from_slice(&word_count.to_le_bytes());
        frame.extend_from_slice(&ct);
        self.send_seq = next_seq;
        self.inner.send_bytes(frame)
    }

    fn recv(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        let max_bytes = Self::max_wire_bytes(max_words)?;
        let frame = self.inner.recv_bytes(max_bytes)?;
        self.decrypt_frame(frame, max_words)
    }

    fn recv_long(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        let max_bytes = Self::max_wire_bytes(max_words)?;
        let frame = self.inner.recv_bytes_long(max_bytes)?;
        self.decrypt_frame(frame, max_words)
    }
}

/// Create a connected pair of ChaCha20-Poly1305 authenticated in-process channels.
pub fn encrypted_chan_pair(
    session_key: &[u8; 32],
) -> Result<(EncryptedChannel<Chan>, EncryptedChannel<Chan>), Abort> {
    let (c0, c1) = raw_chan_pair();
    Ok((
        EncryptedChannel::new(c0, session_key, 0)?,
        EncryptedChannel::new(c1, session_key, 1)?,
    ))
}

/// Authenticated encrypted TCP transport (ChaCha20-Poly1305 over TcpStream).
pub struct EncryptedTcp {
    ch: EncryptedChannel<RawTcpBytes>,
}

impl EncryptedTcp {
    pub fn new(s: TcpStream, session_key: &[u8; 32], party_id: u8) -> Result<Self, Abort> {
        Self::with_timeouts(s, session_key, party_id, DEFAULT_TCP_TIMEOUT, DEFAULT_LONG_WAIT)
    }

    pub fn with_timeouts(
        s: TcpStream,
        session_key: &[u8; 32],
        party_id: u8,
        timeout: Duration,
        long_wait: Duration,
    ) -> Result<Self, Abort> {
        s.set_nodelay(true).ok();
        s.set_read_timeout(Some(timeout)).ok();
        s.set_write_timeout(Some(timeout)).ok();
        let raw = RawTcpBytes { s, timeout, long_wait };
        Ok(Self { ch: EncryptedChannel::new(raw, session_key, party_id)? })
    }
}

impl Net for EncryptedTcp {
    fn send(&mut self, msg: Vec<u64>) -> Result<(), Abort> {
        self.ch.send(msg)
    }

    fn recv(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        self.ch.recv(max_words)
    }

    fn recv_long(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        self.ch.recv_long(max_words)
    }
}
