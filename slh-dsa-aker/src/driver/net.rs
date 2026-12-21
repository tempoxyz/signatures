//! Authenticated encrypted transports for two-party Aker over the Noise Protocol Framework.
//!
//! No plaintext TCP transport is exposed in the production API. All peer communication
//! over `EncryptedChannel` and `EncryptedTcp` runs a 3-message mutual-authentication
//! ephemeral Diffie-Hellman handshake (`Noise_XX_25519_ChaChaPoly_BLAKE2s`) via `snow`
//! and uses `snow::TransportState` with automatic chunking for large Keccak frames.
use ctutils::CtEq;
use snow::params::NoiseParams;
use snow::{Builder, TransportState};
use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::mpsc::{channel, Receiver, Sender};
use std::time::Duration;
use zeroize::{Zeroize, Zeroizing};

/// Noise protocol pattern used by all Aker authenticated channels.
pub const NOISE_PATTERN: &str = "Noise_XX_25519_ChaChaPoly_BLAKE2s";

/// Maximum Noise wire message size per specification (65,535 bytes including 16-byte tag).
pub const NOISE_MAX_MSG: usize = 65535;
/// Poly1305 authentication tag length in bytes.
pub const AEAD_TAG_LEN: usize = 16;
/// Maximum plaintext bytes carried in a single Noise transport chunk.
pub const NOISE_MAX_PLAINTEXT: usize = NOISE_MAX_MSG - AEAD_TAG_LEN;
/// Plaintext u64 words in the first chunk (after the 8-byte encrypted word-count header).
const CHUNK_FIRST_WORDS: usize = (NOISE_MAX_PLAINTEXT - 8) / 8;
/// Plaintext u64 words in each subsequent chunk.
const CHUNK_NEXT_WORDS: usize = NOISE_MAX_PLAINTEXT / 8;

/// Largest accepted plaintext frame in u64 words: 2^26 words = 512 MiB.
pub const MAX_FRAME_WORDS: u64 = 1 << 26;

/// Default per-operation TCP timeout.
pub const DEFAULT_TCP_TIMEOUT: Duration = Duration::from_secs(600);
/// Default long-wait timeout (P1 waiting for P0's randomizer search).
pub const DEFAULT_LONG_WAIT: Duration = Duration::from_secs(6 * 3600);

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
    /// Full-duplex send and receive of one message frame.
    ///
    /// Socket-backed transports such as `EncryptedTcp` override this to send and receive
    /// concurrently so simultaneous large frames never deadlock on finite TCP socket buffers.
    fn exchange(&mut self, out: Vec<u64>, max_in: usize) -> Result<Vec<u64>, Abort> {
        self.send(out)?;
        self.recv(max_in)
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

/// Static X25519 keypair for `Noise_XX_25519_ChaChaPoly_BLAKE2s` mutual authentication.
/// The private scalar is wrapped in `Zeroizing` and wiped on drop.
pub struct StaticKeypair {
    private: Zeroizing<[u8; 32]>,
    public: [u8; 32],
}

fn noise_params() -> Result<NoiseParams, Abort> {
    NOISE_PATTERN
        .parse()
        .map_err(|_| Abort("invalid noise protocol parameters"))
}

impl StaticKeypair {
    /// Generate a fresh X25519 static keypair using `snow`'s CSPRNG.
    pub fn generate() -> Result<Self, Abort> {
        let mut kp = Builder::new(noise_params()?)
            .generate_keypair()
            .map_err(|_| Abort("noise keypair generation failed"))?;
        if kp.private.len() != 32 || kp.public.len() != 32 {
            kp.private.zeroize();
            return Err(Abort("unexpected noise key length"));
        }
        let mut private = Zeroizing::new([0u8; 32]);
        private.copy_from_slice(&kp.private);
        kp.private.zeroize();
        let mut public = [0u8; 32];
        public.copy_from_slice(&kp.public);
        Ok(Self { private, public })
    }

    /// The 32-byte X25519 static public key.
    pub fn public(&self) -> &[u8; 32] {
        &self.public
    }
}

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

fn send_tcp_frame(stream: &mut TcpStream, frame: &[u8]) -> Result<(), Abort> {
    let mut header = [0u8; 8];
    header.copy_from_slice(&(frame.len() as u64).to_le_bytes());
    stream
        .write_all(&header)
        .map_err(|e| io_abort(e, "tcp send failed"))?;
    stream
        .write_all(frame)
        .map_err(|e| io_abort(e, "tcp send failed"))
}

impl ByteTransport for RawTcpBytes {
    fn send_bytes(&mut self, frame: Vec<u8>) -> Result<(), Abort> {
        send_tcp_frame(&mut self.s, &frame)
    }

    fn recv_bytes(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
        let mut header = [0u8; 8];
        self.s
            .read_exact(&mut header)
            .map_err(|e| io_abort(e, "tcp recv failed"))?;
        let n = u64::from_le_bytes(header);
        if n > max_bytes as u64 {
            return Err(Abort("oversized frame"));
        }
        let mut buf = vec![0u8; n as usize];
        self.s
            .read_exact(&mut buf)
            .map_err(|e| io_abort(e, "tcp recv failed"))?;
        Ok(buf)
    }

    fn recv_bytes_long(&mut self, max_bytes: usize) -> Result<Vec<u8>, Abort> {
        self.s.set_read_timeout(Some(self.long_wait)).ok();
        let r = self.recv_bytes(max_bytes);
        self.s.set_read_timeout(Some(self.timeout)).ok();
        r
    }
}

fn verify_remote_static(
    transport: &TransportState,
    expected_remote_pub: &[u8; 32],
) -> Result<(), Abort> {
    let Some(remote) = transport.get_remote_static() else {
        return Err(Abort("missing peer static key"));
    };
    let ok: bool = remote.ct_eq(expected_remote_pub.as_slice()).into();
    if !ok {
        return Err(Abort("peer static key mismatch"));
    }
    Ok(())
}

/// Authenticated encrypted channel backed by `snow::TransportState` after a 3-message
/// `Noise_XX_25519_ChaChaPoly_BLAKE2s` mutual-authentication handshake, with automatic
/// chunking for arbitrary-size Keccak frames.
pub struct EncryptedChannel<T: ByteTransport> {
    inner: T,
    transport: TransportState,
    failed: bool,
}

impl<T: ByteTransport> EncryptedChannel<T> {
    /// Perform the 3-message `Noise_XX_25519_ChaChaPoly_BLAKE2s` handshake over `inner`.
    ///
    /// Party 0 acts as the Noise initiator and Party 1 acts as the Noise responder.
    /// The peer's authenticated X25519 static public key is mandatorily verified in constant
    /// time against `expected_remote_pub` via `ctutils::CtEq` before returning.
    pub fn handshake(
        mut inner: T,
        party_id: u8,
        local_key: &StaticKeypair,
        expected_remote_pub: &[u8; 32],
    ) -> Result<Self, Abort> {
        if party_id > 1 {
            return Err(Abort("invalid party id for encrypted channel"));
        }
        let builder = Builder::new(noise_params()?)
            .local_private_key(&*local_key.private)
            .map_err(|_| Abort("noise handshake init failed"))?;
        let mut hs = if party_id == 0 {
            builder.build_initiator()
        } else {
            builder.build_responder()
        }
        .map_err(|_| Abort("noise handshake init failed"))?;

        let mut buf = Zeroizing::new(vec![0u8; NOISE_MAX_MSG]);
        if party_id == 0 {
            // -> e
            let n1 = hs
                .write_message(&[], &mut buf)
                .map_err(|_| Abort("noise handshake failed"))?;
            inner.send_bytes(buf[..n1].to_vec())?;
            // <- e, ee, s, es
            let msg2 = inner.recv_bytes(NOISE_MAX_MSG)?;
            hs.read_message(&msg2, &mut buf)
                .map_err(|_| Abort("noise handshake failed"))?;
            // -> s, se
            let n3 = hs
                .write_message(&[], &mut buf)
                .map_err(|_| Abort("noise handshake failed"))?;
            inner.send_bytes(buf[..n3].to_vec())?;
        } else {
            // -> e
            let msg1 = inner.recv_bytes(NOISE_MAX_MSG)?;
            hs.read_message(&msg1, &mut buf)
                .map_err(|_| Abort("noise handshake failed"))?;
            // <- e, ee, s, es
            let n2 = hs
                .write_message(&[], &mut buf)
                .map_err(|_| Abort("noise handshake failed"))?;
            inner.send_bytes(buf[..n2].to_vec())?;
            // -> s, se
            let msg3 = inner.recv_bytes(NOISE_MAX_MSG)?;
            hs.read_message(&msg3, &mut buf)
                .map_err(|_| Abort("noise handshake failed"))?;
        }

        let transport = hs
            .into_transport_mode()
            .map_err(|_| Abort("noise handshake failed"))?;
        verify_remote_static(&transport, expected_remote_pub)?;
        Ok(Self {
            inner,
            transport,
            failed: false,
        })
    }

    /// The authenticated X25519 static public key presented by the remote peer during handshake.
    pub fn remote_static_key(&self) -> Option<&[u8]> {
        self.transport.get_remote_static()
    }

    fn recv_impl(&mut self, max_words: usize, long_first: bool) -> Result<Vec<u64>, Abort> {
        if self.failed {
            return Err(Abort("transport authentication failed"));
        }
        let res = self.recv_chunks(max_words, long_first);
        if res.is_err() {
            self.failed = true;
        }
        res
    }

    fn encrypt_chunks(&mut self, msg: &[u64]) -> Result<Vec<Vec<u8>>, Abort> {
        let word_count = msg.len() as u64;
        if word_count > MAX_FRAME_WORDS {
            return Err(Abort("oversized frame"));
        }

        let mut pt_buf = Zeroizing::new(Vec::with_capacity(NOISE_MAX_PLAINTEXT));
        let mut ct_buf = vec![0u8; NOISE_MAX_MSG];
        let mut frames = Vec::new();

        let first_count = msg.len().min(CHUNK_FIRST_WORDS);
        pt_buf.clear();
        pt_buf.extend_from_slice(&word_count.to_le_bytes());
        for w in &msg[..first_count] {
            pt_buf.extend_from_slice(&w.to_le_bytes());
        }
        let n = self
            .transport
            .write_message(&pt_buf, &mut ct_buf)
            .map_err(|_| Abort("transport encryption failed"))?;
        frames.push(ct_buf[..n].to_vec());

        let mut offset = first_count;
        while offset < msg.len() {
            let end = (offset + CHUNK_NEXT_WORDS).min(msg.len());
            pt_buf.clear();
            for w in &msg[offset..end] {
                pt_buf.extend_from_slice(&w.to_le_bytes());
            }
            let n = self
                .transport
                .write_message(&pt_buf, &mut ct_buf)
                .map_err(|_| Abort("transport encryption failed"))?;
            frames.push(ct_buf[..n].to_vec());
            offset = end;
        }
        Ok(frames)
    }

    fn recv_chunks(&mut self, max_words: usize, long_first: bool) -> Result<Vec<u64>, Abort> {
        let first_frame = if long_first {
            self.inner.recv_bytes_long(NOISE_MAX_MSG)?
        } else {
            self.inner.recv_bytes(NOISE_MAX_MSG)?
        };
        let mut pt_buf = Zeroizing::new(vec![0u8; NOISE_MAX_PLAINTEXT]);
        let pt_len = self
            .transport
            .read_message(&first_frame, &mut pt_buf)
            .map_err(|_| Abort("transport authentication failed"))?;
        if pt_len < 8 || (pt_len - 8) % 8 != 0 {
            return Err(Abort("transport authentication failed"));
        }
        let word_count = u64::from_le_bytes(pt_buf[0..8].try_into().unwrap());
        if word_count > MAX_FRAME_WORDS || word_count > max_words as u64 {
            return Err(Abort("oversized frame"));
        }
        let total_words = word_count as usize;
        let expected_first = total_words.min(CHUNK_FIRST_WORDS);
        if (pt_len - 8) / 8 != expected_first {
            return Err(Abort("transport authentication failed"));
        }

        let mut out = Vec::with_capacity(total_words);
        for chunk in pt_buf[8..pt_len].as_chunks::<8>().0 {
            out.push(u64::from_le_bytes(*chunk));
        }

        while out.len() < total_words {
            let expected_words = (total_words - out.len()).min(CHUNK_NEXT_WORDS);
            let frame = self.inner.recv_bytes(NOISE_MAX_MSG)?;
            let n = self
                .transport
                .read_message(&frame, &mut pt_buf)
                .map_err(|_| Abort("transport authentication failed"))?;
            if n != expected_words * 8 {
                return Err(Abort("transport authentication failed"));
            }
            for chunk in pt_buf[..n].as_chunks::<8>().0 {
                out.push(u64::from_le_bytes(*chunk));
            }
        }
        Ok(out)
    }
}

impl<T: ByteTransport> Net for EncryptedChannel<T> {
    fn send(&mut self, msg: Vec<u64>) -> Result<(), Abort> {
        let msg = Zeroizing::new(msg);
        if self.failed {
            return Err(Abort("transport encryption failed"));
        }
        let word_count = msg.len() as u64;
        if word_count > MAX_FRAME_WORDS {
            self.failed = true;
            return Err(Abort("oversized frame"));
        }

        let mut pt_buf = Zeroizing::new(Vec::with_capacity(NOISE_MAX_PLAINTEXT));
        let mut ct_buf = vec![0u8; NOISE_MAX_MSG];

        // First chunk: encrypted 8-byte word_count header + up to CHUNK_FIRST_WORDS words.
        let first_count = msg.len().min(CHUNK_FIRST_WORDS);
        pt_buf.clear();
        pt_buf.extend_from_slice(&word_count.to_le_bytes());
        for w in &msg[..first_count] {
            pt_buf.extend_from_slice(&w.to_le_bytes());
        }
        let n = self
            .transport
            .write_message(&pt_buf, &mut ct_buf)
            .map_err(|_| {
                self.failed = true;
                Abort("transport encryption failed")
            })?;
        if let Err(e) = self.inner.send_bytes(ct_buf[..n].to_vec()) {
            self.failed = true;
            return Err(e);
        }

        // Subsequent chunks: up to CHUNK_NEXT_WORDS words each.
        let mut offset = first_count;
        while offset < msg.len() {
            let end = (offset + CHUNK_NEXT_WORDS).min(msg.len());
            pt_buf.clear();
            for w in &msg[offset..end] {
                pt_buf.extend_from_slice(&w.to_le_bytes());
            }
            let n = self
                .transport
                .write_message(&pt_buf, &mut ct_buf)
                .map_err(|_| {
                    self.failed = true;
                    Abort("transport encryption failed")
                })?;
            if let Err(e) = self.inner.send_bytes(ct_buf[..n].to_vec()) {
                self.failed = true;
                return Err(e);
            }
            offset = end;
        }
        Ok(())
    }

    fn recv(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        self.recv_impl(max_words, false)
    }

    fn recv_long(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        self.recv_impl(max_words, true)
    }
}

impl EncryptedChannel<RawTcpBytes> {
    /// Full-duplex encrypted TCP exchange: encrypts all outbound Noise chunks first, then
    /// streams outbound frames on a cloned `TcpStream` while concurrently reading and
    /// decrypting inbound chunks on the original stream so simultaneous large frames never
    /// deadlock on finite OS TCP socket buffers.
    fn exchange_tcp(&mut self, msg: Vec<u64>, max_in: usize) -> Result<Vec<u64>, Abort> {
        let msg = Zeroizing::new(msg);
        if self.failed {
            return Err(Abort("transport encryption failed"));
        }
        let frames = match self.encrypt_chunks(&msg) {
            Ok(f) => f,
            Err(e) => {
                self.failed = true;
                return Err(e);
            }
        };
        let mut tx_stream = match self.inner.s.try_clone() {
            Ok(s) => s,
            Err(_) => {
                self.failed = true;
                return Err(Abort("tcp clone failed"));
            }
        };
        let (send_res, recv_res) = std::thread::scope(|s| {
            let send_handle = s.spawn(move || {
                for frame in &frames {
                    if let Err(e) = send_tcp_frame(&mut tx_stream, frame) {
                        let _ = tx_stream.shutdown(std::net::Shutdown::Read);
                        return Err(e);
                    }
                }
                Ok(())
            });
            let recv_res = self.recv_chunks(max_in, false);
            if recv_res.is_err() {
                let _ = self.inner.s.shutdown(std::net::Shutdown::Both);
            }
            let send_res = send_handle
                .join()
                .unwrap_or(Err(Abort("tcp send thread panicked")));
            (send_res, recv_res)
        });
        match (send_res, recv_res) {
            (Ok(()), Ok(in_msg)) => Ok(in_msg),
            (Err(e), _) | (_, Err(e)) => {
                self.failed = true;
                Err(e)
            }
        }
    }
}

/// Run the 3-message `Noise_XX_25519_ChaChaPoly_BLAKE2s` mutual-authentication handshake
/// across a pair of connected transports, pinning each side's static public key.
pub fn handshake_pair<T0: ByteTransport, T1: ByteTransport>(
    t0: T0,
    t1: T1,
    kp0: &StaticKeypair,
    kp1: &StaticKeypair,
) -> Result<(EncryptedChannel<T0>, EncryptedChannel<T1>), Abort> {
    let pub0 = *kp0.public();
    let pub1 = *kp1.public();
    let (r0, r1) = std::thread::scope(|s| {
        let h0 = s.spawn(move || EncryptedChannel::handshake(t0, 0, kp0, &pub1));
        let h1 = s.spawn(move || EncryptedChannel::handshake(t1, 1, kp1, &pub0));
        (
            h0.join().unwrap_or(Err(Abort("noise handshake panicked"))),
            h1.join().unwrap_or(Err(Abort("noise handshake panicked"))),
        )
    });
    Ok((r0?, r1?))
}

/// Create a connected pair of `Noise_XX_25519_ChaChaPoly_BLAKE2s` authenticated in-process channels
/// with fresh static X25519 keypairs mutually verified via the 3-message XX handshake.
pub fn encrypted_chan_pair() -> Result<(EncryptedChannel<Chan>, EncryptedChannel<Chan>), Abort> {
    let kp0 = StaticKeypair::generate()?;
    let kp1 = StaticKeypair::generate()?;
    let (c0, c1) = raw_chan_pair();
    handshake_pair(c0, c1, &kp0, &kp1)
}

/// Authenticated encrypted TCP transport (`Noise_XX_25519_ChaChaPoly_BLAKE2s` over `TcpStream`).
pub struct EncryptedTcp {
    ch: EncryptedChannel<RawTcpBytes>,
}

impl EncryptedTcp {
    /// Perform a `Noise_XX_25519_ChaChaPoly_BLAKE2s` handshake over `s` with default timeouts
    /// and mandatory remote static public key pinning.
    pub fn handshake(
        s: TcpStream,
        party_id: u8,
        local_key: &StaticKeypair,
        expected_remote_pub: &[u8; 32],
    ) -> Result<Self, Abort> {
        Self::with_timeouts(
            s,
            party_id,
            local_key,
            expected_remote_pub,
            DEFAULT_TCP_TIMEOUT,
            DEFAULT_LONG_WAIT,
        )
    }

    /// Perform a `Noise_XX_25519_ChaChaPoly_BLAKE2s` handshake over `s` with custom timeouts
    /// and mandatory remote static public key pinning.
    pub fn with_timeouts(
        s: TcpStream,
        party_id: u8,
        local_key: &StaticKeypair,
        expected_remote_pub: &[u8; 32],
        timeout: Duration,
        long_wait: Duration,
    ) -> Result<Self, Abort> {
        s.set_nodelay(true).ok();
        s.set_read_timeout(Some(timeout)).ok();
        s.set_write_timeout(Some(timeout)).ok();
        let raw = RawTcpBytes {
            s,
            timeout,
            long_wait,
        };
        Ok(Self {
            ch: EncryptedChannel::handshake(raw, party_id, local_key, expected_remote_pub)?,
        })
    }

    /// The authenticated X25519 static public key presented by the remote peer.
    pub fn remote_static_key(&self) -> Option<&[u8]> {
        self.ch.remote_static_key()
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

    fn exchange(&mut self, out: Vec<u64>, max_in: usize) -> Result<Vec<u64>, Abort> {
        self.ch.exchange_tcp(out, max_in)
    }
}
