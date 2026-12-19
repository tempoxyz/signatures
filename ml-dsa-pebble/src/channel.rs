//! Authenticated encrypted transport wrapper using AES-256-GCM.
//!
//! Every message between parties is encrypted and authenticated with:
//! - a per-direction 256-bit key (zeroized on drop),
//! - a strictly monotonic 64-bit sequence counter in the 96-bit AEAD nonce (no replay/reordering),
//! - canonical AAD binding `(phase, round, from, to, tag)` (no cross-phase/cross-party swap).

use aes_gcm::{
    Aes256Gcm, KeyInit, Nonce,
    aead::{Aead, Payload},
};
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use zeroize::{Zeroize, ZeroizeOnDrop};

/// Metadata bound into the AEAD Additional Authenticated Data (AAD).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelMeta<'a> {
    pub phase: &'a str,
    pub round: usize,
    pub from: usize,
    pub to: usize,
    pub tag: &'a str,
}

impl<'a> ChannelMeta<'a> {
    fn aad_bytes(&self) -> Vec<u8> {
        let mut aad = Vec::with_capacity(64);
        aad.extend_from_slice(b"pebble/enc-chan/v1");
        aad.extend_from_slice(&(self.phase.len() as u64).to_le_bytes());
        aad.extend_from_slice(self.phase.as_bytes());
        aad.extend_from_slice(&(self.round as u64).to_le_bytes());
        aad.extend_from_slice(&(self.from as u64).to_le_bytes());
        aad.extend_from_slice(&(self.to as u64).to_le_bytes());
        aad.extend_from_slice(&(self.tag.len() as u64).to_le_bytes());
        aad.extend_from_slice(self.tag.as_bytes());
        aad
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChannelError {
    NonceExhausted,
    AuthenticationFailed,
    SequenceMismatch,
    MalformedFrame,
}

/// One directed authenticated encrypted channel from `from` to `to`.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct EncryptedChannel {
    key: [u8; 32],
    dir_tag: u32,
    send_seq: u64,
    recv_seq: u64,
}

impl EncryptedChannel {
    /// Derive a directed channel key from a shared secret and endpoints.
    pub fn derive(shared_secret: &[u8; 32], from: usize, to: usize) -> Self {
        let mut shake = Shake256::default();
        shake.update(b"pebble/channel-key/v1");
        shake.update(shared_secret);
        shake.update(&(from as u64).to_le_bytes());
        shake.update(&(to as u64).to_le_bytes());
        let mut key = [0u8; 32];
        shake.finalize_xof().read(&mut key);
        let dir_tag = ((from as u32) << 16) ^ (to as u32);
        Self {
            key,
            dir_tag,
            send_seq: 0,
            recv_seq: 0,
        }
    }

    fn make_nonce(&self, seq: u64) -> [u8; 12] {
        let mut n = [0u8; 12];
        n[..4].copy_from_slice(&self.dir_tag.to_le_bytes());
        n[4..12].copy_from_slice(&seq.to_le_bytes());
        n
    }

    /// Encrypt and authenticate `plaintext` under `meta`, advancing `send_seq`.
    /// Frame format: `seq (8 B LE) || ciphertext || gcm_tag (16 B)`.
    pub fn seal(&mut self, meta: &ChannelMeta<'_>, plaintext: &[u8]) -> Result<Vec<u8>, ChannelError> {
        let seq = self.send_seq;
        self.send_seq = self.send_seq.checked_add(1).ok_or(ChannelError::NonceExhausted)?;
        let nonce_bytes = self.make_nonce(seq);
        let aad = meta.aad_bytes();
        let cipher = Aes256Gcm::new_from_slice(&self.key).map_err(|_| ChannelError::AuthenticationFailed)?;
        let ct = cipher
            .encrypt(
                Nonce::from_slice(&nonce_bytes),
                Payload {
                    msg: plaintext,
                    aad: &aad,
                },
            )
            .map_err(|_| ChannelError::AuthenticationFailed)?;
        let mut frame = Vec::with_capacity(8 + ct.len());
        frame.extend_from_slice(&seq.to_le_bytes());
        frame.extend_from_slice(&ct);
        Ok(frame)
    }

    /// Authenticate and decrypt `frame` under `meta`, enforcing strict monotonic `recv_seq`.
    pub fn open(&mut self, meta: &ChannelMeta<'_>, frame: &[u8]) -> Result<Vec<u8>, ChannelError> {
        if frame.len() < 8 + 16 {
            return Err(ChannelError::MalformedFrame);
        }
        let seq = u64::from_le_bytes(frame[..8].try_into().map_err(|_| ChannelError::MalformedFrame)?);
        if seq != self.recv_seq {
            return Err(ChannelError::SequenceMismatch);
        }
        let nonce_bytes = self.make_nonce(seq);
        let aad = meta.aad_bytes();
        let cipher = Aes256Gcm::new_from_slice(&self.key).map_err(|_| ChannelError::AuthenticationFailed)?;
        let pt = cipher
            .decrypt(
                Nonce::from_slice(&nonce_bytes),
                Payload {
                    msg: &frame[8..],
                    aad: &aad,
                },
            )
            .map_err(|_| ChannelError::AuthenticationFailed)?;
        self.recv_seq = self.recv_seq.checked_add(1).ok_or(ChannelError::NonceExhausted)?;
        Ok(pt)
    }
}

/// Pairwise directed `EncryptedChannel` mesh for an `N`-party network.
pub struct ChannelMesh {
    n: usize,
    channels: Vec<Option<EncryptedChannel>>,
}

impl ChannelMesh {
    pub fn new(n: usize, master_seed: &[u8; 32]) -> Self {
        let mut channels = Vec::with_capacity(n * n);
        for from in 0..n {
            for to in 0..n {
                if from == to {
                    channels.push(None);
                } else {
                    channels.push(Some(EncryptedChannel::derive(master_seed, from, to)));
                }
            }
        }
        Self { n, channels }
    }

    pub fn channel_mut(&mut self, from: usize, to: usize) -> Option<&mut EncryptedChannel> {
        if from >= self.n || to >= self.n || from == to {
            return None;
        }
        self.channels[from * self.n + to].as_mut()
    }
}
