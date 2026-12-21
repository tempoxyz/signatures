//! Authenticated encrypted simulated network backed by Noise (`snow`) `EncryptedChannel`.

use crate::channel::{ChannelMesh, ChannelMeta};
use crate::{Abort, Res, abort};
use std::collections::BTreeMap;
use std::time::Instant;
use zeroize::Zeroize;

#[derive(Clone, Debug)]
pub struct MsgInfo {
    pub phase: &'static str,
    pub round: usize,
    pub from: usize,
    pub to: usize,
    pub tag: &'static str,
}

#[cfg(feature = "test-utils")]
pub type Tamper = Box<dyn FnMut(&MsgInfo, &mut Vec<u8>)>;

#[derive(Default, Clone, Debug)]
pub struct RoundStats {
    pub bytes: u64,
    pub msgs: u64,
    pub party_secs: Vec<f64>,
    pub party_bytes: Vec<u64>,
}

#[derive(Default, Clone, Debug)]
pub struct PhaseStats {
    pub rounds: BTreeMap<usize, RoundStats>,
}

/// Multi-party transport where every inter-party message is sealed by `from`'s Noise endpoint
/// and opened by `to`'s Noise endpoint (`Noise_XX_25519_ChaChaPoly_BLAKE2s`).
pub struct Net {
    pub n: usize,
    pub phase: &'static str,
    pub round: usize,
    pub stats: BTreeMap<&'static str, PhaseStats>,
    mesh: ChannelMesh,
    /// Optional hook that tampers with the decrypted plaintext (models a corrupt sender party).
    #[cfg(feature = "test-utils")]
    pub tamper_plaintext: Option<Tamper>,
    /// Optional hook that tampers with the Noise ciphertext on the wire (models a MITM attacker).
    #[cfg(feature = "test-utils")]
    pub tamper_ciphertext: Option<Tamper>,
}

impl Net {
    pub fn new(n: usize) -> Res<Self> {
        let mesh = ChannelMesh::new_os(n).map_err(|_| Abort {
            by: usize::MAX,
            what: "Noise XX channel handshake failed",
        })?;
        Ok(Self {
            n,
            phase: "setup",
            round: 0,
            stats: BTreeMap::new(),
            mesh,
            #[cfg(feature = "test-utils")]
            tamper_plaintext: None,
            #[cfg(feature = "test-utils")]
            tamper_ciphertext: None,
        })
    }

    pub fn from_seed(n: usize, master_seed: &[u8; 32]) -> Self {
        let mesh = ChannelMesh::from_seed(n, master_seed)
            .expect("Noise XX handshake with valid 32-byte static keys");
        Self {
            n,
            phase: "setup",
            round: 0,
            stats: BTreeMap::new(),
            mesh,
            #[cfg(feature = "test-utils")]
            tamper_plaintext: None,
            #[cfg(feature = "test-utils")]
            tamper_ciphertext: None,
        }
    }

    pub fn set_phase(&mut self, phase: &'static str) {
        self.phase = phase;
        self.round = 0;
    }

    pub fn set_round(&mut self, r: usize) {
        self.round = r;
    }

    fn cur(&mut self) -> &mut RoundStats {
        let n = self.n;
        let rs = self
            .stats
            .entry(self.phase)
            .or_default()
            .rounds
            .entry(self.round)
            .or_default();
        if rs.party_secs.len() < n {
            rs.party_secs.resize(n, 0.0);
        }
        if rs.party_bytes.len() < n {
            rs.party_bytes.resize(n, 0);
        }
        rs
    }

    /// Deliver `data` from `from` to `to` over their mutually authenticated Noise channel.
    #[cfg_attr(not(feature = "test-utils"), allow(unused_mut))]
    pub fn send(
        &mut self,
        from: usize,
        to: usize,
        tag: &'static str,
        mut data: Vec<u8>,
    ) -> Res<Vec<u8>> {
        debug_assert!(from != to);
        #[cfg(feature = "test-utils")]
        if let Some(t) = self.tamper_plaintext.as_mut() {
            let info = MsgInfo {
                phase: self.phase,
                round: self.round,
                from,
                to,
                tag,
            };
            t(&info, &mut data);
        }

        let meta = ChannelMeta {
            phase: self.phase,
            round: self.round,
            from,
            to,
            tag,
        };
        let tx = self.mesh.endpoint_mut(from, to).ok_or(Abort {
            by: from,
            what: "invalid channel endpoints",
        })?;
        let seal_res = tx.seal(&meta, &data);
        data.zeroize();
        let mut frame = seal_res.map_err(|_| Abort {
            by: from,
            what: "encrypted channel seal failed",
        })?;

        #[cfg(feature = "test-utils")]
        if let Some(t) = self.tamper_ciphertext.as_mut() {
            let info = MsgInfo {
                phase: self.phase,
                round: self.round,
                from,
                to,
                tag,
            };
            t(&info, &mut frame);
        }

        let wire_len = frame.len() as u64;
        {
            let rs = self.cur();
            rs.bytes += wire_len;
            rs.msgs += 1;
            rs.party_bytes[from] += wire_len;
        }

        let rx = self.mesh.endpoint_mut(to, from).ok_or(Abort {
            by: from,
            what: "invalid channel endpoints",
        })?;
        match rx.open(&meta, &frame) {
            Ok(pt) => Ok(pt),
            Err(_) => abort(from, "encrypted channel authentication failed"),
        }
    }

    pub fn add_time(&mut self, party: usize, since: Instant) {
        let dt = since.elapsed().as_secs_f64();
        self.cur().party_secs[party] += dt;
    }

    pub fn bytes(&self, phase: &str) -> u64 {
        self.stats
            .get(phase)
            .map(|p| p.rounds.values().map(|r| r.bytes).sum())
            .unwrap_or(0)
    }
}
