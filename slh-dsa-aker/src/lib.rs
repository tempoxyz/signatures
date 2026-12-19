//! Formally verified Aker two-party SLH-DSA (FIPS 205) signing crate.
//!
//! All critical protocol state machines, arithmetic, framing, randomizer derivation, and
//! prefix-allocation bounds live in `slh-dsa-aker-core` and are formally verified via
//! Charon + Aeneas extraction to Lean 4 (`slh-dsa-aker/proofs/`).
//!
//! This crate wraps the verified core in an off-the-shelf Noise Protocol Framework transport
//! (`EncryptedChannel` / `EncryptedTcp` using `Noise_XX_25519_ChaChaPoly_BLAKE2s` via `snow`),
//! a compile-time typestate `Party<Clean>` / `Party<MacPending>` API preventing share opening
//! while MACs are pending, isolated per-party preprocessing (`PartyDealer`), rollback-protected
//! key state, RAII zeroization, and full FIPS 205 pure signing modes interoperable with `slh-dsa`.

pub use slh_dsa_aker_core as core;
pub mod driver;

pub use driver::dealer::{Dealer, PartyDealer};
pub use driver::modes::{
    allocate_prefix, prepare_prefix, sign_hybrid_ots, sign_prefix_cached, sign_prefix_ots,
    sign_standard, Prefix, PrefixRecord, Usage,
};
pub use driver::net::{
    encrypted_chan_pair, handshake_pair, Abort, Chan, EncryptedChannel, EncryptedTcp, Net,
    StaticKeypair, Stats, NOISE_PATTERN,
};
pub use driver::party::{Clean, MacPending, Party};
pub use driver::rollback::{AdvanceError, FileRollbackGuard, RollbackGuard};
pub use driver::slhmpc::{keygen, KeyShare};
