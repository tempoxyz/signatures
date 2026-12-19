//! Formally verified Pebble threshold ML-DSA (FIPS 204) implementation.
//!
//! Stacked on `tempoxyz/signatures`'s live `ml-dsa` crate for FIPS 204 verification,
//! Noise (`snow`) for mutually authenticated encrypted transport, and refined directly
//! to `ml-dsa-pebble-core` extracted via Charon + Aeneas into Lean 4.

pub use ml_dsa_pebble_core as core;

pub mod channel;
pub mod combine;
pub mod epoch;
pub mod fips204;
pub mod gauss;
pub mod hash;
pub mod keygen;
pub mod msg;
pub mod net;
pub mod params;
pub mod party;
pub mod poly;
pub mod protocol;
pub mod rng;

pub use crate::msg::{PartialSignature, Round1Commitment, Round2Opening, SignaturePackage};
pub use crate::party::{
    Party, Round1, Round1State, Round2, Round2State, SessionView, SignRequest, SigningSession,
};

/// Attributed protocol abort (`usize::MAX` denotes local signer or coordinator).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Abort {
    pub by: usize,
    pub what: &'static str,
}

pub type Res<T> = Result<T, Abort>;

pub(crate) fn abort<T>(by: usize, what: &'static str) -> Res<T> {
    Err(Abort { by, what })
}
