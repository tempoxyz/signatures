//! Formally verified pure protocol and arithmetic core for Pebble threshold ML-DSA.
//!
//! Every function in this crate is written in the Charon/Aeneas-translatable subset of safe
//! Rust (no `unsafe`, no floats, no closures, no iterators, no external crates). Charon and
//! Aeneas extract this crate directly into `proofs/PebbleExtracted/{Types,Funs}.lean`, and
//! every theorem in `proofs/PebbleExtracted/Proofs.lean` is proved over the extracted functions.
//!
//! Modules:
//! - `checks`: branchless `center`, branchless Barrett `reduce_signed`, branchless `inf_norm_lt`,
//!   `hint_weight`, `combine_ok`, per-party `party_share_norm_ok`.
//! - `fixed`: branchless Q64 fixed-point `exp(-x)` and `mask128`/`min128`.
//! - `gauss`: branchless constant-time discrete Gaussian trial `D_sigma`.
//! - `reject`: fallible `stat -> Option<i64>`, `exponent_q64`, branchless `accept`.
//! - `rss`: replicated short secret sharing `RSS(N, T)` and `RSSRecover`.
//! - `wire`: canonical exact-length 23-bit polynomial packing/unpacking.
//! - `params`: approved Table 3 & ML-DSA-44-only Table 4b parameters with exact integer
//!   fixed-point `ln_m_q64` constants.
//! - `dkg_fsm`: DKG state machine enforcing `|I| >= 2` (rejecting singleton/N-of-N DKG without
//!   trusted dealer or ZKPoK), subset echo/complaint attribution, and `(pk, t0)` echo agreement.
//! - `epoch_fsm`: O(1) monotonic epoch counter + `Q_Sign` lifetime cap FSM.
//! - `retry_fsm`: bounded consecutive Round-3 combine-failure retry guard.

// These lints flag explicit forms intentionally retained for Charon/Aeneas extraction.
#![allow(
    clippy::assign_op_pattern,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains,
    clippy::match_like_matches_macro,
    clippy::needless_bool,
    clippy::too_many_arguments
)]

pub mod checks;
pub mod dkg_fsm;
pub mod epoch_fsm;
pub mod fixed;
pub mod gauss;
pub mod params;
pub mod reject;
pub mod retry_fsm;
pub mod rss;
pub mod wire;
