//! Thin I/O, encrypted transport, preprocessing, and protocol driver over `slh-dsa-aker-core`.

pub mod dealer;
pub mod gf_fast;
pub mod harness;
pub mod modes;
pub mod net;
pub mod party;
pub mod prg;
pub mod rollback;
pub mod slhmpc;
pub mod state;
#[cfg(test)]
mod tests;
