//! FIPS 205 Algorithm 22 pure message framing.
//!
//! M' = 0x00 || toByte(|ctx|, 1) || ctx || M, rejecting ctx.len() > 255.

pub const MAX_CTX_LEN: usize = 255;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PureMsgError {
    ContextTooLong,
}

impl core::fmt::Debug for PureMsgError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("ContextTooLong")
    }
}

/// Construct FIPS 205 Alg. 22 domain-separated pure message M' = 0x00 || len(ctx) || ctx || m.
/// Returns Err(PureMsgError::ContextTooLong) whenever ctx.len() > 255.
pub fn pure_message(m: &[u8], ctx: &[u8]) -> Result<Vec<u8>, PureMsgError> {
    if ctx.len() > MAX_CTX_LEN {
        return Err(PureMsgError::ContextTooLong);
    }
    let mut mp = Vec::new();
    mp.push(0u8);
    mp.push(ctx.len() as u8);
    let mut i: usize = 0;
    while i < ctx.len() {
        mp.push(ctx[i]);
        i += 1;
    }
    let mut j: usize = 0;
    while j < m.len() {
        mp.push(m[j]);
        j += 1;
    }
    Ok(mp)
}
