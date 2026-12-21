//! Bounded two-party prefix allocation arithmetic.
//!
//! Prevents a malicious peer from exhausting the entire prefix space in a single message
//! by bounding peer-proposed skips to MAX_PREFIX_SKIP = 1024, and enforces l * hp + 8 < 64.

pub const MAX_PREFIX_SKIP: u64 = 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrefixAllocError {
    InvalidParams,
    PeerSkipTooLarge,
    PrefixesExhausted,
}

impl core::fmt::Debug for PrefixAllocError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            PrefixAllocError::InvalidParams => f.write_str("InvalidParams"),
            PrefixAllocError::PeerSkipTooLarge => f.write_str("PeerSkipTooLarge"),
            PrefixAllocError::PrefixesExhausted => f.write_str("PrefixesExhausted"),
        }
    }
}

/// Compute the next agreed prefix index given local proposal mine, peer proposal theirs,
/// prefix depth l, and XMSS subtree height hp.
pub fn allocate_prefix_next(
    mine: u64,
    theirs: u64,
    l: usize,
    hp: usize,
) -> Result<u64, PrefixAllocError> {
    if l == 0 || hp == 0 {
        return Err(PrefixAllocError::InvalidParams);
    }
    let bits = match l.checked_mul(hp) {
        Some(v) => v,
        None => return Err(PrefixAllocError::InvalidParams),
    };
    let total_bits = match bits.checked_add(8) {
        Some(v) => v,
        None => return Err(PrefixAllocError::InvalidParams),
    };
    if total_bits >= 64 {
        return Err(PrefixAllocError::InvalidParams);
    }
    if theirs > mine && theirs - mine > MAX_PREFIX_SKIP {
        return Err(PrefixAllocError::PeerSkipTooLarge);
    }
    let pv = if theirs > mine { theirs } else { mine };
    let cap: u64 = 1u64 << bits;
    if pv >= cap {
        return Err(PrefixAllocError::PrefixesExhausted);
    }
    Ok(pv)
}
