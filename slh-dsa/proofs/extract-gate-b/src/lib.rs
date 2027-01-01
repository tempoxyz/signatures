#![no_std]

use slh_dsa::{HypertreeCache, Shake128s, Signature, SigningKey, signature::Error};

pub fn keygen(sk_seed: &[u8; 16], sk_prf: &[u8; 16], pk_seed: &[u8; 16]) -> SigningKey<Shake128s> {
    SigningKey::slh_keygen_internal(sk_seed, sk_prf, pk_seed)
}

pub fn sign(
    key: &SigningKey<Shake128s>,
    msg: &[u8],
    ctx: &[u8],
    random: Option<&[u8]>,
) -> Result<Signature<Shake128s>, Error> {
    key.try_sign_with_context(msg, ctx, random)
}

pub fn precompute(key: &SigningKey<Shake128s>, layers: usize) -> HypertreeCache<Shake128s> {
    key.precompute_hypertree(layers)
}

pub fn sign_cached(
    key: &SigningKey<Shake128s>,
    msg: &[u8],
    ctx: &[u8],
    random: Option<&[u8]>,
    cache: &HypertreeCache<Shake128s>,
) -> Result<Signature<Shake128s>, Error> {
    key.try_sign_with_cache_and_context(msg, ctx, random, cache)
}

#[cfg(feature = "parallel")]
pub fn parallel_sign(
    key: &SigningKey<Shake128s>,
    msg: &[u8],
    ctx: &[u8],
    random: Option<&[u8]>,
) -> Result<Signature<Shake128s>, Error> {
    key.try_sign_parallel_with_context(msg, ctx, random)
}
