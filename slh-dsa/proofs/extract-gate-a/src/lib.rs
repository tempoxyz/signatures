#![no_std]

use slh_dsa::{Sha2_128s, Shake128s, Signature, VerifyingKey, signature::Error};

macro_rules! decoder {
    ($params:ty, $key:ident, $sig:ident) => {
        pub fn $key(bytes: &[u8]) -> Result<VerifyingKey<$params>, Error> {
            VerifyingKey::try_from(bytes)
        }

        pub fn $sig(bytes: &[u8]) -> Result<Signature<$params>, Error> {
            Signature::try_from(bytes)
        }
    };
}

decoder!(Shake128s, shake_key, shake_sig);
decoder!(Sha2_128s, sha2_key, sha2_sig);

#[cfg(feature = "batch")]
pub fn batch(items: &[(&VerifyingKey<Shake128s>, &[u8], &Signature<Shake128s>)], ok: &mut [bool]) {
    VerifyingKey::verify_batch_each(items, ok);
}

#[cfg(feature = "verify")]
pub fn verify(
    key: &VerifyingKey<Shake128s>,
    msg: &[u8],
    ctx: &[u8],
    sig: &Signature<Shake128s>,
) -> Result<(), Error> {
    key.try_verify_with_context(msg, ctx, sig)
}

#[cfg(feature = "batch")]
#[allow(clippy::type_complexity)]
pub fn batch_with_context(
    items: &[(
        &VerifyingKey<Shake128s>,
        &[u8],
        &[u8],
        &Signature<Shake128s>,
    )],
    ok: &mut [bool],
) {
    VerifyingKey::verify_batch_each_with_context(items, ok);
}
