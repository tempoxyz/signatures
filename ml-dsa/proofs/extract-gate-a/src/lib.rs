#![no_std]

use ml_dsa::{
    EncodedSignature, EncodedVerifyingKey, MlDsa44, MlDsa65, MlDsa87, Signature, VerifyingKey,
};

macro_rules! decoder {
    ($params:ty, $key:ident, $sig:ident) => {
        pub fn $key(bytes: &EncodedVerifyingKey<$params>) -> VerifyingKey<$params> {
            VerifyingKey::decode(bytes)
        }

        pub fn $sig(bytes: &EncodedSignature<$params>) -> Option<Signature<$params>> {
            Signature::decode(bytes)
        }
    };
}

decoder!(MlDsa44, key44, sig44);
decoder!(MlDsa65, key65, sig65);
decoder!(MlDsa87, key87, sig87);

#[cfg(feature = "batch")]
pub fn batch(
    items: &[(
        &EncodedVerifyingKey<MlDsa44>,
        &[u8],
        &EncodedSignature<MlDsa44>,
    )],
    ctx: &[u8],
    ok: &mut [bool],
) {
    VerifyingKey::<MlDsa44>::verify_encoded_batch(items, ctx, ok);
}
