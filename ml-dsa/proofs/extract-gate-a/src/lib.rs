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
macro_rules! batch_verifier {
    ($params:ty, $name:ident) => {
        pub fn $name(
            items: &[(
                &EncodedVerifyingKey<$params>,
                &[u8],
                &EncodedSignature<$params>,
            )],
            ctx: &[u8],
            ok: &mut [bool],
        ) {
            VerifyingKey::<$params>::verify_encoded_batch(items, ctx, ok);
        }
    };
}

#[cfg(feature = "batch")]
batch_verifier!(MlDsa44, batch);
#[cfg(feature = "batch")]
batch_verifier!(MlDsa65, batch65);
#[cfg(feature = "batch")]
batch_verifier!(MlDsa87, batch87);

#[cfg(feature = "verify")]
macro_rules! verifier {
    ($params:ty, $name:ident) => {
        pub fn $name(
            key: &EncodedVerifyingKey<$params>,
            msg: &[u8],
            ctx: &[u8],
            sig: &EncodedSignature<$params>,
        ) -> bool {
            VerifyingKey::<$params>::verify_encoded_with_context(key, msg, ctx, sig)
        }
    };
}

#[cfg(feature = "verify")]
verifier!(MlDsa44, verify44);
#[cfg(feature = "verify")]
verifier!(MlDsa65, verify65);
#[cfg(feature = "verify")]
verifier!(MlDsa87, verify87);
