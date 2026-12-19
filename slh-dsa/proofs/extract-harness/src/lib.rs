#![no_std]
use ctutils::{Choice, CtEq};
use slh_dsa::{Sha2_128s, Shake128s, Signature, SigningKey, VerifyingKey, signature::Error};

pub fn shake128s_verifying_key(sk: &SigningKey<Shake128s>) -> VerifyingKey<Shake128s> {
    sk.as_ref().clone()
}
pub fn shake128s_vk_try_from(bytes: &[u8]) -> Result<VerifyingKey<Shake128s>, Error> {
    VerifyingKey::<Shake128s>::try_from(bytes)
}
pub fn shake128s_sk_try_from(bytes: &[u8]) -> Result<SigningKey<Shake128s>, Error> {
    SigningKey::<Shake128s>::try_from(bytes)
}
pub fn shake128s_vk_to_bytes(vk: &VerifyingKey<Shake128s>) -> [u8; 32] {
    vk.to_bytes().0
}
pub fn shake128s_sk_to_bytes(sk: &SigningKey<Shake128s>) -> [u8; 64] {
    sk.to_bytes().0
}
pub fn shake128s_sk_ct_eq(a: &SigningKey<Shake128s>, b: &SigningKey<Shake128s>) -> Choice {
    a.ct_eq(b)
}
pub fn shake128s_sk_eq(a: &SigningKey<Shake128s>, b: &SigningKey<Shake128s>) -> bool {
    *a == *b
}
pub fn shake128s_vk_eq(a: &VerifyingKey<Shake128s>, b: &VerifyingKey<Shake128s>) -> bool {
    *a == *b
}
pub fn shake128s_sig_eq(a: &Signature<Shake128s>, b: &Signature<Shake128s>) -> bool {
    *a == *b
}
pub fn shake128s_sig_try_from(bytes: &[u8]) -> Result<Signature<Shake128s>, Error> {
    Signature::<Shake128s>::try_from(bytes)
}
pub fn shake128s_verify_internal(
    vk: &VerifyingKey<Shake128s>,
    msg: &[u8],
    sig: &Signature<Shake128s>,
) -> bool {
    vk.try_verify_with_context(msg, &[], sig).is_ok()
}

pub fn sha2_128s_verifying_key(sk: &SigningKey<Sha2_128s>) -> VerifyingKey<Sha2_128s> {
    sk.as_ref().clone()
}
pub fn sha2_128s_vk_try_from(bytes: &[u8]) -> Result<VerifyingKey<Sha2_128s>, Error> {
    VerifyingKey::<Sha2_128s>::try_from(bytes)
}
pub fn sha2_128s_sk_try_from(bytes: &[u8]) -> Result<SigningKey<Sha2_128s>, Error> {
    SigningKey::<Sha2_128s>::try_from(bytes)
}
pub fn sha2_128s_vk_to_bytes(vk: &VerifyingKey<Sha2_128s>) -> [u8; 32] {
    vk.to_bytes().0
}
pub fn sha2_128s_sk_to_bytes(sk: &SigningKey<Sha2_128s>) -> [u8; 64] {
    sk.to_bytes().0
}
pub fn sha2_128s_sk_ct_eq(a: &SigningKey<Sha2_128s>, b: &SigningKey<Sha2_128s>) -> Choice {
    a.ct_eq(b)
}
pub fn sha2_128s_sk_eq(a: &SigningKey<Sha2_128s>, b: &SigningKey<Sha2_128s>) -> bool {
    *a == *b
}
pub fn sha2_128s_vk_eq(a: &VerifyingKey<Sha2_128s>, b: &VerifyingKey<Sha2_128s>) -> bool {
    *a == *b
}
pub fn sha2_128s_sig_eq(a: &Signature<Sha2_128s>, b: &Signature<Sha2_128s>) -> bool {
    *a == *b
}
pub fn sha2_128s_sig_try_from(bytes: &[u8]) -> Result<Signature<Sha2_128s>, Error> {
    Signature::<Sha2_128s>::try_from(bytes)
}
