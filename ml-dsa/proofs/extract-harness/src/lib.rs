#![no_std]
use ctutils::{Choice, CtEq};
use ml_dsa::{
    ExpandedSigningKey, MlDsa44, MlDsa65, MlDsa87, Seed, Signature, SigningKey, VerifyingKey,
};

pub fn ml_dsa_44_sk_to_seed(sk: &SigningKey<MlDsa44>) -> Seed {
    sk.to_seed()
}
pub fn ml_dsa_44_sk_as_seed(sk: &SigningKey<MlDsa44>) -> &Seed {
    sk.as_seed()
}
pub fn ml_dsa_44_sk_expanded_key(sk: &SigningKey<MlDsa44>) -> &ExpandedSigningKey<MlDsa44> {
    sk.expanded_key()
}
pub fn ml_dsa_44_sk_ct_eq(a: &SigningKey<MlDsa44>, b: &SigningKey<MlDsa44>) -> Choice {
    a.ct_eq(b)
}
pub fn ml_dsa_44_sk_eq(a: &SigningKey<MlDsa44>, b: &SigningKey<MlDsa44>) -> bool {
    *a == *b
}
pub fn ml_dsa_44_esk_ct_eq(
    a: &ExpandedSigningKey<MlDsa44>,
    b: &ExpandedSigningKey<MlDsa44>,
) -> Choice {
    a.ct_eq(b)
}
pub fn ml_dsa_44_vk_eq(a: &VerifyingKey<MlDsa44>, b: &VerifyingKey<MlDsa44>) -> bool {
    *a == *b
}
pub fn ml_dsa_44_sig_eq(a: &Signature<MlDsa44>, b: &Signature<MlDsa44>) -> bool {
    *a == *b
}
pub fn ml_dsa_44_sig_c_tilde(sig: &Signature<MlDsa44>) -> [u8; 32] {
    sig.c_tilde().0
}

pub fn ml_dsa_65_sk_to_seed(sk: &SigningKey<MlDsa65>) -> Seed {
    sk.to_seed()
}
pub fn ml_dsa_65_sk_as_seed(sk: &SigningKey<MlDsa65>) -> &Seed {
    sk.as_seed()
}
pub fn ml_dsa_65_sk_expanded_key(sk: &SigningKey<MlDsa65>) -> &ExpandedSigningKey<MlDsa65> {
    sk.expanded_key()
}
pub fn ml_dsa_65_sk_ct_eq(a: &SigningKey<MlDsa65>, b: &SigningKey<MlDsa65>) -> Choice {
    a.ct_eq(b)
}
pub fn ml_dsa_65_sk_eq(a: &SigningKey<MlDsa65>, b: &SigningKey<MlDsa65>) -> bool {
    *a == *b
}
pub fn ml_dsa_65_esk_ct_eq(
    a: &ExpandedSigningKey<MlDsa65>,
    b: &ExpandedSigningKey<MlDsa65>,
) -> Choice {
    a.ct_eq(b)
}
pub fn ml_dsa_65_vk_eq(a: &VerifyingKey<MlDsa65>, b: &VerifyingKey<MlDsa65>) -> bool {
    *a == *b
}
pub fn ml_dsa_65_sig_eq(a: &Signature<MlDsa65>, b: &Signature<MlDsa65>) -> bool {
    *a == *b
}
pub fn ml_dsa_65_sig_c_tilde(sig: &Signature<MlDsa65>) -> [u8; 48] {
    sig.c_tilde().0
}

pub fn ml_dsa_87_sk_to_seed(sk: &SigningKey<MlDsa87>) -> Seed {
    sk.to_seed()
}
pub fn ml_dsa_87_sk_as_seed(sk: &SigningKey<MlDsa87>) -> &Seed {
    sk.as_seed()
}
pub fn ml_dsa_87_sk_expanded_key(sk: &SigningKey<MlDsa87>) -> &ExpandedSigningKey<MlDsa87> {
    sk.expanded_key()
}
pub fn ml_dsa_87_sk_ct_eq(a: &SigningKey<MlDsa87>, b: &SigningKey<MlDsa87>) -> Choice {
    a.ct_eq(b)
}
pub fn ml_dsa_87_sk_eq(a: &SigningKey<MlDsa87>, b: &SigningKey<MlDsa87>) -> bool {
    *a == *b
}
pub fn ml_dsa_87_esk_ct_eq(
    a: &ExpandedSigningKey<MlDsa87>,
    b: &ExpandedSigningKey<MlDsa87>,
) -> Choice {
    a.ct_eq(b)
}
pub fn ml_dsa_87_vk_eq(a: &VerifyingKey<MlDsa87>, b: &VerifyingKey<MlDsa87>) -> bool {
    *a == *b
}
pub fn ml_dsa_87_sig_eq(a: &Signature<MlDsa87>, b: &Signature<MlDsa87>) -> bool {
    *a == *b
}
pub fn ml_dsa_87_sig_c_tilde(sig: &Signature<MlDsa87>) -> [u8; 64] {
    sig.c_tilde().0
}

pub fn ml_dsa_elem_infinity_norm(x: u32) -> u32 {
    ml_dsa::proof_harness::elem_infinity_norm(x)
}
pub fn ml_dsa_elem_power2round(x: u32) -> (u32, u32) {
    ml_dsa::proof_harness::elem_power2round(x)
}
pub fn ml_dsa_elem_decompose_44(x: u32) -> (u32, u32) {
    ml_dsa::proof_harness::elem_decompose_44(x)
}
pub fn ml_dsa_elem_decompose_65_87(x: u32) -> (u32, u32) {
    ml_dsa::proof_harness::elem_decompose_65_87(x)
}
pub fn ml_dsa_elem_high_bits_44(x: u32) -> u32 {
    ml_dsa::proof_harness::elem_high_bits_44(x)
}
pub fn ml_dsa_elem_high_bits_65_87(x: u32) -> u32 {
    ml_dsa::proof_harness::elem_high_bits_65_87(x)
}
pub fn ml_dsa_elem_low_bits_44(x: u32) -> u32 {
    ml_dsa::proof_harness::elem_low_bits_44(x)
}
pub fn ml_dsa_elem_low_bits_65_87(x: u32) -> u32 {
    ml_dsa::proof_harness::elem_low_bits_65_87(x)
}

pub fn ml_dsa_65_sig_try_from(bytes: &[u8]) -> Option<Signature<MlDsa65>> {
    Signature::<MlDsa65>::try_from(bytes).ok()
}

pub fn ml_dsa_65_vk_try_from(pk_bytes: &[u8]) -> Option<VerifyingKey<MlDsa65>> {
    match ml_dsa::EncodedVerifyingKey::<MlDsa65>::try_from(pk_bytes) {
        Ok(enc) => Some(VerifyingKey::<MlDsa65>::decode(&enc)),
        Err(_) => None,
    }
}

pub fn ml_dsa_65_verify_internal(
    vk: &VerifyingKey<MlDsa65>,
    m: &[u8],
    sig: &Signature<MlDsa65>,
) -> bool {
    vk.verify_internal(m, sig)
}

pub fn ml_dsa_65_verify_internal_bytes(
    pk_bytes: &[u8],
    msg: &[u8],
    sig_bytes: &[u8],
) -> bool {
    let Some(vk) = ml_dsa_65_vk_try_from(pk_bytes) else {
        return false;
    };
    let Some(sig) = ml_dsa_65_sig_try_from(sig_bytes) else {
        return false;
    };
    vk.verify_internal(msg, &sig)
}
