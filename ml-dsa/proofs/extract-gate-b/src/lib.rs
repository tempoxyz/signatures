#![no_std]

macro_rules! entry_points {
    ($params:ty, $keygen:ident, $sign:ident, $internal:ident) => {
        #[cfg(feature = "keygen")]
        pub fn $keygen(seed: &ml_dsa::Seed) -> ml_dsa::SigningKey<$params> {
            ml_dsa::SigningKey::from_seed(seed)
        }

        #[cfg(feature = "sign")]
        pub fn $sign(
            sk: &ml_dsa::ExpandedSigningKey<$params>,
            m: &[u8],
            ctx: &[u8],
        ) -> Option<ml_dsa::Signature<$params>> {
            sk.sign_deterministic(m, ctx).ok()
        }

        #[cfg(feature = "internal")]
        pub fn $internal(
            sk: &ml_dsa::ExpandedSigningKey<$params>,
            m: &[u8],
            rnd: &ml_dsa::Seed,
        ) -> ml_dsa::Signature<$params> {
            sk.sign_internal(&[m], rnd)
        }
    };
}

entry_points!(ml_dsa::MlDsa44, keygen, sign, sign_internal);
entry_points!(ml_dsa::MlDsa65, keygen65, sign65, sign_internal65);
entry_points!(ml_dsa::MlDsa87, keygen87, sign87, sign_internal87);

#[cfg(feature = "encode")]
pub fn encode(
    sig: &ml_dsa::Signature<ml_dsa::MlDsa44>,
) -> ml_dsa::EncodedSignature<ml_dsa::MlDsa44> {
    sig.encode()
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

#[cfg(feature = "encode")]
pub fn encode65(
    sig: &ml_dsa::Signature<ml_dsa::MlDsa65>,
) -> ml_dsa::EncodedSignature<ml_dsa::MlDsa65> {
    sig.encode()
}

#[cfg(feature = "encode")]
pub fn encode87(
    sig: &ml_dsa::Signature<ml_dsa::MlDsa87>,
) -> ml_dsa::EncodedSignature<ml_dsa::MlDsa87> {
    sig.encode()
}
