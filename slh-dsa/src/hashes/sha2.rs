// TODO(tarcieri): fix `hybrid-array` deprecation warnings
#![allow(deprecated)]

use core::fmt::Debug;

use crate::hashes::HashSuite;
use crate::{
    ParameterSet, address::Address, fors::ForsParams, hypertree::HypertreeParams, wots::WotsParams,
    xmss::XmssParams,
};
use crate::{PkSeed, SkPrf, SkSeed};
use digest::{Digest, KeyInit, Mac};
use hmac::Hmac;
use hybrid_array::{Array, ArraySize};
use sha2::{Sha256, Sha512};
use typenum::{Diff, Sum, U, U16, U24, U30, U32, U34, U39, U42, U47, U49, U64, U128};

#[cfg(feature = "pkcs8")]
use const_oid::db::fips205;

/// Implementation of the MGF1 XOF
fn mgf1<H: Digest, L: ArraySize>(seed: &[u8]) -> Array<u8, L> {
    let mut result = Array::<u8, L>::default();
    result
        .chunks_mut(<H as Digest>::output_size())
        .enumerate()
        .for_each(|(counter, chunk)| {
            let counter: u32 = counter
                .try_into()
                .expect("L should be less than (2^32 * Digest::output_size) bytes");
            let mut hasher = H::new();
            hasher.update(seed);
            hasher.update(counter.to_be_bytes());
            let result = hasher.finalize();
            chunk.copy_from_slice(&result[..chunk.len()]);
        });
    result
}

/// SHA-256 initial hash value (FIPS 180-4, section 5.3.3).
const SHA256_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// SHA-512 initial hash value (FIPS 180-4, section 5.3.5).
const SHA512_IV: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

/// Size of the compressed address `ADRSc`.
const ADRSC_LEN: usize = 22;

/// Computes `Trunc_n(SHA-256(PK.seed || toByte(0, 64 - n) || ADRSc || parts...))` given
/// `midstate`, the SHA-256 chaining value after compressing the first 64-byte block
/// `PK.seed || toByte(0, 64 - n)`.
///
/// `ADRSc || parts...` must fit in the second block together with the SHA-256 padding,
/// i.e. be at most 55 bytes. This holds for `F`, `H` and `PRF` at security category 1
/// (22 + 2 * 16 = 54 bytes). The second block is padded by hand and compressed directly,
/// avoiding the overhead of cloning and finalizing a buffered `Sha256` per call.
#[inline(always)]
#[allow(clippy::inline_always)]
fn write_sha256_out<N: ArraySize>(state: &[u32; 8]) -> Array<u8, N> {
    let mut out = Array::<u8, N>::default();
    if N::USIZE == 16 {
        out[0..4].copy_from_slice(&state[0].to_be_bytes());
        out[4..8].copy_from_slice(&state[1].to_be_bytes());
        out[8..12].copy_from_slice(&state[2].to_be_bytes());
        out[12..16].copy_from_slice(&state[3].to_be_bytes());
    } else {
        for (chunk, word) in out.chunks_mut(4).zip(state.iter()) {
            chunk.copy_from_slice(&word.to_be_bytes()[..chunk.len()]);
        }
    }
    out
}

/// Extracts the first `N` bytes from an SHA-512 state (`[u64; 8]`).
#[inline(always)]
#[allow(clippy::inline_always)]
fn write_sha512_out<N: ArraySize>(state: &[u64; 8]) -> Array<u8, N> {
    let mut out = Array::<u8, N>::default();
    for (chunk, word) in out.chunks_mut(8).zip(state.iter()) {
        chunk.copy_from_slice(&word.to_be_bytes()[..chunk.len()]);
    }
    out
}

#[inline(always)]
#[allow(clippy::inline_always)]
fn sha256_second_block_1<N: ArraySize>(
    midstate: &[u32; 8],
    adrs: &impl Address,
    m: &[u8],
) -> Array<u8, N> {
    let len = ADRSC_LEN + m.len();
    debug_assert!(len <= 55);
    let mut block = [0u8; 64];
    block[..ADRSC_LEN].copy_from_slice(&adrs.compressed());
    block[ADRSC_LEN..len].copy_from_slice(m);
    block[len] = 0x80;
    let bit_len = ((64 + len) as u64) * 8;
    block[56..64].copy_from_slice(&bit_len.to_be_bytes());

    let mut state = *midstate;
    sha2::block_api::compress256(&mut state, &[block]);
    write_sha256_out(&state)
}

#[inline(always)]
#[allow(clippy::inline_always)]
fn sha256_second_block_2<N: ArraySize>(
    midstate: &[u32; 8],
    adrs: &impl Address,
    m1: &[u8],
    m2: &[u8],
) -> Array<u8, N> {
    let n1 = ADRSC_LEN + m1.len();
    let len = n1 + m2.len();
    debug_assert!(len <= 55);
    let mut block = [0u8; 64];
    block[..ADRSC_LEN].copy_from_slice(&adrs.compressed());
    block[ADRSC_LEN..n1].copy_from_slice(m1);
    block[n1..len].copy_from_slice(m2);
    block[len] = 0x80;
    let bit_len = ((64 + len) as u64) * 8;
    block[56..64].copy_from_slice(&bit_len.to_be_bytes());

    let mut state = *midstate;
    sha2::block_api::compress256(&mut state, &[block]);
    write_sha256_out(&state)
}

#[inline(always)]
#[allow(clippy::inline_always)]
fn sha256_from_midstate_multi<N: ArraySize, L: ArraySize>(
    midstate: &[u32; 8],
    adrs: &impl Address,
    m: &Array<Array<u8, N>, L>,
) -> Array<u8, N> {
    let mut state = *midstate;
    let mut block = [0u8; 64];
    block[..ADRSC_LEN].copy_from_slice(&adrs.compressed());
    let mut pos = ADRSC_LEN;
    let mut total_bytes: u64 = 64 + ADRSC_LEN as u64;

    for elem in m {
        let mut src = elem.as_slice();
        total_bytes += src.len() as u64;
        while !src.is_empty() {
            let take = (64 - pos).min(src.len());
            block[pos..pos + take].copy_from_slice(&src[..take]);
            pos += take;
            src = &src[take..];
            if pos == 64 {
                sha2::block_api::compress256(&mut state, &[block]);
                pos = 0;
            }
        }
    }

    block[pos] = 0x80;
    pos += 1;
    if pos > 56 {
        block[pos..64].fill(0);
        sha2::block_api::compress256(&mut state, &[block]);
        block.fill(0);
    } else {
        block[pos..56].fill(0);
    }
    block[56..64].copy_from_slice(&(total_bytes * 8).to_be_bytes());
    sha2::block_api::compress256(&mut state, &[block]);
    write_sha256_out(&state)
}

/// Compresses `ADRSc || m1 || m2` as the second SHA-512 block after a precomputed midstate.
///
/// For L3 (N=24): 22 + 24 + 24 = 70 bytes, well within the 119-byte second-block limit.
/// For L5 (N=32): 22 + 32 + 32 = 86 bytes, also within the limit.
#[inline(always)]
#[allow(clippy::inline_always)]
fn sha512_second_block_2<N: ArraySize>(
    midstate: &[u64; 8],
    adrs: &impl Address,
    m1: &[u8],
    m2: &[u8],
) -> Array<u8, N> {
    let n1 = ADRSC_LEN + m1.len();
    let len = n1 + m2.len();
    debug_assert!(len <= 119);
    let mut block = [0u8; 128];
    block[..ADRSC_LEN].copy_from_slice(&adrs.compressed());
    block[ADRSC_LEN..n1].copy_from_slice(m1);
    block[n1..len].copy_from_slice(m2);
    block[len] = 0x80;
    let bit_len = ((128 + len) as u128) * 8;
    block[112..128].copy_from_slice(&bit_len.to_be_bytes());

    let mut state = *midstate;
    sha2::block_api::compress512(&mut state, &[block]);
    write_sha512_out(&state)
}

/// Compresses `ADRSc || m[0] || m[1] || ...` after a precomputed SHA-512 midstate,
/// streaming across 128-byte blocks as needed. Used for `T_l`.
#[inline(always)]
#[allow(clippy::inline_always)]
fn sha512_from_midstate_multi<N: ArraySize, L: ArraySize>(
    midstate: &[u64; 8],
    adrs: &impl Address,
    m: &Array<Array<u8, N>, L>,
) -> Array<u8, N> {
    let mut state = *midstate;
    let mut block = [0u8; 128];
    block[..ADRSC_LEN].copy_from_slice(&adrs.compressed());
    let mut pos = ADRSC_LEN;
    let mut total_bytes: u128 = 128 + ADRSC_LEN as u128;

    for elem in m {
        let mut src = elem.as_slice();
        total_bytes += src.len() as u128;
        while !src.is_empty() {
            let take = (128 - pos).min(src.len());
            block[pos..pos + take].copy_from_slice(&src[..take]);
            pos += take;
            src = &src[take..];
            if pos == 128 {
                sha2::block_api::compress512(&mut state, &[block]);
                pos = 0;
            }
        }
    }

    block[pos] = 0x80;
    pos += 1;
    if pos > 112 {
        block[pos..128].fill(0);
        sha2::block_api::compress512(&mut state, &[block]);
        block.fill(0);
    } else {
        block[pos..112].fill(0);
    }
    block[112..128].copy_from_slice(&(total_bytes * 8).to_be_bytes());
    sha2::block_api::compress512(&mut state, &[block]);
    write_sha512_out(&state)
}

/// Implementation of the component hash functions using SHA2 at Security Category 1
///
/// Follows section 11.2 of FIPS-205
#[derive(Debug, Clone)]
pub struct Sha2L1<N, M> {
    _n: core::marker::PhantomData<N>,
    _m: core::marker::PhantomData<M>,
    /// SHA-256 chaining value after compressing `PK.seed || toByte(0, 64 - n)`, used for
    /// `F`, `H`, `PRF`, and `T_l`.
    midstate: [u32; 8],
}

impl<N: ArraySize, M: ArraySize> HashSuite for Sha2L1<N, M>
where
    N: core::ops::Add<N>,
    Sum<N, N>: ArraySize,
    Sum<N, N>: core::ops::Add<U32>,
    Sum<Sum<N, N>, U32>: ArraySize,
    U64: core::ops::Sub<N>,
    Diff<U64, N>: ArraySize,
    N: Debug + PartialEq + Eq + Send + Sync,
    M: Debug + PartialEq + Eq + Send + Sync,
{
    type N = N;
    type M = M;

    fn new_from_pk_seed(pk_seed: &PkSeed<Self::N>) -> Self {
        // Pad with zeroes, according to section 11.2.1 of FIPS-205.
        let mut first_block = [0u8; 64];
        first_block[..N::USIZE].copy_from_slice(pk_seed.as_ref());
        let mut midstate = SHA256_IV;
        sha2::block_api::compress256(&mut midstate, &[first_block]);

        Self {
            _n: core::marker::PhantomData,
            _m: core::marker::PhantomData,
            midstate,
        }
    }

    fn prf_msg(
        sk_prf: &SkPrf<Self::N>,
        opt_rand: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::N> {
        let mut mac = Hmac::<Sha256>::new_from_slice(sk_prf.as_ref()).unwrap();
        mac.update(opt_rand.as_slice());
        msg.iter()
            .copied()
            .flatten()
            .for_each(|msg_part| mac.update(msg_part.as_ref()));
        let result = mac.finalize().into_bytes();
        Array::clone_from_slice(&result[..Self::N::USIZE])
    }

    fn h_msg(
        rand: &Array<u8, Self::N>,
        pk_seed: &PkSeed<Self::N>,
        pk_root: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::M> {
        let mut h = Sha256::new();
        h.update(rand);
        h.update(pk_seed);
        h.update(pk_root);
        msg.iter()
            .copied()
            .flatten()
            .for_each(|msg_part| h.update(msg_part.as_ref()));
        let result = Array(h.finalize().into());
        let seed = rand.clone().concat(pk_seed.0.clone()).concat(result);
        mgf1::<Sha256, Self::M>(&seed)
    }

    fn prf_sk(&self, sk_seed: &SkSeed<Self::N>, adrs: &impl Address) -> Array<u8, Self::N> {
        sha256_second_block_1(&self.midstate, adrs, sk_seed.as_ref())
    }

    fn t<L: ArraySize>(
        &self,
        adrs: &impl Address,
        m: &Array<Array<u8, Self::N>, L>,
    ) -> Array<u8, Self::N> {
        sha256_from_midstate_multi(&self.midstate, adrs, m)
    }

    fn h(
        &self,
        adrs: &impl Address,
        m1: &Array<u8, Self::N>,
        m2: &Array<u8, Self::N>,
    ) -> Array<u8, Self::N> {
        sha256_second_block_2(&self.midstate, adrs, m1.as_slice(), m2.as_slice())
    }

    fn f(&self, adrs: &impl Address, m: &Array<u8, Self::N>) -> Array<u8, Self::N> {
        sha256_second_block_1(&self.midstate, adrs, m.as_slice())
    }
}

/// SHA2 at L1 security with small signatures
pub type Sha2_128s = Sha2L1<U16, U30>;
impl WotsParams for Sha2_128s {
    type WotsMsgLen = U<32>;
    type WotsSigLen = U<35>;
}
impl XmssParams for Sha2_128s {
    type HPrime = U<9>;
}
impl HypertreeParams for Sha2_128s {
    type D = U<7>;
    type H = U<63>;
}
impl ForsParams for Sha2_128s {
    type K = U<14>;
    type A = U<12>;
    type MD = U<{ (12 * 14usize).div_ceil(8) }>;
}
impl ParameterSet for Sha2_128s {
    const NAME: &'static str = "SLH-DSA-SHA2-128s";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHA_2_128_S;
}

/// SHA2 at L1 security with fast signatures
pub type Sha2_128f = Sha2L1<U16, U34>;
impl WotsParams for Sha2_128f {
    type WotsMsgLen = U<32>;
    type WotsSigLen = U<35>;
}
impl XmssParams for Sha2_128f {
    type HPrime = U<3>;
}
impl HypertreeParams for Sha2_128f {
    type D = U<22>;
    type H = U<66>;
}
impl ForsParams for Sha2_128f {
    type K = U<33>;
    type A = U<6>;
    type MD = U<25>;
}
impl ParameterSet for Sha2_128f {
    const NAME: &'static str = "SLH-DSA-SHA2-128f";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHA_2_128_F;
}

/// Implementation of the component hash functions using SHA2 at Security Category 3 and 5
///
/// Follows section 10.2 of FIPS-205
#[derive(Debug, Clone)]
pub struct Sha2L35<N, M> {
    _n: core::marker::PhantomData<N>,
    _m: core::marker::PhantomData<M>,
    /// SHA-256 chaining value after compressing `PK.seed || toByte(0, 64 - n)`, used for
    /// `F` and `PRF_sk` (which use SHA-256 per FIPS-205 section 11.2.1).
    midstate_256: [u32; 8],
    /// SHA-512 chaining value after compressing `PK.seed || toByte(0, 128 - n)`, used for
    /// `H` and `T_l` (which use SHA-512 per FIPS-205 section 11.2.1).
    midstate_512: [u64; 8],
}

impl<N: ArraySize, M: ArraySize> HashSuite for Sha2L35<N, M>
where
    N: core::ops::Add<N>,
    Sum<N, N>: ArraySize,
    Sum<N, N>: core::ops::Add<U64>,
    Sum<Sum<N, N>, U64>: ArraySize,
    U64: core::ops::Sub<N>,
    Diff<U64, N>: ArraySize,
    U128: core::ops::Sub<N>,
    Diff<U128, N>: ArraySize,
    N: core::fmt::Debug + PartialEq + Eq + Send + Sync,
    M: core::fmt::Debug + PartialEq + Eq + Send + Sync,
{
    type N = N;
    type M = M;

    fn new_from_pk_seed(pk_seed: &PkSeed<Self::N>) -> Self {
        // SHA-256 midstate: PK.seed || toByte(0, 64 - n)
        let mut first_block_256 = [0u8; 64];
        first_block_256[..N::USIZE].copy_from_slice(pk_seed.as_ref());
        let mut midstate_256 = SHA256_IV;
        sha2::block_api::compress256(&mut midstate_256, &[first_block_256]);

        // SHA-512 midstate: PK.seed || toByte(0, 128 - n)
        let mut first_block_512 = [0u8; 128];
        first_block_512[..N::USIZE].copy_from_slice(pk_seed.as_ref());
        let mut midstate_512 = SHA512_IV;
        sha2::block_api::compress512(&mut midstate_512, &[first_block_512]);

        Self {
            _n: core::marker::PhantomData,
            _m: core::marker::PhantomData,
            midstate_256,
            midstate_512,
        }
    }

    fn prf_msg(
        sk_prf: &SkPrf<Self::N>,
        opt_rand: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::N> {
        let mut mac = Hmac::<Sha512>::new_from_slice(sk_prf.as_ref()).unwrap();
        mac.update(opt_rand.as_slice());
        msg.iter()
            .copied()
            .flatten()
            .for_each(|msg_part| mac.update(msg_part.as_ref()));
        let result = mac.finalize().into_bytes();
        Array::clone_from_slice(&result[..Self::N::USIZE])
    }

    fn h_msg(
        rand: &Array<u8, Self::N>,
        pk_seed: &PkSeed<Self::N>,
        pk_root: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::M> {
        let mut h = Sha512::new();
        h.update(rand);
        h.update(pk_seed);
        h.update(pk_root);
        msg.iter()
            .copied()
            .flatten()
            .for_each(|msg_part| h.update(msg_part.as_ref()));
        let result = Array(h.finalize().into());
        let seed = rand.clone().concat(pk_seed.0.clone()).concat(result);
        mgf1::<Sha512, Self::M>(&seed)
    }

    fn prf_sk(&self, sk_seed: &SkSeed<Self::N>, adrs: &impl Address) -> Array<u8, Self::N> {
        sha256_second_block_1(&self.midstate_256, adrs, sk_seed.as_ref())
    }

    fn t<L: ArraySize>(
        &self,
        adrs: &impl Address,
        m: &Array<Array<u8, Self::N>, L>,
    ) -> Array<u8, Self::N> {
        sha512_from_midstate_multi(&self.midstate_512, adrs, m)
    }

    fn h(
        &self,
        adrs: &impl Address,
        m1: &Array<u8, Self::N>,
        m2: &Array<u8, Self::N>,
    ) -> Array<u8, Self::N> {
        sha512_second_block_2(&self.midstate_512, adrs, m1.as_slice(), m2.as_slice())
    }

    fn f(&self, adrs: &impl Address, m: &Array<u8, Self::N>) -> Array<u8, Self::N> {
        sha256_second_block_1(&self.midstate_256, adrs, m.as_slice())
    }
}

/// SHA2 at L3 security with small signatures
pub type Sha2_192s = Sha2L35<U24, U39>;
impl WotsParams for Sha2_192s {
    type WotsMsgLen = U<{ 24 * 2 }>;
    type WotsSigLen = U<{ 24 * 2 + 3 }>;
}
impl XmssParams for Sha2_192s {
    type HPrime = U<9>;
}
impl HypertreeParams for Sha2_192s {
    type D = U<7>;
    type H = U<63>;
}
impl ForsParams for Sha2_192s {
    type K = U<17>;
    type A = U<14>;
    type MD = U<{ (14 * 17usize).div_ceil(8) }>;
}
impl ParameterSet for Sha2_192s {
    const NAME: &'static str = "SLH-DSA-SHA2-192s";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHA_2_192_S;
}

/// SHA2 at L3 security with fast signatures
pub type Sha2_192f = Sha2L35<U24, U42>;
impl WotsParams for Sha2_192f {
    type WotsMsgLen = U<{ 24 * 2 }>;
    type WotsSigLen = U<{ 24 * 2 + 3 }>;
}
impl XmssParams for Sha2_192f {
    type HPrime = U<3>;
}
impl HypertreeParams for Sha2_192f {
    type D = U<22>;
    type H = U<66>;
}
impl ForsParams for Sha2_192f {
    type K = U<33>;
    type A = U<8>;
    type MD = U<{ (33 * 8usize).div_ceil(8) }>;
}
impl ParameterSet for Sha2_192f {
    const NAME: &'static str = "SLH-DSA-SHA2-192f";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHA_2_192_F;
}

/// SHA2 at L5 security with small signatures
pub type Sha2_256s = Sha2L35<U32, U47>;
impl WotsParams for Sha2_256s {
    type WotsMsgLen = U<{ 32 * 2 }>;
    type WotsSigLen = U<{ 32 * 2 + 3 }>;
}
impl XmssParams for Sha2_256s {
    type HPrime = U<8>;
}
impl HypertreeParams for Sha2_256s {
    type D = U<8>;
    type H = U<64>;
}
impl ForsParams for Sha2_256s {
    type K = U<22>;
    type A = U<14>;
    type MD = U<{ (14 * 22usize).div_ceil(8) }>;
}
impl ParameterSet for Sha2_256s {
    const NAME: &'static str = "SLH-DSA-SHA2-256s";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHA_2_256_S;
}

/// SHA2 at L5 security with fast signatures
pub type Sha2_256f = Sha2L35<U32, U49>;
impl WotsParams for Sha2_256f {
    type WotsMsgLen = U<{ 32 * 2 }>;
    type WotsSigLen = U<{ 32 * 2 + 3 }>;
}
impl XmssParams for Sha2_256f {
    type HPrime = U<4>;
}
impl HypertreeParams for Sha2_256f {
    type D = U<17>;
    type H = U<68>;
}
impl ForsParams for Sha2_256f {
    type K = U<35>;
    type A = U<9>;
    type MD = U<{ (35 * 9usize).div_ceil(8) }>;
}
impl ParameterSet for Sha2_256f {
    const NAME: &'static str = "SLH-DSA-SHA2-256f";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHA_2_256_F;
}
