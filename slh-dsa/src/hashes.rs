//! Hash functions used in the SLH-DSA signature scheme
//!
//! Each parameter set defines several functions derived from the core hash function (SHA2 or SHAKE)
//! A `HashSuite` contains all of these functions, defined in FIPS-205 section 10
mod sha2;
mod shake;

use core::fmt::Debug;

use hybrid_array::{Array, ArraySize};

pub use sha2::*;
pub use shake::*;

use crate::{
    PkSeed, SkPrf, SkSeed,
    address::{Address, WotsHash},
};

/// Children of a node in a batch of `H` calls. When climbing an authentication
/// path, the output slot already holds one child, so only its sibling is needed.
pub(crate) enum HInput<'a, N: ArraySize> {
    Pair(&'a Array<u8, N>, &'a Array<u8, N>),
    LeftSibling(&'a Array<u8, N>),
    RightSibling(&'a Array<u8, N>),
}

impl<'a, N: ArraySize> HInput<'a, N> {
    /// Return the children in left-to-right order before overwriting `node`.
    fn children(self, node: &'a Array<u8, N>) -> (&'a Array<u8, N>, &'a Array<u8, N>) {
        match self {
            Self::Pair(left, right) => (left, right),
            Self::LeftSibling(left) => (left, node),
            Self::RightSibling(right) => (node, right),
        }
    }
}

/// A trait specifying the hash functions described in FIPS-205 section 10
pub(crate) trait HashSuite: Sized + Clone + Debug + Send + Sync {
    type N: ArraySize + Debug + Clone + PartialEq + Eq + Send + Sync;
    type M: ArraySize + Debug + Clone + PartialEq + Eq + Send + Sync;

    /// Instantiates the hash suite.
    fn new_from_pk_seed(pk_seed: &PkSeed<Self::N>) -> Self;

    /// Pseudorandom function that generates the randomizer for the randomized hashing of the message to be signed.
    fn prf_msg(
        sk_prf: &SkPrf<Self::N>,
        opt_rand: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::N>;

    /// Hashes a message using a given randomizer
    fn h_msg(
        rand: &Array<u8, Self::N>,
        pk_seed: &PkSeed<Self::N>,
        pk_root: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::M>;

    /// PRF that is used to generate the secret values in WOTS+ and FORS private keys.
    fn prf_sk(&self, sk_seed: &SkSeed<Self::N>, adrs: &impl Address) -> Array<u8, Self::N>;

    /// A hash function that maps an L*N-byte string to an N-byte string. Used for the chain function in WOTS+.
    /// Message length must be a multiple of `N`. Panics otherwise.
    fn t<L: ArraySize>(
        &self,
        adrs: &impl Address,
        m: &Array<Array<u8, Self::N>, L>,
    ) -> Array<u8, Self::N>;

    /// Specialization of `t` for 2*chunk messages. Used to compute Merkle tree nodes.
    /// May be reimplemented for better performance.
    fn h(
        &self,
        adrs: &impl Address,
        m1: &Array<u8, Self::N>,
        m2: &Array<u8, Self::N>,
    ) -> Array<u8, Self::N>;

    /// Hash function that takes an N-byte input to an N-byte output
    /// Used for the WOTS+ chain function
    fn f(&self, adrs: &impl Address, m: &Array<u8, Self::N>) -> Array<u8, Self::N>;

    /// Whether to buffer small FORS subtrees for parallel hashing during signing.
    fn batch_fors_subtrees(&self) -> bool {
        false
    }

    /// Whether this hash suite supports the SHAKE lane-sliced multi-signature batch verifier.
    fn supports_shake_batch_verify() -> bool {
        false
    }

    /// `prf_sk` for many addresses: `out[i]` is computed under `adrs` after `at(&mut adrs, i)`.
    /// May be reimplemented to compute several values in parallel.
    fn prf_sk_many<A: Address + Clone>(
        &self,
        sk_seed: &SkSeed<Self::N>,
        adrs: &A,
        at: impl Fn(&mut A, usize),
        out: &mut [Array<u8, Self::N>],
    ) {
        let mut adrs = adrs.clone();
        for (i, out) in out.iter_mut().enumerate() {
            at(&mut adrs, i);
            *out = self.prf_sk(sk_seed, &adrs);
        }
    }

    /// `f` for many independent inputs, in place: `vals[i]` is replaced by its hash under
    /// `adrs` after `at(&mut adrs, i)`.
    /// May be reimplemented to compute several values in parallel.
    fn f_many<A: Address + Clone>(
        &self,
        adrs: &A,
        at: impl Fn(&mut A, usize),
        vals: &mut [Array<u8, Self::N>],
    ) {
        let mut adrs = adrs.clone();
        for (i, val) in vals.iter_mut().enumerate() {
            at(&mut adrs, i);
            *val = self.f(&adrs, val);
        }
    }

    /// `t` for many independent inputs: `out[i]` is computed under `adrs` after `at(&mut adrs, i)`.
    /// May be reimplemented to absorb several inputs in parallel.
    fn t_many<A: Address + Clone, L: ArraySize>(
        &self,
        adrs: &A,
        at: impl Fn(&mut A, usize),
        m: &[Array<Array<u8, Self::N>, L>],
        out: &mut [Array<u8, Self::N>],
    ) {
        let mut adrs = adrs.clone();
        for (i, (m, out)) in m.iter().zip(out.iter_mut()).enumerate() {
            at(&mut adrs, i);
            *out = self.t(&adrs, m);
        }
    }

    /// Hash independent pairs. For each output slot, `at` sets the parent
    /// address and supplies both children or the sibling of the current node.
    fn h_many<'a, A: Address + Clone>(
        &self,
        adrs: &A,
        at: impl Fn(&mut A, usize) -> HInput<'a, Self::N>,
        out: &mut [Array<u8, Self::N>],
    ) {
        let mut adrs = adrs.clone();
        for (i, node) in out.iter_mut().enumerate() {
            let (left, right) = at(&mut adrs, i).children(node);
            *node = self.h(&adrs, left, right);
        }
    }

    /// The WOTS+ chaining function (FIPS-205 Algorithm 4) applied to many chains: `vals[i]` is
    /// replaced by the result of applying `f` to it `steps[i]` times, starting at hash address
    /// `start[i]`, under `adrs` after `at(&mut adrs, i)`.
    /// May be reimplemented to advance several chains in parallel.
    fn f_chains(
        &self,
        adrs: &WotsHash,
        at: impl Fn(&mut WotsHash, usize),
        vals: &mut [Array<u8, Self::N>],
        start: &[u32],
        steps: &[u32],
    ) {
        for (i, val) in vals.iter_mut().enumerate() {
            let mut adrs = adrs.clone();
            at(&mut adrs, i);
            for j in start[i]..start[i] + steps[i] {
                adrs.hash_adrs.set(j);
                *val = self.f(&adrs, val);
            }
        }
    }

    /// Batched `f` across independent `PK.seed`s and addresses, in place.
    #[cfg(feature = "alloc")]
    fn batch_f<A: Address>(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[A],
        vals: &mut [Array<u8, Self::N>],
    ) {
        for ((pk_seed, adrs), val) in pk_seeds.iter().zip(adrs).zip(vals) {
            let suite = Self::new_from_pk_seed(pk_seed);
            *val = suite.f(adrs, val);
        }
    }

    /// Batched `h` across independent `PK.seed`s and addresses.
    #[cfg(feature = "alloc")]
    fn batch_h<A: Address>(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[A],
        pairs: &[Array<u8, Self::N>],
        out: &mut [Array<u8, Self::N>],
    ) {
        for (((pk_seed, adrs), pair), out) in pk_seeds
            .iter()
            .zip(adrs)
            .zip(pairs.chunks_exact(2))
            .zip(out)
        {
            let suite = Self::new_from_pk_seed(pk_seed);
            *out = suite.h(adrs, &pair[0], &pair[1]);
        }
    }

    /// Batched `t` across independent `PK.seed`s and addresses.
    #[cfg(feature = "alloc")]
    fn batch_t<A: Address, L: ArraySize>(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[A],
        vals: &[Array<Array<u8, Self::N>, L>],
        out: &mut [Array<u8, Self::N>],
    ) {
        for (((pk_seed, adrs), val), out) in pk_seeds.iter().zip(adrs).zip(vals).zip(out) {
            let suite = Self::new_from_pk_seed(pk_seed);
            *out = suite.t(adrs, val);
        }
    }

    /// Batched WOTS+ chaining across independent `PK.seed`s and addresses.
    #[cfg(feature = "alloc")]
    fn batch_f_chains(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[WotsHash],
        vals: &mut [Array<u8, Self::N>],
        start: &[u32],
        steps: &[u32],
    ) {
        for i in 0..vals.len() {
            let suite = Self::new_from_pk_seed(pk_seeds[i]);
            let mut a = adrs[i].clone();
            for j in start[i]..start[i] + steps[i] {
                a.hash_adrs.set(j);
                vals[i] = suite.f(&a, &vals[i]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use hex_literal::hex;
    fn prf_msg<H: HashSuite>(expected: &[u8]) {
        let sk_prf = SkPrf(Array::<u8, H::N>::from_fn(|_| 0));
        let opt_rand = Array::<u8, H::N>::from_fn(|_| 1);
        let msg = [2u8; 32];

        let result = H::prf_msg(&sk_prf, &opt_rand, &[&[msg]]);

        assert_eq!(result.as_slice(), expected);
    }

    fn h_msg<H: HashSuite>(expected: &[u8]) {
        let rand = Array::<u8, H::N>::from_fn(|_| 0);
        let pk_seed = PkSeed(Array::<u8, H::N>::from_fn(|_| 1));
        let pk_root = Array::<u8, H::N>::from_fn(|_| 2);
        let msg = [3u8; 32];

        let result = H::h_msg(&rand, &pk_seed, &pk_root, &[&[msg]]);

        assert_eq!(result.as_slice(), expected);
    }

    #[test]
    fn prf_msg_shake128f() {
        prf_msg::<Shake128f>(&hex!("bc5c062307df0a41aeeae19ad655f7b2"));
    }

    #[test]
    fn prf_msg_sha2_128_f() {
        prf_msg::<Sha2_128f>(&hex!("6a4b5cf23911d4f3a6591d7003445316"));
    }

    // Exercises the mgf1_sha256 function
    #[test]
    fn h_msg_sha2_128_f() {
        h_msg::<Sha2_128f>(&hex!(
            "56658221f675d907a309255e8faef639d11e6a1118fa05d3bbd26179a7e0a54a7f5b"
        ));
    }

    // Exercises the mgf1_sha512 function
    #[test]
    fn h_msg_sha2_256_f() {
        h_msg::<Sha2_256f>(&hex!(
            "8c86dfb66392d1b647df0deab90be68fb6f988513e84d3ef75fa68591122bb5d74f6413672db5164e56492b7ca2c2e0335"
        ));
    }
}
