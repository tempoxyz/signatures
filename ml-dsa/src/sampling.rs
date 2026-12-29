use self::rejection::rej_ntt_coeffs;
use crate::{
    algebra::{BaseField, Elem, Int, NttMatrix, NttPolynomial, NttVector, Polynomial, Vector},
    crypto::{G, H},
    param::{Eta, MaskSamplingSize},
};
use hybrid_array::Array;
use module_lattice::{ArraySize, Field};
#[cfg(feature = "zeroize")]
use zeroize::Zeroize;

#[path = "sampling/parallel.rs"]
mod parallel;
pub(crate) use parallel::expand_a_multi_rho_rows;
#[cfg(all(
    feature = "proof-harness",
    target_arch = "x86_64",
    target_feature = "sse2"
))]
pub(crate) use parallel::transpose_8x8_regs as parallel_transpose_8x8_regs;
#[cfg(feature = "proof-harness")]
pub(crate) use parallel::{
    shake128_init_1_serial as parallel_shake128_init_1_serial,
    shake128_init_8_lanes as parallel_shake128_init_8_lanes,
};
#[path = "sampling/rejection.rs"]
mod rejection;

// Algorithm 15 CoeffFromHalfByte, as the coefficient and whether `b` is accepted.
//
// The coefficient of a rejected half byte is unspecified.
fn coeff_from_half_byte(b: u8, eta: Eta) -> (Elem, bool) {
    let b = Int::from(b);
    match eta {
        Eta::Two => {
            // 205 / 2^10 rounds to b / 5 for b < 16.
            let b_mod_5 = b - ((205 * b) >> 10) * 5;
            (Elem::new(2) - Elem::new(b_mod_5), b < 15)
        }
        Eta::Four => (Elem::new(4) - Elem::new(b), b < 9),
    }
}

// Algorithm 29 SampleInBall (in-place into a caller-zeroed `Polynomial`)
#[inline]
pub(crate) fn sample_in_ball_into_zeroed(rho: &[u8], tau: usize, c: &mut Polynomial) {
    use shake::digest::{ExtendableOutput, Update, XofReader};

    const ONE: Elem = Elem::new(1);
    const MINUS_ONE: Elem = Elem::new(BaseField::Q - 1);
    const RATE: usize = 136;

    let mut hasher = shake::Shake256::default();
    hasher.update(rho);
    let mut reader = hasher.finalize_xof();

    let mut buf = [0u8; RATE];
    reader.read(&mut buf);
    let mut signs = u64::from_le_bytes([
        buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7],
    ]);
    let mut pos = 8;

    for i in (256 - tau)..256 {
        let j = loop {
            if pos == RATE {
                reader.read(&mut buf);
                pos = 0;
            }
            let b = usize::from(buf[pos]);
            pos += 1;
            if b <= i {
                break b;
            }
        };

        c.0[i] = c.0[j];
        c.0[j] = if signs & 1 != 0 { MINUS_ONE } else { ONE };
        signs >>= 1;
    }
}

// Algorithm 29 SampleInBall
#[inline]
pub(crate) fn sample_in_ball(rho: &[u8], tau: usize) -> Polynomial {
    let mut c = Polynomial::default();
    sample_in_ball_into_zeroed(rho, tau, &mut c);
    c
}

// Algorithm 30 RejNTTPoly
fn rej_ntt_poly(rho: &[u8], r: u8, s: u8) -> NttPolynomial {
    let mut ctx = G::default().absorb(rho).absorb(&[s]).absorb(&[r]);
    let mut a = NttPolynomial::default();

    // Squeeze 840 bytes (5 SHAKE128 blocks) in a single call rather than 3 bytes
    // at a time.  The rejection probability is ~0.098%, so 280 candidates are
    // almost always sufficient while requiring the same 5 Keccak-f permutations.
    let mut buf = [0u8; 840];
    ctx.squeeze(&mut buf);
    let mut j = rej_ntt_coeffs(a.0.as_mut(), 0, &buf);

    // Fallback: astronomically unlikely (~10^-44), but required for correctness.
    let mut tmp = [0u8; 3];
    while j < 256 {
        ctx.squeeze(&mut tmp);
        j = rej_ntt_coeffs(a.0.as_mut(), j, &tmp);
    }
    #[cfg(feature = "zeroize")]
    {
        buf.zeroize();
        tmp.zeroize();
    }
    a
}

/// Appends the coefficients `bytes` encode to `coeffs[n..]`, and returns the new count
/// (Algorithm 31, steps 4 to 16).
///
/// May write a rejected candidate to the slot at the returned count.
fn rej_bounded_coeffs(coeffs: &mut [Elem; 256], n: usize, bytes: &[u8], eta: Eta) -> usize {
    let (mut n, consumed) = rejection::rej_bounded_coeffs_simd(coeffs, n, bytes, eta);
    let mut bytes = bytes[consumed..].iter();

    // While two slots are free, each candidate is stored and the count advances only if it is
    // accepted, so the loop has no branch on a candidate.
    while n + 1 < coeffs.len() {
        let Some(&byte) = bytes.next() else {
            return n;
        };
        let (z0, is_z0_accepted) = coeff_from_half_byte(byte & 0x0F, eta);
        let (z1, is_z1_accepted) = coeff_from_half_byte(byte >> 4, eta);

        coeffs[n] = z0;
        n += usize::from(is_z0_accepted);
        coeffs[n] = z1;
        n += usize::from(is_z1_accepted);
    }

    for &byte in bytes {
        if n == coeffs.len() {
            break;
        }
        let (z0, is_z0_accepted) = coeff_from_half_byte(byte & 0x0F, eta);
        let (z1, is_z1_accepted) = coeff_from_half_byte(byte >> 4, eta);

        if is_z0_accepted {
            coeffs[n] = z0;
            n += 1;
        } else if is_z1_accepted {
            coeffs[n] = z1;
            n += 1;
        }
    }

    n
}

// Algorithm 31 RejBoundedPoly
fn rej_bounded_poly(rho: &[u8], eta: Eta, r: u16) -> Polynomial {
    let mut ctx = H::default().absorb(rho).absorb(&r.to_le_bytes());
    let mut a = Polynomial::default();

    // The reference implementation uses 136 bytes (1 SHAKE256 block) for eta=2 and 272 bytes (2 blocks) for eta=4.
    let mut buf = [0u8; 272];
    ctx.squeeze(&mut buf);
    let mut j = rej_bounded_coeffs(a.0.as_mut(), 0, &buf, eta);

    // Fallback: astronomically unlikely, but required for correctness.
    let mut tmp = [0u8; 1];
    while j < 256 {
        ctx.squeeze(&mut tmp);
        j = rej_bounded_coeffs(a.0.as_mut(), j, &tmp, eta);
    }
    #[cfg(feature = "zeroize")]
    {
        buf.zeroize();
        tmp.zeroize();
    }
    a
}

// Algorithm 32 ExpandA
pub(crate) fn expand_a<K: ArraySize, L: ArraySize>(rho: &[u8]) -> NttMatrix<K, L> {
    let mut matrix = NttMatrix::<K, L>::from_fn(|_| NttVector::default());
    let entries = matrix.0.iter_mut().zip(0u8..).flat_map(|(row, r)| {
        let indexed = row.0.iter_mut().zip(0u8..);
        indexed.map(move |(entry, s)| (entry.0.as_mut(), [s, r]))
    });
    parallel::expand_a_dynamic(rho, entries);
    matrix
}

/// Co-schedules ExpandA(rho) with tr = SHAKE256(enc, 64) in a single multi-lane Keccak pass.
pub(crate) fn expand_a_and_hash_tr<K: ArraySize, L: ArraySize>(
    rho: &[u8],
    enc: &[u8],
) -> (NttMatrix<K, L>, crate::B64) {
    let mut matrix = NttMatrix::<K, L>::from_fn(|_| NttVector::default());
    let tr = {
        let entries = matrix.0.iter_mut().zip(0u8..).flat_map(|(row, r)| {
            let indexed = row.0.iter_mut().zip(0u8..);
            indexed.map(move |(entry, s)| (entry.0.as_mut(), [s, r]))
        });
        parallel::expand_a_and_hash_tr(rho, enc, entries)
    };
    (matrix, tr.into())
}

/// Co-schedules ExpandA(rho) with tr = SHAKE256(enc, 64) into caller-provided stack rows,
/// avoiding MaybeBox heap allocations during one-shot cold verification.
pub(crate) fn expand_a_and_hash_tr_into<K: ArraySize, L: ArraySize>(
    rho: &[u8],
    enc: &[u8],
    rows: &mut Array<NttVector<L>, K>,
) -> crate::B64 {
    let entries = rows.iter_mut().zip(0u8..).flat_map(|(row, r)| {
        let indexed = row.0.iter_mut().zip(0u8..);
        indexed.map(move |(entry, s)| (entry.0.as_mut(), [s, r]))
    });
    parallel::expand_a_and_hash_tr(rho, enc, entries).into()
}

/// Algorithm 33 ExpandS for both `s1` (`0..L`) and `s2` (`L..L+K`) in a single multi-lane batch.
pub(crate) fn expand_s_pair<L: ArraySize, K: ArraySize>(
    rho: &[u8],
    eta: Eta,
) -> (Vector<L>, Vector<K>) {
    let mut s1 = Vector::<L>::default();
    let mut s2 = Vector::<K>::default();
    let entries =
        s1.0.iter_mut()
            .chain(s2.0.iter_mut())
            .zip(0u16..)
            .map(|(entry, r)| (entry.0.as_mut(), r.to_le_bytes()));
    match eta {
        Eta::Two => parallel::sample::<parallel::RejBoundedTwo>(rho, entries),
        Eta::Four => parallel::sample::<parallel::RejBoundedFour>(rho, entries),
    }
    (s1, s2)
}

// Algorithm 33 ExpandS
//
// We only do half of the algorithm here, because it's inconvenient to return two vectors of
// different sizes.  So the caller has to call twice:
//
//    let s1 = Vector::<K>::expand_s(rho, 0);
//    let s2 = Vector::<L>::expand_s(rho, L::USIZE);
#[cfg(test)]
pub(crate) fn expand_s<K: ArraySize>(rho: &[u8], eta: Eta, base: usize) -> Vector<K> {
    use module_lattice::Truncate;
    let mut vector = Vector::<K>::default();
    let base: u16 = Truncate::truncate(base);
    let entries = vector.0.iter_mut().zip(base..);
    let entries = entries.map(|(entry, r)| (entry.0.as_mut(), r.to_le_bytes()));
    match eta {
        Eta::Two => parallel::sample::<parallel::RejBoundedTwo>(rho, entries),
        Eta::Four => parallel::sample::<parallel::RejBoundedFour>(rho, entries),
    }
    vector
}

// Algorithm 34 ExpandMask
pub(crate) fn expand_mask<K, Gamma1>(rho: &[u8], mu: u16) -> Vector<K>
where
    K: ArraySize,
    Gamma1: MaskSamplingSize,
{
    let mut vector = Vector::<K>::default();
    let entries = vector.0.iter_mut().zip(0u16..);
    let entries = entries.map(|(entry, r)| (entry.0.as_mut(), (mu + r).to_le_bytes()));
    parallel::sample::<parallel::Mask<Gamma1>>(rho, entries);
    vector
}

/// Expand one mask polynomial's seed before decoding it into coefficients.
#[inline]
pub(crate) fn expand_mask_xof<Gamma1: MaskSamplingSize>(
    rho: &[u8],
    nonce: u16,
) -> Array<u8, Gamma1::SampleSize> {
    H::default()
        .absorb(rho)
        .absorb(&nonce.to_le_bytes())
        .squeeze_new::<Gamma1::SampleSize>()
}

/// Rolling lookahead pool for Algorithm 34 `ExpandMask` that fills full 8-lane Keccak batches
/// across consecutive signing attempts and zeroizes any unused polynomials on drop.
pub(crate) struct MaskPool<'a, Gamma1: MaskSamplingSize> {
    rho: &'a [u8],
    buf: [Polynomial; 8],
    head: usize,
    tail: usize,
    next_nonce: u16,
    _gamma1: core::marker::PhantomData<Gamma1>,
}

impl<'a, Gamma1: MaskSamplingSize> MaskPool<'a, Gamma1> {
    #[inline]
    pub(crate) fn new(rho: &'a [u8]) -> Self {
        Self {
            rho,
            buf: core::array::from_fn(|_| Polynomial::default()),
            head: 0,
            tail: 0,
            next_nonce: 0,
            _gamma1: core::marker::PhantomData,
        }
    }

    #[inline]
    #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
    pub(crate) fn next_vector<L: ArraySize>(&mut self, kappa: u16) -> Vector<L> {
        debug_assert_eq!(
            self.next_nonce.wrapping_sub((self.tail - self.head) as u16),
            kappa
        );
        let mut out = Vector::<L>::default();
        let mut filled = 0usize;
        let need = L::USIZE;
        while filled < need {
            if self.head == self.tail {
                let batch_len = 8usize;
                let start = self.next_nonce;
                let entries = self.buf[..batch_len]
                    .iter_mut()
                    .enumerate()
                    .map(|(i, poly)| {
                        let nonce = start.wrapping_add(i as u16).to_le_bytes();
                        (poly.0.as_mut(), nonce)
                    });
                parallel::sample::<parallel::Mask<Gamma1>>(self.rho, entries);
                self.head = 0;
                self.tail = batch_len;
                self.next_nonce = start.wrapping_add(batch_len as u16);
            }
            let take = (self.tail - self.head).min(need - filled);
            for i in 0..take {
                out.0[filled + i] = self.buf[self.head + i].clone();
            }
            self.head += take;
            filled += take;
        }
        out
    }
}

#[cfg(feature = "zeroize")]
impl<Gamma1: MaskSamplingSize> Drop for MaskPool<'_, Gamma1> {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        for p in &mut self.buf {
            p.zeroize();
        }
    }
}

#[cfg(test)]
#[allow(clippy::as_conversions)]
#[allow(clippy::cast_possible_truncation)]
mod test {
    use super::*;
    use hybrid_array::typenum::{U16, U256};

    fn max_abs_1(p: &Polynomial) -> bool {
        p.0.iter()
            .all(|x| x.0 == 0 || x.0 == 1 || x.0 == BaseField::Q - 1)
    }

    fn hamming_weight(p: &Polynomial) -> usize {
        p.0.iter().filter(|x| x.0 != 0).count()
    }

    // Verify that SampleInBall returns a polynomial with the following properties:
    //   a. All coefficients are from {-1, 0, 1}
    //   b. Hamming weight is exactly tau
    //
    // We test 256 samples for each value of
    #[test]
    fn test_sample_in_ball() {
        for tau in 1..65 {
            for seed in 0_usize..255 {
                let rho = ((tau as u16) << 8) + (seed as u16);
                let p = sample_in_ball(&rho.to_be_bytes(), tau);
                assert_eq!(hamming_weight(&p), tau);
                assert!(max_abs_1(&p));
            }
        }
    }

    // Verify that RejNTTPoly produces samples that are in the proper range, and roughly uniform.
    // For the "roughly uniform" criterion,
    #[test]
    fn test_rej_ntt_poly() {
        let sample: Array<Array<Elem, U256>, U16> = Array::from_fn(|i| {
            let i = i as u8;
            let rho = [i; 32];
            rej_ntt_poly(&rho, i, i + 1).0
        });

        let sample = sample.as_flattened();

        let all_in_range = sample.iter().all(|x| x.0 < BaseField::Q);
        assert!(all_in_range);

        // TODO measure uniformity
    }

    #[test]
    fn test_sample_cbd() {
        let rho = [0; 32];

        // Eta = 2
        let sample = rej_bounded_poly(&rho, Eta::Two, 0).0;
        let all_in_range = sample.iter().map(|x| *x + Elem::new(2)).all(|x| x.0 < 5);
        assert!(all_in_range);
        // TODO measure uniformity

        // Eta = 4
        let sample = rej_bounded_poly(&rho, Eta::Four, 0).0;
        let all_in_range = sample.iter().map(|x| *x + Elem::new(4)).all(|x| x.0 < 9);
        assert!(all_in_range);
        // TODO measure uniformity
    }

    #[allow(clippy::integer_division_remainder_used, reason = "test oracle")]
    fn coeff_from_half_byte_reference(b: u8, eta: Eta) -> Option<Elem> {
        match eta {
            Eta::Two if b < 15 => Some(Elem::new(2) - Elem::new(u32::from(b % 5))),
            Eta::Four if b < 9 => Some(Elem::new(4) - Elem::new(u32::from(b))),
            _ => None,
        }
    }

    fn rej_bounded_coeffs_reference(
        coeffs: &mut [Elem; 256],
        mut n: usize,
        bytes: &[u8],
        eta: Eta,
    ) -> usize {
        for byte in bytes {
            for half in [byte & 0x0F, byte >> 4] {
                if let Some(z) = coeff_from_half_byte_reference(half, eta)
                    && n < 256
                {
                    coeffs[n] = z;
                    n += 1;
                }
            }
        }
        n
    }

    #[test]
    fn coeff_from_half_byte_matches_fips_204() {
        for eta in [Eta::Two, Eta::Four] {
            for b in 0..16 {
                let (z, is_accepted) = coeff_from_half_byte(b, eta);
                let expected = coeff_from_half_byte_reference(b, eta);
                assert_eq!(is_accepted.then_some(z), expected, "b = {b}");
            }
        }
    }

    #[test]
    fn rej_bounded_coeffs_from_every_count() {
        let mut random = [0u8; 136];
        H::default().absorb(&[1]).squeeze(&mut random);
        let mut rejected_first = random;
        rejected_first[..30].fill(0xff);
        let mut accepted_first = random;
        accepted_first[..30].fill(0);
        let mut alternating = random;
        alternating[..30].fill(0xf0);

        for eta in [Eta::Two, Eta::Four] {
            for bytes in [
                random,
                rejected_first,
                accepted_first,
                alternating,
                [0x0f; 136],
                [0xff; 136],
                [0; 136],
            ] {
                for start in 0..=256 {
                    let mut expected = [Elem::new(0); 256];
                    let expected_n =
                        rej_bounded_coeffs_reference(&mut expected, start, &bytes, eta);

                    let mut coeffs = [Elem::new(0); 256];
                    let n = rej_bounded_coeffs(&mut coeffs, start, &bytes, eta);

                    assert_eq!(n, expected_n, "start = {start}");
                    assert_eq!(coeffs[start..n], expected[start..n], "start = {start}");
                    assert!(coeffs[..start].iter().all(|x| x.0 == 0), "start = {start}");
                }
            }
        }
    }

    #[test]
    #[allow(clippy::integer_division_remainder_used, reason = "tests")]
    fn rej_bounded_coeffs_for_every_acceptance_mask() {
        for (eta, bound) in [(Eta::Two, 15u8), (Eta::Four, 9u8)] {
            for mask in 0..=255u8 {
                // Eight half bytes, accepted where the mask has a bit, between two groups
                // which are accepted and rejected in turn.
                let half_byte = |i: usize| {
                    let (bound, mask) = (usize::from(bound), usize::from(mask));
                    let value = if mask >> i & 1 == 1 {
                        (i * 3 + mask) % bound
                    } else {
                        bound + (i + mask) % (16 - bound)
                    };
                    value as u8
                };
                let group: [u8; 4] =
                    core::array::from_fn(|i| half_byte(2 * i) | half_byte(2 * i + 1) << 4);
                let mut bytes = [0x4f; 12];
                bytes[4..8].copy_from_slice(&group);

                for start in [0, 1, 100, 243, 244, 245, 248, 250, 256] {
                    let mut expected = [Elem::new(0); 256];
                    let expected_n =
                        rej_bounded_coeffs_reference(&mut expected, start, &bytes, eta);

                    let mut coeffs = [Elem::new(0); 256];
                    let n = rej_bounded_coeffs(&mut coeffs, start, &bytes, eta);

                    assert_eq!(n, expected_n, "mask = {mask}, start = {start}");
                    assert_eq!(coeffs[start..n], expected[start..n], "mask = {mask}");
                    assert!(coeffs[..start].iter().all(|x| x.0 == 0), "mask = {mask}");
                }
            }
        }
    }

    #[test]
    fn expansions_match_single_instances() {
        fn check<K: ArraySize, L: ArraySize, Gamma1: MaskSamplingSize>(eta: Eta) {
            for n in 0..4u8 {
                let rho = [n; 32];
                let a = expand_a::<K, L>(&rho);
                for (r, row) in a.0.iter().enumerate() {
                    for (s, entry) in row.0.iter().enumerate() {
                        assert_eq!(*entry, rej_ntt_poly(&rho, r as u8, s as u8));
                    }
                }

                let rhop = [n; 64];
                let s = expand_s::<K>(&rhop, eta, 300);
                for (r, entry) in s.0.iter().enumerate() {
                    assert_eq!(*entry, rej_bounded_poly(&rhop, eta, 300 + r as u16));
                }

                let y = expand_mask::<L, Gamma1>(&rhop, 65_000);
                for (r, entry) in y.0.iter().enumerate() {
                    let v = expand_mask_xof::<Gamma1>(&rhop, 65_000 + r as u16);
                    assert_eq!(*entry, Gamma1::unpack(&v));
                }
            }
        }

        use crate::{MlDsa44, MlDsa65, MlDsa87, ParameterSet as P};
        check::<<MlDsa44 as P>::K, <MlDsa44 as P>::L, <MlDsa44 as P>::Gamma1>(Eta::Two);
        check::<<MlDsa65 as P>::K, <MlDsa65 as P>::L, <MlDsa65 as P>::Gamma1>(Eta::Four);
        check::<<MlDsa87 as P>::K, <MlDsa87 as P>::L, <MlDsa87 as P>::Gamma1>(Eta::Two);
    }
}
