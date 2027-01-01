use core::ops::Add;
use hybrid_array::{
    Array,
    typenum::{Len, Length, Sum, Unsigned},
};
use module_lattice::{ArraySize, EncodingSize, Truncate, VectorEncodingSize};

use crate::algebra::{BaseField, Elem, Polynomial, Vector, sub_from};
use module_lattice::Field;

#[inline(always)]
fn z_coeff(v: u64, mask: u64, b: u32) -> (Elem, u32) {
    let val: u32 = Truncate::truncate(v & mask);
    let diff = b.wrapping_sub(val);
    (Elem::new(diff), 0u32.wrapping_sub(diff >> 31))
}

#[inline(always)]
fn unpack_z_coeffs_inline(enc: &[u8], bits: usize, b: u32, out: &mut [Elem; 256]) {
    let mask = (1u64 << bits) - 1;
    let mut neg = [0u32; 256];
    let stride = bits >> 1;
    assert!(enc.len() == 64 * stride);
    for i in 0..64 {
        let base = i * stride;
        let bytes = &enc[base..base + stride];
        let lo = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let hi = if bits == 18 {
            u64::from(bytes[8])
        } else {
            u64::from(bytes[8]) | (u64::from(bytes[9]) << 8)
        };
        let last = (lo >> (3 * bits)) | (hi << (64 - 3 * bits));
        let j = 4 * i;
        (out[j], neg[j]) = z_coeff(lo, mask, b);
        (out[j + 1], neg[j + 1]) = z_coeff(lo >> bits, mask, b);
        (out[j + 2], neg[j + 2]) = z_coeff(lo >> (2 * bits), mask, b);
        (out[j + 3], neg[j + 3]) = z_coeff(last, mask, b);
    }
    core::hint::black_box(&mut neg);
    for i in 0..256 {
        out[i] = Elem::new(out[i].0.wrapping_add(neg[i] & BaseField::Q));
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[target_feature(
    enable = "avx512f",
    enable = "avx512bw",
    enable = "avx512dq",
    enable = "avx512vl"
)]
#[allow(
    unsafe_code,
    clippy::as_conversions,
    clippy::cast_possible_wrap,
    reason = "16-wide branchless AVX-512 ByteDecode for 18-bit and 20-bit z polynomials"
)]
fn unpack_z_coeffs_avx512(enc: &[u8], bits: usize, b: u32, out: &mut [Elem; 256]) {
    use core::arch::x86_64::{
        _mm_loadu_si128, _mm_maskz_loadu_epi8, _mm_setr_epi8, _mm512_and_si512,
        _mm512_broadcast_i32x4, _mm512_castsi128_si512, _mm512_cmplt_epi32_mask,
        _mm512_inserti32x4, _mm512_mask_add_epi32, _mm512_set1_epi32, _mm512_setr_epi32,
        _mm512_setzero_si512, _mm512_shuffle_epi8, _mm512_srlv_epi32, _mm512_storeu_si512,
        _mm512_sub_epi32,
    };

    if bits != 18 && bits != 20 {
        unpack_z_coeffs_inline(enc, bits, b, out);
        return;
    }

    let expected_len = 32 * bits;
    assert!(enc.len() >= expected_len);

    let vb = _mm512_set1_epi32(b as i32);
    let vq = _mm512_set1_epi32(BaseField::Q as i32);
    let zero = _mm512_setzero_si512();
    let src = enc.as_ptr();
    let dst = out.as_mut_ptr().cast::<i32>();

    if bits == 18 {
        // 4 coeffs = 9 bytes; 16 coeffs = 36 bytes (4 x 128-bit lanes).
        let shuf = _mm512_broadcast_i32x4(_mm_setr_epi8(
            0, 1, 2, -1, 2, 3, 4, -1, 4, 5, 6, -1, 6, 7, 8, -1,
        ));
        let shifts = _mm512_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6);
        let mask = _mm512_set1_epi32(0x3_FFFF);

        for i in 0..16 {
            let base = 36 * i;
            // SAFETY: `enc.len() >= 576`; for `i < 15`, `base + 27 + 16 <= 547 < 576`;
            // for `i == 15`, masked 9-byte loads stay strictly within `[0..576)`.
            let raw = unsafe {
                if i < 15 {
                    let l0 = _mm_loadu_si128(src.add(base).cast());
                    let l1 = _mm_loadu_si128(src.add(base + 9).cast());
                    let l2 = _mm_loadu_si128(src.add(base + 18).cast());
                    let l3 = _mm_loadu_si128(src.add(base + 27).cast());
                    let v = _mm512_castsi128_si512(l0);
                    let v = _mm512_inserti32x4::<1>(v, l1);
                    let v = _mm512_inserti32x4::<2>(v, l2);
                    _mm512_inserti32x4::<3>(v, l3)
                } else {
                    let l0 = _mm_loadu_si128(src.add(base).cast());
                    let l1 = _mm_loadu_si128(src.add(base + 9).cast());
                    let l2 = _mm_loadu_si128(src.add(base + 18).cast());
                    let l3 = _mm_maskz_loadu_epi8(0x01FF, src.add(base + 27).cast());
                    let v = _mm512_castsi128_si512(l0);
                    let v = _mm512_inserti32x4::<1>(v, l1);
                    let v = _mm512_inserti32x4::<2>(v, l2);
                    _mm512_inserti32x4::<3>(v, l3)
                }
            };
            let vals = _mm512_and_si512(
                _mm512_srlv_epi32(_mm512_shuffle_epi8(raw, shuf), shifts),
                mask,
            );
            let diff = _mm512_sub_epi32(vb, vals);
            let neg = _mm512_cmplt_epi32_mask(diff, zero);
            let res = _mm512_mask_add_epi32(diff, neg, diff, vq);
            // SAFETY: `out` has 256 `Elem`s (`i32`-layout); `16 * i + 16 <= 256`.
            unsafe { _mm512_storeu_si512(dst.add(16 * i).cast(), res) };
        }
    } else {
        // 20-bit: 4 coeffs = 10 bytes; 16 coeffs = 40 bytes (4 x 128-bit lanes).
        let shuf = _mm512_broadcast_i32x4(_mm_setr_epi8(
            0, 1, 2, -1, 2, 3, 4, -1, 5, 6, 7, -1, 7, 8, 9, -1,
        ));
        let shifts = _mm512_setr_epi32(0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4);
        let mask = _mm512_set1_epi32(0xF_FFFF);

        for i in 0..16 {
            let base = 40 * i;
            // SAFETY: `enc.len() >= 640`; for `i < 15`, `base + 30 + 16 <= 606 < 640`;
            // for `i == 15`, masked 10-byte load stays strictly within `[0..640)`.
            let raw = unsafe {
                if i < 15 {
                    let l0 = _mm_loadu_si128(src.add(base).cast());
                    let l1 = _mm_loadu_si128(src.add(base + 10).cast());
                    let l2 = _mm_loadu_si128(src.add(base + 20).cast());
                    let l3 = _mm_loadu_si128(src.add(base + 30).cast());
                    let v = _mm512_castsi128_si512(l0);
                    let v = _mm512_inserti32x4::<1>(v, l1);
                    let v = _mm512_inserti32x4::<2>(v, l2);
                    _mm512_inserti32x4::<3>(v, l3)
                } else {
                    let l0 = _mm_loadu_si128(src.add(base).cast());
                    let l1 = _mm_loadu_si128(src.add(base + 10).cast());
                    let l2 = _mm_loadu_si128(src.add(base + 20).cast());
                    let l3 = _mm_maskz_loadu_epi8(0x03FF, src.add(base + 30).cast());
                    let v = _mm512_castsi128_si512(l0);
                    let v = _mm512_inserti32x4::<1>(v, l1);
                    let v = _mm512_inserti32x4::<2>(v, l2);
                    _mm512_inserti32x4::<3>(v, l3)
                }
            };
            let vals = _mm512_and_si512(
                _mm512_srlv_epi32(_mm512_shuffle_epi8(raw, shuf), shifts),
                mask,
            );
            let diff = _mm512_sub_epi32(vb, vals);
            let neg = _mm512_cmplt_epi32_mask(diff, zero);
            let res = _mm512_mask_add_epi32(diff, neg, diff, vq);
            // SAFETY: `out` has 256 `Elem`s (`i32`-layout); `16 * i + 16 <= 256`.
            unsafe { _mm512_storeu_si512(dst.add(16 * i).cast(), res) };
        }
    }
}

#[inline(never)]
pub(crate) fn unpack_z_coeffs(enc: &[u8], bits: usize, b: u32, out: &mut [Elem; 256]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::ntt::has_avx512() {
        #[allow(unsafe_code)]
        // SAFETY: AVX-512F/BW/DQ/VL support was detected above.
        unsafe {
            unpack_z_coeffs_avx512(enc, bits, b, out);
        }
        return;
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::ntt::has_avx2() {
        #[target_feature(enable = "avx2")]
        fn avx2(enc: &[u8], bits: usize, b: u32, out: &mut [Elem; 256]) {
            unpack_z_coeffs_inline(enc, bits, b, out);
        }
        #[allow(unsafe_code)]
        // SAFETY: AVX2 support was detected above.
        unsafe {
            avx2(enc, bits, b, out);
        }
        return;
    }
    unpack_z_coeffs_inline(enc, bits, b, out);
}

#[inline(always)]
pub(crate) fn encode_w1_4bit_inline(w1: &[Elem; 256], out: &mut [u8]) {
    for i in 0..128 {
        let lo = w1[2 * i].0.to_le_bytes()[0];
        let hi = w1[2 * i + 1].0.to_le_bytes()[0];
        out[i] = lo | (hi << 4);
    }
}

#[inline(always)]
pub(crate) fn encode_w1_6bit_inline(w1: &[Elem; 256], out: &mut [u8]) {
    for i in 0..64 {
        let j = 4 * i;
        let packed = w1[j].0 | (w1[j + 1].0 << 6) | (w1[j + 2].0 << 12) | (w1[j + 3].0 << 18);
        let b = packed.to_le_bytes();
        out[3 * i] = b[0];
        out[3 * i + 1] = b[1];
        out[3 * i + 2] = b[2];
    }
}

/// Fast vectorized SimpleBitPack for w1 (4-bit for ML-DSA-65/87, 6-bit for ML-DSA-44).
#[inline(never)]
pub(crate) fn encode_w1_poly(w1: &[Elem; 256], out: &mut [u8]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::ntt::has_avx512() {
        #[allow(unsafe_code)]
        // SAFETY: AVX-512 support was detected above.
        unsafe {
            crate::ntt::avx512_ntt::encode_w1(w1.into(), out);
        }
        return;
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::ntt::has_avx2() {
        #[target_feature(enable = "avx2")]
        fn avx2(w1: &[Elem; 256], out: &mut [u8]) {
            if out.len() == 128 {
                encode_w1_4bit_inline(w1, out);
            } else {
                encode_w1_6bit_inline(w1, out);
            }
        }
        #[allow(unsafe_code)]
        // SAFETY: AVX2 support was detected above.
        unsafe {
            avx2(w1, out);
        }
        return;
    }
    if out.len() == 128 {
        encode_w1_4bit_inline(w1, out);
    } else {
        encode_w1_6bit_inline(w1, out);
    }
}

#[inline(always)]
pub(crate) fn decode_t1_poly_inline<const SHIFT: u32>(enc: &[u8], out: &mut [Elem; 256]) {
    // The 256 ten-bit coefficients occupy exactly 64 groups of five bytes.
    assert!(enc.len() == 320);
    for group in 0..64 {
        let start = 5 * group;
        let bytes = &enc[start..start + 5];
        let v = u64::from(bytes[0])
            | (u64::from(bytes[1]) << 8)
            | (u64::from(bytes[2]) << 16)
            | (u64::from(bytes[3]) << 24)
            | (u64::from(bytes[4]) << 32);
        let c0: u32 = Truncate::truncate(v & 0x3ff);
        let c1: u32 = Truncate::truncate((v >> 10) & 0x3ff);
        let c2: u32 = Truncate::truncate((v >> 20) & 0x3ff);
        let c3: u32 = Truncate::truncate((v >> 30) & 0x3ff);
        out[4 * group] = Elem::new(c0 << SHIFT);
        out[4 * group + 1] = Elem::new(c1 << SHIFT);
        out[4 * group + 2] = Elem::new(c2 << SHIFT);
        out[4 * group + 3] = Elem::new(c3 << SHIFT);
    }
}

/// Whole-register AVX-512BW 10-bit `SimpleBitUnpack` for `t1`, fused with shift-left-`SHIFT`.
///
/// Unpacks 16 coefficients from 20 bytes per step and writes one 64-byte ZMM store directly,
/// eliminating store-to-load forwarding stalls before the AVX-512 forward NTT.
///
/// # Safety
/// `out` must be valid for writes of 256 contiguous `Elem` values (1024 bytes).
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[inline]
#[allow(
    unsafe_code,
    reason = "enc.len() >= 320 and caller guarantees out has 256 Elems (1024 bytes)"
)]
#[target_feature(enable = "avx512f", enable = "avx512bw", enable = "avx512vl")]
pub(crate) unsafe fn decode_t1_poly_avx512<const SHIFT: u32>(enc: &[u8], out: *mut Elem) {
    use core::arch::x86_64::{
        _mm_loadu_si128, _mm512_and_si512, _mm512_broadcast_i32x4, _mm512_inserti32x4,
        _mm512_loadu_si512, _mm512_set1_epi32, _mm512_setr_epi32, _mm512_shuffle_epi8,
        _mm512_slli_epi32, _mm512_srlv_epi32, _mm512_storeu_si512,
    };
    assert!(enc.len() >= 320);
    // Lane 0..2 come from lo = enc[20*g..20*g+16]; lane 3 comes from hi = enc[20*g+4..20*g+20].
    const SHUF: [i8; 64] = [
        0, 1, -1, -1, 1, 2, -1, -1, 2, 3, -1, -1, 3, 4, -1, -1, 5, 6, -1, -1, 6, 7, -1, -1, 7, 8,
        -1, -1, 8, 9, -1, -1, 10, 11, -1, -1, 11, 12, -1, -1, 12, 13, -1, -1, 13, 14, -1, -1, 11,
        12, -1, -1, 12, 13, -1, -1, 13, 14, -1, -1, 14, 15, -1, -1,
    ];
    // SAFETY: SHUF is 64 bytes.
    let shuf = unsafe { _mm512_loadu_si512(SHUF.as_ptr().cast()) };
    let rshift = _mm512_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6);
    let mask10 = _mm512_set1_epi32(0x3ff);
    let out = out.cast::<[Elem; 16]>();
    for (g, bytes) in enc[..320].as_chunks::<20>().0.iter().enumerate() {
        let p = bytes.as_ptr();
        // SAFETY: both 16-byte loads fit in this 20-byte group.
        let (lo, hi) = unsafe { (_mm_loadu_si128(p.cast()), _mm_loadu_si128(p.add(4).cast())) };
        let raw = _mm512_inserti32x4::<3>(_mm512_broadcast_i32x4(lo), hi);
        let paired = _mm512_shuffle_epi8(raw, shuf);
        let shifted = _mm512_and_si512(_mm512_srlv_epi32(paired, rshift), mask10);
        let scaled = if SHIFT == 0 {
            shifted
        } else {
            _mm512_slli_epi32::<SHIFT>(shifted)
        };
        // SAFETY: the caller provides space for all 16 groups of 16 coefficients.
        unsafe { _mm512_storeu_si512(out.add(g).cast(), scaled) };
    }
}

/// Fast vectorized 10-bit SimpleBitUnpack for t1, optionally fused with shift-left-13.
#[inline(never)]
pub(crate) fn decode_t1_poly<const SHIFT: u32>(enc: &[u8], out: &mut [Elem; 256]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::ntt::has_avx512() {
        #[target_feature(
            enable = "avx512f",
            enable = "avx512bw",
            enable = "avx512dq",
            enable = "avx512vl"
        )]
        fn avx512<const SHIFT: u32>(enc: &[u8], out: &mut [Elem; 256]) {
            #[allow(
                unsafe_code,
                reason = "out is a valid 256-Elem mutable array reference"
            )]
            // SAFETY: `out` is valid for writes of 256 contiguous `Elem` values.
            unsafe {
                decode_t1_poly_avx512::<SHIFT>(enc, out.as_mut_ptr());
            }
        }
        #[allow(unsafe_code)]
        // SAFETY: AVX-512 support was detected above.
        unsafe {
            avx512::<SHIFT>(enc, out);
        }
        return;
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::ntt::has_avx2() {
        #[target_feature(enable = "avx2")]
        fn avx2<const SHIFT: u32>(enc: &[u8], out: &mut [Elem; 256]) {
            decode_t1_poly_inline::<SHIFT>(enc, out);
        }
        #[allow(unsafe_code)]
        // SAFETY: AVX2 support was detected above.
        unsafe {
            avx2::<SHIFT>(enc, out);
        }
        return;
    }
    decode_t1_poly_inline::<SHIFT>(enc, out);
}

/// A pair of integers that describes a range
pub trait RangeEncodingSize {
    type Min: Unsigned;
    type Max: Unsigned;
    type EncodingSize: EncodingSize;
}

impl<A, B> RangeEncodingSize for (A, B)
where
    A: Unsigned + Add<B>,
    B: Unsigned,
    Sum<A, B>: Len,
    Length<Sum<A, B>>: EncodingSize,
{
    type Min = A;
    type Max = B;
    type EncodingSize = Length<Sum<A, B>>;
}

pub(crate) type RangeMin<A, B> = <(A, B) as RangeEncodingSize>::Min;
pub(crate) type RangeMax<A, B> = <(A, B) as RangeEncodingSize>::Max;
pub(crate) type RangeEncodingBits<A, B> = <(A, B) as RangeEncodingSize>::EncodingSize;
pub(crate) type RangeEncodedPolynomialSize<A, B> =
    <RangeEncodingBits<A, B> as EncodingSize>::EncodedPolynomialSize;
pub(crate) type RangeEncodedPolynomial<A, B> = Array<u8, RangeEncodedPolynomialSize<A, B>>;
pub(crate) type RangeEncodedVectorSize<A, B, K> =
    <RangeEncodingBits<A, B> as VectorEncodingSize<K>>::EncodedVectorSize;
pub(crate) type RangeEncodedVector<A, B, K> = Array<u8, RangeEncodedVectorSize<A, B, K>>;

/// Algorithm 16 SimpleBitPack. Each group ends at a byte boundary, so
/// consecutive groups can be written without carrying bits between them.
#[inline]
pub(crate) fn pack_poly<D: EncodingSize>(p: &Polynomial) -> module_lattice::EncodedPolynomial<D> {
    let values = D::ValueStep::USIZE;
    let bytes = D::ByteStep::USIZE;
    const { assert!(D::ByteStep::USIZE <= size_of::<u128>()) };
    let mut out = module_lattice::EncodedPolynomial::<D>::default();
    let mut start = 0;
    let mut offset = 0;
    while start < 256 {
        let mut word = 0u128;
        for j in 0..values {
            word |= u128::from(p.0[start + j].0) << (D::USIZE * j);
        }
        out[offset..offset + bytes].copy_from_slice(&word.to_le_bytes()[..bytes]);
        start += values;
        offset += bytes;
    }
    out
}

/// Algorithm 18 SimpleBitUnpack, with the same byte-aligned groups as `pack_poly`.
#[inline]
fn unpack_poly<D: EncodingSize>(enc: &module_lattice::EncodedPolynomial<D>) -> Polynomial {
    let values = D::ValueStep::USIZE;
    let bytes = D::ByteStep::USIZE;
    const { assert!(D::ByteStep::USIZE <= size_of::<u128>()) };
    let mask = 1u128.unbounded_shl(D::U32).wrapping_sub(1);
    let mut out = Polynomial::default();
    let mut start = 0;
    let mut offset = 0;
    while start < 256 {
        let mut group = [0u8; 16];
        group[..bytes].copy_from_slice(&enc[offset..offset + bytes]);
        let word = u128::from_le_bytes(group);
        for j in 0..values {
            let val = Truncate::truncate((word >> (D::USIZE * j)) & mask);
            out.0[start + j] = Elem::new(if D::USIZE == 12 {
                BaseField::small_reduce(val)
            } else {
                val
            });
        }
        start += values;
        offset += bytes;
    }
    out
}

/// `BitPack` represents range-encoding logic
pub(crate) trait BitPack<A, B>: Sized {
    type PackedSize: ArraySize;
    fn pack(&self) -> Array<u8, Self::PackedSize>;
    fn unpack(enc: &Array<u8, Self::PackedSize>) -> Self;
    fn try_unpack(enc: &Array<u8, Self::PackedSize>) -> Option<Self>;
}

// Coefficient encodings that do not fill their bit range need a separate bound check.
fn unpack_bounded<A, B>(enc: &RangeEncodedPolynomial<A, B>, bound: u32, b: u32) -> Polynomial
where
    (A, B): RangeEncodingSize,
{
    let mut decoded: Polynomial = unpack_poly::<RangeEncodingBits<A, B>>(enc);

    let out_of_range = decoded
        .0
        .iter()
        .fold(0, |acc, z| acc | bound.wrapping_sub(z.0));
    assert!(out_of_range >> 31 == 0);
    sub_from(b, &mut decoded);
    decoded
}

impl<A, B> BitPack<A, B> for Polynomial
where
    (A, B): RangeEncodingSize,
{
    type PackedSize = RangeEncodedPolynomialSize<A, B>;

    // Algorithm 17 BitPack
    fn pack(&self) -> RangeEncodedPolynomial<A, B> {
        let a = Elem::new(RangeMin::<A, B>::U32);
        let b = Elem::new(RangeMax::<A, B>::U32);

        // A coefficient is out of range if it is above `b` and below `-a`, where both
        // differences are negative.
        let lower = (-a).0;
        let out_of_range = self.0.iter().fold(0, |acc, w| {
            acc | (b.0.wrapping_sub(w.0) & w.0.wrapping_sub(lower))
        });
        assert!(out_of_range >> 31 == 0);
        let mut to_encode = self.clone();
        sub_from(b.0, &mut to_encode);
        pack_poly::<RangeEncodingBits<A, B>>(&to_encode)
    }

    // Algorithm 17 BitUnPack
    fn unpack(enc: &RangeEncodedPolynomial<A, B>) -> Self {
        let a = Elem::new(RangeMin::<A, B>::U32);
        let b = Elem::new(RangeMax::<A, B>::U32);
        let bits = RangeEncodingBits::<A, B>::USIZE;

        // `z` is 18 or 20 bits wide and fills its range, so no value is out of it. Four
        // coefficients then come from nine or ten bytes with 64-bit shifts, where the generic
        // decoder shifts a 128-bit word once per coefficient.
        if (bits == 18 || bits == 20) && (a + b).0 == (1 << bits) - 1 {
            let mut decoded = Self::default();
            unpack_z_coeffs(enc, bits, b.0, decoded.0.as_mut());
            return decoded;
        }

        unpack_bounded::<A, B>(enc, (a + b).0, b.0)
    }

    fn try_unpack(enc: &RangeEncodedPolynomial<A, B>) -> Option<Self> {
        let a = Elem::new(RangeMin::<A, B>::U32);
        let b = Elem::new(RangeMax::<A, B>::U32);
        let mut decoded: Self = unpack_poly::<RangeEncodingBits<A, B>>(enc);
        let bound = (a + b).0;
        let out_of_range = decoded
            .0
            .iter()
            .fold(0, |acc, z| acc | bound.wrapping_sub(z.0));
        if out_of_range >> 31 != 0 {
            return None;
        }
        sub_from(b.0, &mut decoded);
        Some(decoded)
    }
}

impl<K, A, B> BitPack<A, B> for Vector<K>
where
    K: ArraySize,
    (A, B): RangeEncodingSize,
    RangeEncodingBits<A, B>: VectorEncodingSize<K>,
{
    type PackedSize = RangeEncodedVectorSize<A, B, K>;

    fn pack(&self) -> RangeEncodedVector<A, B, K> {
        let polys = self.0.iter().map(|x| BitPack::<A, B>::pack(x)).collect();
        RangeEncodingBits::<A, B>::flatten(polys)
    }

    fn unpack(enc: &RangeEncodedVector<A, B, K>) -> Self {
        let width = RangeEncodedPolynomialSize::<A, B>::USIZE;
        let mut polys = Array::<Polynomial, K>::default();
        for i in 0..K::USIZE {
            let start = i * width;
            let bytes = &enc[start..start + width];
            let poly =
                <&RangeEncodedPolynomial<A, B>>::try_from(bytes).expect("fixed polynomial width");
            polys[i] = <Polynomial as BitPack<A, B>>::unpack(poly);
        }
        Self(polys)
    }

    fn try_unpack(enc: &RangeEncodedVector<A, B, K>) -> Option<Self> {
        let unfold = RangeEncodingBits::<A, B>::unflatten(enc);
        let mut polys = Array::<Polynomial, K>::default();
        for (dst, src) in polys.iter_mut().zip(unfold) {
            *dst = <Polynomial as BitPack<A, B>>::try_unpack(src)?;
        }
        Some(Self(polys))
    }
}

#[cfg(test)]
#[allow(clippy::integer_division_remainder_used, reason = "tests")]
pub(crate) mod tests {
    use super::*;
    use crate::algebra::*;
    use core::ops::Rem;
    use getrandom::{
        SysRng,
        rand_core::{Rng, UnwrapErr},
    };
    use hybrid_array::typenum::{
        U1, U2, U3, U4, U6, U7, U8, U9, U10, U13, U17, U19,
        marker_traits::Zero,
        operator_aliases::{Diff, Mod, Shleft},
    };
    use module_lattice::{Encode, EncodedPolynomial, Field};

    // A helper trait to construct larger arrays by repeating smaller ones
    trait Repeat<T: Clone, D: ArraySize> {
        fn repeat(&self) -> Array<T, D>;
    }

    impl<T, N, D> Repeat<T, D> for Array<T, N>
    where
        N: ArraySize,
        T: Clone,
        D: ArraySize + Rem<N>,
        Mod<D, N>: Zero,
    {
        fn repeat(&self) -> Array<T, D> {
            Array::from_fn(|i| self[i % N::USIZE].clone())
        }
    }

    fn simple_bit_pack_test<D>(b: u32, decoded: &Polynomial, encoded: &EncodedPolynomial<D>)
    where
        D: EncodingSize,
    {
        // Test known answer
        let actual_encoded = pack_poly::<D>(decoded);
        assert_eq!(actual_encoded, *encoded);

        let actual_decoded: Polynomial = Encode::<D>::decode(encoded);
        assert_eq!(unpack_poly::<D>(encoded), actual_decoded);
        assert_eq!(actual_decoded, *decoded);

        // Test random decode/encode and encode/decode round trips
        let mut rng = UnwrapErr(SysRng);
        let decoded = Polynomial::new(Array::from_fn(|_| {
            let x = rng.next_u32();
            Elem::new(x % (b + 1))
        }));

        let actual_encoded = pack_poly::<D>(&decoded);
        let actual_decoded: Polynomial = Encode::<D>::decode(&actual_encoded);
        assert_eq!(unpack_poly::<D>(&actual_encoded), actual_decoded);
        assert_eq!(actual_decoded, decoded);

        let actual_reencoded = Encode::<D>::encode(&actual_decoded);
        assert_eq!(actual_reencoded, actual_encoded);
    }

    #[test]
    fn encode_w1_matches_simple_bit_pack() {
        for offset in 0..64 {
            let values = |mask| {
                Polynomial::new(Array::from_fn(|i| {
                    let j = u32::try_from(i).expect("coefficient index");
                    Elem::new((j * 13 + offset) & mask)
                }))
            };
            let mut out = [0u8; 192];
            let p = values(15);
            encode_w1_poly(p.0.as_ref(), &mut out[..128]);
            assert_eq!(&out[..128], pack_poly::<U4>(&p).as_slice());
            let p = values(63);
            encode_w1_poly(p.0.as_ref(), &mut out);
            assert_eq!(out.as_slice(), pack_poly::<U6>(&p).as_slice());
        }
    }

    #[test]
    fn simple_bit_pack() {
        // Use a standard test pattern across all the cases
        let decoded = Polynomial::new(
            Array::<_, U8>([
                Elem::new(0),
                Elem::new(1),
                Elem::new(2),
                Elem::new(3),
                Elem::new(4),
                Elem::new(5),
                Elem::new(6),
                Elem::new(7),
            ])
            .repeat(),
        );

        // 10 bits
        // <-> b = 2^{bitlen(q-1) - d} - 1 = 2^10 - 1
        let b = (1 << 10) - 1;
        let encoded: EncodedPolynomial<U10> =
            Array::<_, U10>([0x00, 0x04, 0x20, 0xc0, 0x00, 0x04, 0x14, 0x60, 0xc0, 0x01]).repeat();
        simple_bit_pack_test::<U10>(b, &decoded, &encoded);

        // 8 bits
        // gamma2 = (q - 1) / 88
        // b = (q - 1) / (2 gamma2) - 1 = 175 = 2^8 - 81
        let b = (1 << 8) - 81;
        let encoded: EncodedPolynomial<U8> =
            Array::<_, U8>([0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]).repeat();
        simple_bit_pack_test::<U8>(b, &decoded, &encoded);

        // 6 bits
        // gamma2 = (q - 1) / 32
        // b = (q - 1) / (2 gamma2) - 1 = 63 = 2^6 - 1
        let b = (1 << 6) - 1;
        let encoded: EncodedPolynomial<U6> =
            Array::<_, U6>([0x40, 0x20, 0x0c, 0x44, 0x61, 0x1c]).repeat();
        simple_bit_pack_test::<U6>(b, &decoded, &encoded);
    }

    fn bit_pack_test<A, B>(decoded: &Polynomial, encoded: &RangeEncodedPolynomial<A, B>)
    where
        A: Unsigned,
        B: Unsigned,
        (A, B): RangeEncodingSize,
    {
        let a = Elem::new(A::U32);
        let b = Elem::new(B::U32);

        // Test known answer
        let actual_encoded = BitPack::<A, B>::pack(decoded);
        assert_eq!(actual_encoded, *encoded);

        let actual_decoded: Polynomial = BitPack::<A, B>::unpack(encoded);
        assert_eq!(actual_decoded, *decoded);

        // Test random decode/encode and encode/decode round trips
        let mut rng = UnwrapErr(SysRng);
        let decoded = Polynomial::new(Array::from_fn(|_| {
            let mut x = rng.next_u32();
            x %= a.0 + b.0;
            b - Elem::new(x)
        }));

        let actual_encoded = BitPack::<A, B>::pack(&decoded);
        let shifted = Polynomial::new(Array::from_fn(|i| b - decoded.0[i]));
        assert_eq!(
            actual_encoded,
            Encode::<RangeEncodingBits<A, B>>::encode(&shifted)
        );
        let actual_decoded: Polynomial = BitPack::<A, B>::unpack(&actual_encoded);
        assert_eq!(actual_decoded, decoded);

        let actual_reencoded = BitPack::<A, B>::pack(&decoded);
        assert_eq!(actual_reencoded, actual_encoded);
    }

    /// The `z` decoder against the generic decoder, which it bypasses, on arbitrary bytes.
    fn unpack_z_test<A, B>()
    where
        A: Unsigned,
        B: Unsigned,
        (A, B): RangeEncodingSize,
    {
        let b = Elem::new(B::U32);
        let mut rng = UnwrapErr(SysRng);
        for fill in [None, Some(0x00), Some(0xff)] {
            let mut encoded = RangeEncodedPolynomial::<A, B>::default();
            match fill {
                Some(byte) => encoded.fill(byte),
                None => rng.fill_bytes(&mut encoded),
            }

            let mut expected: Polynomial = Encode::<RangeEncodingBits<A, B>>::decode(&encoded);
            assert_eq!(unpack_poly::<RangeEncodingBits<A, B>>(&encoded), expected);
            for z in &mut expected.0 {
                *z = b - *z;
            }
            let actual: Polynomial = BitPack::<A, B>::unpack(&encoded);
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn unpack_z_matches_the_generic_decoder() {
        unpack_z_test::<Diff<Shleft<U1, U17>, U1>, Shleft<U1, U17>>();
        unpack_z_test::<Diff<Shleft<U1, U19>, U1>, Shleft<U1, U19>>();
    }

    fn polynomial_with(x: u32) -> Polynomial {
        Polynomial::new(Array::from_fn(|i| Elem::new(if i == 200 { x } else { 0 })))
    }

    #[test]
    fn bit_pack_accepts_the_ends_of_the_range() {
        for x in [2, BaseField::Q - 2] {
            let p = polynomial_with(x);
            let packed = BitPack::<U2, U2>::pack(&p);
            let unpacked: Polynomial = BitPack::<U2, U2>::unpack(&packed);
            assert_eq!(unpacked, p);
        }
    }

    #[test]
    #[should_panic]
    fn bit_pack_rejects_a_coefficient_above_the_range() {
        let _ = BitPack::<U2, U2>::pack(&polynomial_with(3));
    }

    #[test]
    #[should_panic]
    fn bit_pack_rejects_a_coefficient_below_the_range() {
        let _ = BitPack::<U2, U2>::pack(&polynomial_with(BaseField::Q - 3));
    }

    #[test]
    #[should_panic]
    fn bit_unpack_rejects_an_encoding_above_the_range() {
        let mut encoded = RangeEncodedPolynomial::<U2, U2>::default();
        encoded[75] = 0b101;
        let _: Polynomial = BitPack::<U2, U2>::unpack(&encoded);
    }

    #[test]
    fn bit_pack() {
        type D = U13;
        type Pow2D = Shleft<U1, D>;
        type Pow2DMin = Diff<Pow2D, U1>;

        type Gamma1Lo = Shleft<U1, U17>;
        type Gamma1LoMin = Diff<Gamma1Lo, U1>;

        type Gamma1Hi = Shleft<U1, U19>;
        type Gamma1HiMin = Diff<Gamma1Hi, U1>;

        // Use a standard test pattern across all the cases
        // (We can't use -2 because the eta=2 case doesn't actually cover -2)
        let decoded = Polynomial::new(
            Array::<_, U4>([
                Elem::new(BaseField::Q - 1),
                Elem::new(0),
                Elem::new(1),
                Elem::new(2),
            ])
            .repeat(),
        );

        // BitPack(_, eta, eta), eta = 2, 4
        let encoded: RangeEncodedPolynomial<U2, U2> = Array::<_, U3>([0x53, 0x30, 0x05]).repeat();
        bit_pack_test::<U2, U2>(&decoded, &encoded);

        let encoded: RangeEncodedPolynomial<U4, U4> = Array::<_, U2>([0x45, 0x23]).repeat();
        bit_pack_test::<U4, U4>(&decoded, &encoded);

        // BitPack(_, 2^d - 1, 2^d), d = 13
        let encoded: RangeEncodedPolynomial<Pow2DMin, Pow2D> =
            Array::<_, U7>([0x01, 0x20, 0x00, 0xf8, 0xff, 0xf9, 0x7f]).repeat();
        bit_pack_test::<Pow2DMin, Pow2D>(&decoded, &encoded);

        // BitPack(_, gamma1 - 1, gamma1), gamma1 = 2^17, 2^19
        let encoded: RangeEncodedPolynomial<Gamma1LoMin, Gamma1Lo> =
            Array::<_, U9>([0x01, 0x00, 0x02, 0x00, 0xf8, 0xff, 0x9f, 0xff, 0x7f]).repeat();
        bit_pack_test::<Gamma1LoMin, Gamma1Lo>(&decoded, &encoded);

        let encoded: RangeEncodedPolynomial<Gamma1HiMin, Gamma1Hi> =
            Array::<_, U10>([0x00, 0x00, 0xf8, 0xff, 0x7f, 0xfe, 0xff, 0xd7, 0xff, 0x7f]).repeat();
        bit_pack_test::<Gamma1Hi, Gamma1HiMin>(&decoded, &encoded);
    }
}
