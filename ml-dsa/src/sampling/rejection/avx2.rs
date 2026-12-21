//! Algorithm 14 `CoeffFromThreeBytes` over a SHAKE128 buffer with AVX2 intrinsics.
//!
//! Eight candidates are compared with `q` at once and the accepted ones are moved to the front
//! of the vector through a table, as the reference AVX2 implementation does.

use super::{BaseField, Elem};
use crate::param::Eta;
use core::arch::x86_64::{
    _mm_cvtsi32_si128, _mm_loadl_epi64, _mm256_add_epi32, _mm256_and_si256, _mm256_castsi256_ps,
    _mm256_cmpgt_epi32, _mm256_cvtepu8_epi32, _mm256_loadu_si256, _mm256_movemask_ps,
    _mm256_mullo_epi32, _mm256_permute4x64_epi64, _mm256_permutevar8x32_epi32, _mm256_set1_epi32,
    _mm256_setr_epi32, _mm256_setr_epi8, _mm256_shuffle_epi8, _mm256_srai_epi32, _mm256_srli_epi32,
    _mm256_srlv_epi32, _mm256_storeu_si256, _mm256_sub_epi32, _mm256_zextsi128_si256,
};
use module_lattice::Field;

/// For each set of accepted lanes, their indices in ascending order.
const COMPACT: [[u8; 8]; 256] = {
    let mut table = [[0; 8]; 256];
    let mut mask = 0;
    while mask < 256 {
        let (mut lane, mut n) = (0, 0);
        while lane < 8 {
            if mask >> lane & 1 == 1 {
                table[mask][n] = lane;
                n += 1;
            }
            lane += 1;
        }
        mask += 1;
    }
    table
};

/// Appends the accepted candidates of `bytes` eight at a time to `coeffs[n..]` while at least
/// eight coefficient slots and 32 readable bytes remain. Returns `(new_n, bytes_consumed)`.
///
/// May write rejected candidates into `coeffs[new_n..new_n + 8]`.
#[target_feature(enable = "avx2,popcnt")]
#[allow(unsafe_code, reason = "SIMD loads and stores")]
#[allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "an eight-bit mask and its bit count"
)]
pub(super) fn rej_ntt_coeffs(
    coeffs: &mut [Elem; 256],
    mut n: usize,
    bytes: &[u8],
) -> (usize, usize) {
    const {
        assert!(size_of::<Elem>() == size_of::<u32>());
        assert!(align_of::<Elem>() == align_of::<u32>());
    }

    // Three bytes to each 32-bit lane, once the middle eight bytes are in both halves.
    let spread = _mm256_setr_epi8(
        0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1, //
        4, 5, 6, -1, 7, 8, 9, -1, 10, 11, 12, -1, 13, 14, 15, -1,
    );
    let low_23_bits = _mm256_set1_epi32(0x7f_ffff);
    let q = _mm256_set1_epi32(BaseField::Q.cast_signed());

    let mut offset = 0;
    while n + 8 <= coeffs.len() && offset + 32 <= bytes.len() {
        // SAFETY: the loop condition keeps all 32 loaded bytes inside `bytes`.
        let raw = unsafe { _mm256_loadu_si256(bytes.as_ptr().add(offset).cast()) };
        let raw = _mm256_permute4x64_epi64(raw, 0b10_01_01_00);
        let z = _mm256_and_si256(_mm256_shuffle_epi8(raw, spread), low_23_bits);
        let below_q = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(q, z)));
        let below_q = usize::from(below_q as u8);

        if below_q == 0xff {
            // SAFETY: `n + 8 <= 256` and `Elem` has the same size and alignment as `u32`.
            unsafe { _mm256_storeu_si256(coeffs.as_mut_ptr().add(n).cast(), z) };
            n += 8;
        } else {
            // SAFETY: a table entry is eight bytes.
            let order = unsafe { _mm_loadl_epi64(COMPACT[below_q].as_ptr().cast()) };
            let front = _mm256_permutevar8x32_epi32(z, _mm256_cvtepu8_epi32(order));
            // SAFETY: `n + 8 <= 256` and `Elem` has the same size and alignment as `u32`.
            unsafe { _mm256_storeu_si256(coeffs.as_mut_ptr().add(n).cast(), front) };
            n += below_q.count_ones() as usize;
        }
        offset += 24;
    }

    (n, offset)
}

/// Processes a full 168-byte SHAKE128 block stored in a 176-byte buffer (with 8 trailing readable
/// bytes) using 7 full 24-byte AVX2 chunks, with zero scalar tail.
#[target_feature(enable = "avx2,popcnt")]
#[allow(unsafe_code, reason = "SIMD loads and stores")]
#[allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "an eight-bit mask and its bit count"
)]
pub(super) fn rej_ntt_block_168(coeffs: &mut [Elem; 256], mut n: usize, buf: &[u8; 176]) -> usize {
    const {
        assert!(size_of::<Elem>() == size_of::<u32>());
        assert!(align_of::<Elem>() == align_of::<u32>());
    }

    let spread = _mm256_setr_epi8(
        0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1, //
        4, 5, 6, -1, 7, 8, 9, -1, 10, 11, 12, -1, 13, 14, 15, -1,
    );
    let low_23_bits = _mm256_set1_epi32(0x7f_ffff);
    let q = _mm256_set1_epi32(BaseField::Q.cast_signed());

    let mut offset = 0;
    while n + 8 <= coeffs.len() && offset < 168 {
        // SAFETY: `offset <= 144`, so `offset + 32 <= 176 == buf.len()`.
        let raw = unsafe { _mm256_loadu_si256(buf.as_ptr().add(offset).cast()) };
        let raw = _mm256_permute4x64_epi64(raw, 0b10_01_01_00);
        let z = _mm256_and_si256(_mm256_shuffle_epi8(raw, spread), low_23_bits);
        let below_q = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpgt_epi32(q, z)));
        let below_q = usize::from(below_q as u8);

        if below_q == 0xff {
            // SAFETY: `n + 8 <= 256` and `Elem` has the same size and alignment as `u32`.
            unsafe { _mm256_storeu_si256(coeffs.as_mut_ptr().add(n).cast(), z) };
            n += 8;
        } else {
            // SAFETY: a table entry is eight bytes.
            let order = unsafe { _mm_loadl_epi64(COMPACT[below_q].as_ptr().cast()) };
            let front = _mm256_permutevar8x32_epi32(z, _mm256_cvtepu8_epi32(order));
            // SAFETY: `n + 8 <= 256` and `Elem` has the same size and alignment as `u32`.
            unsafe { _mm256_storeu_si256(coeffs.as_mut_ptr().add(n).cast(), front) };
            n += below_q.count_ones() as usize;
        }
        offset += 24;
    }

    let mut chunks = buf[offset..168].as_chunks::<3>().0.iter();
    while n < coeffs.len() {
        let Some(&chunk) = chunks.next() else {
            return n;
        };
        let z = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], 0]) & 0x7f_ffff;
        coeffs[n] = Elem::new(z);
        n += usize::from(z < BaseField::Q);
    }

    n
}

/// Appends accepted bounded secret coefficients (Algorithm 15 / 31) eight half-bytes (4 bytes)
/// at a time to `coeffs[n..]` while at least eight coefficient slots and four input bytes remain.
/// Returns `(new_n, bytes_consumed)`.
///
/// The input is secret: the only data-dependent memory access is `COMPACT[mask]`, which depends
/// solely on which half-bytes are rejected (matching the scalar rejection loop).
#[target_feature(enable = "avx2,popcnt")]
#[allow(unsafe_code, reason = "SIMD loads and stores")]
#[allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "an eight-bit mask and its bit count"
)]
pub(super) fn rej_bounded_coeffs(
    coeffs: &mut [Elem; 256],
    mut n: usize,
    bytes: &[u8],
    eta: Eta,
) -> (usize, usize) {
    const {
        assert!(size_of::<Elem>() == size_of::<u32>());
        assert!(align_of::<Elem>() == align_of::<u32>());
    }

    // Duplicate each of the 4 bytes into two consecutive 32-bit lanes, then shift odd lanes by 4.
    let dup_bytes = _mm256_setr_epi8(
        0, -1, -1, -1, 0, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, //
        2, -1, -1, -1, 2, -1, -1, -1, 3, -1, -1, -1, 3, -1, -1, -1,
    );
    let nibble_shifts = _mm256_setr_epi32(0, 4, 0, 4, 0, 4, 0, 4);
    let mask_0f = _mm256_set1_epi32(0x0f);
    let q_vec = _mm256_set1_epi32(BaseField::Q.cast_signed());

    let mut offset = 0;
    match eta {
        Eta::Two => {
            let bound = _mm256_set1_epi32(15);
            let c205 = _mm256_set1_epi32(205);
            let c5 = _mm256_set1_epi32(5);
            let c2 = _mm256_set1_epi32(2);

            while n + 8 <= coeffs.len() && offset + 4 <= bytes.len() {
                let word = i32::from_le_bytes([
                    bytes[offset],
                    bytes[offset + 1],
                    bytes[offset + 2],
                    bytes[offset + 3],
                ]);
                let raw = _mm256_permute4x64_epi64(_mm256_zextsi128_si256(_mm_cvtsi32_si128(word)), 0);
                let b = _mm256_and_si256(
                    _mm256_srlv_epi32(_mm256_shuffle_epi8(raw, dup_bytes), nibble_shifts),
                    mask_0f,
                );
                let accepted = _mm256_cmpgt_epi32(bound, b);
                let mask = usize::from(_mm256_movemask_ps(_mm256_castsi256_ps(accepted)) as u8);

                // b_mod_5 = b - ((205 * b) >> 10) * 5; coeff = (2 - b_mod_5) mod Q.
                let quot = _mm256_srli_epi32::<10>(_mm256_mullo_epi32(b, c205));
                let b_mod_5 = _mm256_sub_epi32(b, _mm256_mullo_epi32(quot, c5));
                let diff = _mm256_sub_epi32(c2, b_mod_5);
                let val = _mm256_add_epi32(diff, _mm256_and_si256(_mm256_srai_epi32::<31>(diff), q_vec));

                // SAFETY: a table entry is eight bytes.
                let order = unsafe { _mm_loadl_epi64(COMPACT[mask].as_ptr().cast()) };
                let front = _mm256_permutevar8x32_epi32(val, _mm256_cvtepu8_epi32(order));
                // SAFETY: `n + 8 <= 256` and `Elem` has the same size and alignment as `u32`.
                unsafe { _mm256_storeu_si256(coeffs.as_mut_ptr().add(n).cast(), front) };

                n += mask.count_ones() as usize;
                offset += 4;
            }
        }
        Eta::Four => {
            let bound = _mm256_set1_epi32(9);
            let c4 = _mm256_set1_epi32(4);

            while n + 8 <= coeffs.len() && offset + 4 <= bytes.len() {
                let word = i32::from_le_bytes([
                    bytes[offset],
                    bytes[offset + 1],
                    bytes[offset + 2],
                    bytes[offset + 3],
                ]);
                let raw = _mm256_permute4x64_epi64(_mm256_zextsi128_si256(_mm_cvtsi32_si128(word)), 0);
                let b = _mm256_and_si256(
                    _mm256_srlv_epi32(_mm256_shuffle_epi8(raw, dup_bytes), nibble_shifts),
                    mask_0f,
                );
                let accepted = _mm256_cmpgt_epi32(bound, b);
                let mask = usize::from(_mm256_movemask_ps(_mm256_castsi256_ps(accepted)) as u8);

                // coeff = (4 - b) mod Q.
                let diff = _mm256_sub_epi32(c4, b);
                let val = _mm256_add_epi32(diff, _mm256_and_si256(_mm256_srai_epi32::<31>(diff), q_vec));

                // SAFETY: a table entry is eight bytes.
                let order = unsafe { _mm_loadl_epi64(COMPACT[mask].as_ptr().cast()) };
                let front = _mm256_permutevar8x32_epi32(val, _mm256_cvtepu8_epi32(order));
                // SAFETY: `n + 8 <= 256` and `Elem` has the same size and alignment as `u32`.
                unsafe { _mm256_storeu_si256(coeffs.as_mut_ptr().add(n).cast(), front) };

                n += mask.count_ones() as usize;
                offset += 4;
            }
        }
    }

    (n, offset)
}
