#![no_std]
#![cfg(target_arch = "x86_64")]

use core::arch::x86_64::{
    __m512i, _mm512_add_epi32, _mm512_add_epi64, _mm512_and_si512, _mm512_cmpeq_epi32_mask,
    _mm512_cmplt_epi32_mask, _mm512_cmplt_epu32_mask, _mm512_mask_add_epi32,
    _mm512_mask_blend_epi32, _mm512_mask_mov_epi32, _mm512_mul_epi32, _mm512_mullo_epi32,
    _mm512_set1_epi32, _mm512_setzero_si512, _mm512_srli_epi32, _mm512_srli_epi64,
    _mm512_sub_epi32, _mm512_sub_epi64,
};

const Q: i32 = 8_380_417;

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_canonical_centered(a: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_canonical_centered(a)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_canonical(a: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_canonical(a)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_reduce(a: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_reduce(a)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_pack_montgomery_halves(even_diff: __m512i, odd_diff: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_pack_montgomery_halves(even_diff, odd_diff)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_montgomery_reduce(even: __m512i, odd: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_montgomery_reduce(even, odd)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_mul_splat(x: __m512i, z: i32, z_bar: i32) -> __m512i {
    ml_dsa::proof_harness::avx512_mul_splat(x, z, z_bar)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_butterfly_splat(a: __m512i, b: __m512i, z: i32, z_bar: i32) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_butterfly_splat(a, b, z, z_bar)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_inv_butterfly_splat(a: __m512i, b: __m512i, z: i32, z_bar: i32) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_inv_butterfly_splat(a, b, z, z_bar)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_fwd_short_pair(
    a: __m512i, b: __m512i,
    z4: __m512i, z4q: __m512i, z5: __m512i, z5q: __m512i,
    z6: __m512i, z6q: __m512i, z7: __m512i, z7q: __m512i,
) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_fwd_short_pair_with(a, b, z4, z4q, z5, z5q, z6, z6q, z7, z7q)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_inv_short_pair(
    a: __m512i, b: __m512i,
    z4: __m512i, z4q: __m512i, z5: __m512i, z5q: __m512i,
    z6: __m512i, z6q: __m512i, z7: __m512i, z7q: __m512i,
) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_inv_short_pair_with(a, b, z4, z4q, z5, z5q, z6, z6q, z7, z7q)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_ntt_256(
    v: [__m512i; 16],
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
) -> [__m512i; 16] {
    ml_dsa::proof_harness::avx512_ntt_256_regs(v, z_long, zb_long, z4, z4q, z5, z5q, z6, z6q, z7, z7q)
}

/// Non-reducing forward AVX-512F 256-coeff NTT matching live `ntt_raw_ptr::<false>`
/// (Pass 1 layers 0..1 + Pass 2 layers 2..7, omitting final `canonical(reduce(_))`).
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments)]
pub fn ml_dsa_avx512_ntt_256_unreduced(
    mut v: [__m512i; 16],
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
) -> [__m512i; 16] {
    let (z0, z0b) = (z_long[1], zb_long[1]);
    let (z1_0, z1_0b) = (z_long[2], zb_long[2]);
    let (z1_1, z1_1b) = (z_long[3], zb_long[3]);
    for i in 0..4 {
        let (v0, v2) = ml_dsa::proof_harness::avx512_butterfly_splat(v[i], v[i + 8], z0, z0b);
        let (v1, v3) = ml_dsa::proof_harness::avx512_butterfly_splat(v[i + 4], v[i + 12], z0, z0b);
        let (v0, v1) = ml_dsa::proof_harness::avx512_butterfly_splat(v0, v1, z1_0, z1_0b);
        let (v2, v3) = ml_dsa::proof_harness::avx512_butterfly_splat(v2, v3, z1_1, z1_1b);
        v[i] = v0;
        v[i + 4] = v1;
        v[i + 8] = v2;
        v[i + 12] = v3;
    }
    for q in 0..4 {
        let base = 4 * q;
        let (a0, a1, a2, a3) = (v[base], v[base + 1], v[base + 2], v[base + 3]);
        let (z2, z2b) = (z_long[4 + q], zb_long[4 + q]);
        let (a0, a2) = ml_dsa::proof_harness::avx512_butterfly_splat(a0, a2, z2, z2b);
        let (a1, a3) = ml_dsa::proof_harness::avx512_butterfly_splat(a1, a3, z2, z2b);

        let k0 = 2 * q;
        let (a0, a1) = ml_dsa::proof_harness::avx512_butterfly_splat(a0, a1, z_long[8 + k0], zb_long[8 + k0]);
        let (a0, a1) = ml_dsa::proof_harness::avx512_fwd_short_pair_with(
            a0, a1, z4[k0], z4q[k0], z5[k0], z5q[k0], z6[k0], z6q[k0], z7[k0], z7q[k0],
        );

        let k1 = 2 * q + 1;
        let (a2, a3) = ml_dsa::proof_harness::avx512_butterfly_splat(a2, a3, z_long[8 + k1], zb_long[8 + k1]);
        let (a2, a3) = ml_dsa::proof_harness::avx512_fwd_short_pair_with(
            a2, a3, z4[k1], z4q[k1], z5[k1], z5q[k1], z6[k1], z6q[k1], z7[k1], z7q[k1],
        );

        v[base] = a0;
        v[base + 1] = a1;
        v[base + 2] = a2;
        v[base + 3] = a3;
    }
    v
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_ntt_inverse_256(
    v: [__m512i; 16],
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
    last: i32, last_b: i32, scale: i32, scale_b: i32,
) -> [__m512i; 16] {
    ml_dsa::proof_harness::avx512_ntt_inverse_256_regs(
        v, z_long, zb_long, z4, z4q, z5, z5q, z6, z6q, z7, z7q, last, last_b, scale, scale_b,
    )
}

/// 16-lane dot-product minus `c * d` with 64-bit signed accumulation and live
/// `ml_dsa::proof_harness::avx512_montgomery_reduce`, matching `dot_minus_montgomery16_fixed`.
#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_dot_minus_montgomery16(
    a: &[__m512i],
    b: &[__m512i],
    c: __m512i,
    d: __m512i,
) -> __m512i {
    let mut even = _mm512_setzero_si512();
    let mut odd = _mm512_setzero_si512();
    let mut j = 0;
    while j < a.len() {
        let va = a[j];
        let vb = b[j];
        even = _mm512_add_epi64(even, _mm512_mul_epi32(va, vb));
        odd = _mm512_add_epi64(
            odd,
            _mm512_mul_epi32(_mm512_srli_epi64::<32>(va), _mm512_srli_epi64::<32>(vb)),
        );
        j += 1;
    }
    even = _mm512_sub_epi64(even, _mm512_mul_epi32(c, d));
    odd = _mm512_sub_epi64(
        odd,
        _mm512_mul_epi32(_mm512_srli_epi64::<32>(c), _mm512_srli_epi64::<32>(d)),
    );
    ml_dsa::proof_harness::avx512_montgomery_reduce(even, odd)
}

#[target_feature(enable = "avx512f")]
fn dot_minus_montgomery16_col(
    a: &[[__m512i; 16]],
    b: &[[__m512i; 16]],
    c: &[__m512i; 16],
    d: &[__m512i; 16],
    col: usize,
) -> __m512i {
    let mut even = _mm512_setzero_si512();
    let mut odd = _mm512_setzero_si512();
    let mut j = 0;
    while j < a.len() {
        let va = a[j][col];
        let vb = b[j][col];
        even = _mm512_add_epi64(even, _mm512_mul_epi32(va, vb));
        odd = _mm512_add_epi64(
            odd,
            _mm512_mul_epi32(_mm512_srli_epi64::<32>(va), _mm512_srli_epi64::<32>(vb)),
        );
        j += 1;
    }
    let vc = c[col];
    let vd = d[col];
    even = _mm512_sub_epi64(even, _mm512_mul_epi32(vc, vd));
    odd = _mm512_sub_epi64(
        odd,
        _mm512_mul_epi32(_mm512_srli_epi64::<32>(vc), _mm512_srli_epi64::<32>(vd)),
    );
    ml_dsa::proof_harness::avx512_montgomery_reduce(even, odd)
}

/// 16-lane AVX-512F `HighBits` + `UseHint` matching `use_hint_encode_w1_16` lines 932–993
/// for both ML-DSA-44 (`is_44 = true`, `2*gamma2 = 190_464`) and ML-DSA-65/87 (`is_44 = false`,
/// `2*gamma2 = 523_776`), including the `hint_mask == 0` fast path.
#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_use_hint_16(x: __m512i, hint_mask: u16, is_44: bool) -> __m512i {
    let two_gamma2: i32 = if is_44 { 190_464 } else { 523_776 };
    let gamma2: i32 = if is_44 { 95_232 } else { 261_888 };

    let a1 = _mm512_srli_epi32::<7>(_mm512_add_epi32(x, _mm512_set1_epi32(127)));
    let r1 = if is_44 {
        let t = _mm512_srli_epi32::<24>(_mm512_add_epi32(
            _mm512_mullo_epi32(a1, _mm512_set1_epi32(11_275)),
            _mm512_set1_epi32(1 << 23),
        ));
        let wrap = _mm512_cmplt_epu32_mask(_mm512_set1_epi32(43), t);
        _mm512_mask_mov_epi32(t, wrap, _mm512_setzero_si512())
    } else {
        let t = _mm512_srli_epi32::<22>(_mm512_add_epi32(
            _mm512_mullo_epi32(a1, _mm512_set1_epi32(1025)),
            _mm512_set1_epi32(1 << 21),
        ));
        _mm512_and_si512(t, _mm512_set1_epi32(15))
    };

    if hint_mask == 0 {
        r1
    } else {
        let r0_raw = _mm512_sub_epi32(x, _mm512_mullo_epi32(r1, _mm512_set1_epi32(two_gamma2)));
        let neg_mask = _mm512_cmplt_epi32_mask(r0_raw, _mm512_setzero_si512());
        let r0 = _mm512_mask_add_epi32(r0_raw, neg_mask, r0_raw, _mm512_set1_epi32(Q));
        let up_mask = _mm512_cmplt_epu32_mask(
            _mm512_sub_epi32(r0, _mm512_set1_epi32(1)),
            _mm512_set1_epi32(gamma2),
        );
        if is_44 {
            let r1_up_raw = _mm512_add_epi32(r1, _mm512_set1_epi32(1));
            let r1_up = _mm512_mask_mov_epi32(
                r1_up_raw,
                _mm512_cmpeq_epi32_mask(r1_up_raw, _mm512_set1_epi32(44)),
                _mm512_setzero_si512(),
            );
            let r1_dn = _mm512_mask_mov_epi32(
                _mm512_sub_epi32(r1, _mm512_set1_epi32(1)),
                _mm512_cmpeq_epi32_mask(r1, _mm512_setzero_si512()),
                _mm512_set1_epi32(43),
            );
            let moved = _mm512_mask_blend_epi32(up_mask, r1_dn, r1_up);
            _mm512_mask_mov_epi32(r1, hint_mask, moved)
        } else {
            let delta =
                _mm512_mask_blend_epi32(up_mask, _mm512_set1_epi32(-1), _mm512_set1_epi32(1));
            _mm512_and_si512(
                _mm512_mask_add_epi32(r1, hint_mask, r1, delta),
                _mm512_set1_epi32(15),
            )
        }
    }
}

/// Fused two-pass radix-4 `dot_minus` + `NTT^-1` (`SCALING_R`) + `canonical` + `UseHint`
/// register kernel matching live `dot_minus_ntt_inverse_use_hint_encode_w1` lines 1075–1145.
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments)]
pub fn ml_dsa_avx512_fused_verify_row(
    a: &[[__m512i; 16]],
    b: &[[__m512i; 16]],
    c: &[__m512i; 16],
    d: &[__m512i; 16],
    h_masks: &[u16; 16],
    is_44: bool,
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
    last: i32, last_b: i32, scale: i32, scale_b: i32,
) -> [__m512i; 16] {
    let z = _mm512_setzero_si512();
    let mut tmp = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    for q in 0..4 {
        let base = 4 * q;
        let k0 = 2 * q;
        let k1 = 2 * q + 1;

        let x0 = dot_minus_montgomery16_col(a, b, c, d, base);
        let x1 = dot_minus_montgomery16_col(a, b, c, d, base + 1);
        let (y0, y1) = ml_dsa::proof_harness::avx512_inv_short_pair_with(
            x0, x1, z4[k0], z4q[k0], z5[k0], z5q[k0], z6[k0], z6q[k0], z7[k0], z7q[k0],
        );
        let idx0 = 15 - k0;
        let (y0, y1) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(
            y0, y1, -z_long[idx0], -zb_long[idx0],
        );

        let x2 = dot_minus_montgomery16_col(a, b, c, d, base + 2);
        let x3 = dot_minus_montgomery16_col(a, b, c, d, base + 3);
        let (y2, y3) = ml_dsa::proof_harness::avx512_inv_short_pair_with(
            x2, x3, z4[k1], z4q[k1], z5[k1], z5q[k1], z6[k1], z6q[k1], z7[k1], z7q[k1],
        );
        let idx1 = 15 - k1;
        let (y2, y3) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(
            y2, y3, -z_long[idx1], -zb_long[idx1],
        );

        let idx2 = 7 - q;
        let (z2, z2b) = (-z_long[idx2], -zb_long[idx2]);
        let (y0, y2) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(y0, y2, z2, z2b);
        let (y1, y3) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(y1, y3, z2, z2b);

        tmp[base] = y0;
        tmp[base + 1] = y1;
        tmp[base + 2] = y2;
        tmp[base + 3] = y3;
    }

    let mut out = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    let (z1_0, z1_0b) = (-z_long[3], -zb_long[3]);
    let (z1_1, z1_1b) = (-z_long[2], -zb_long[2]);
    for i in 0..4 {
        let (t0, t1, t2, t3) = (tmp[i], tmp[i + 4], tmp[i + 8], tmp[i + 12]);
        let (v0, v1) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(t0, t1, z1_0, z1_0b);
        let (v2, v3) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(t2, t3, z1_1, z1_1b);

        let (lo0, hi0) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(v0, v2, last, last_b);
        out[i] = ml_dsa_avx512_use_hint_16(
            ml_dsa::proof_harness::avx512_canonical(
                ml_dsa::proof_harness::avx512_mul_splat(lo0, scale, scale_b),
            ),
            h_masks[i],
            is_44,
        );
        out[i + 8] = ml_dsa_avx512_use_hint_16(
            ml_dsa::proof_harness::avx512_canonical(hi0),
            h_masks[i + 8],
            is_44,
        );

        let (lo1, hi1) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(v1, v3, last, last_b);
        out[i + 4] = ml_dsa_avx512_use_hint_16(
            ml_dsa::proof_harness::avx512_canonical(
                ml_dsa::proof_harness::avx512_mul_splat(lo1, scale, scale_b),
            ),
            h_masks[i + 4],
            is_44,
        );
        out[i + 12] = ml_dsa_avx512_use_hint_16(
            ml_dsa::proof_harness::avx512_canonical(hi1),
            h_masks[i + 12],
            is_44,
        );
    }
    out
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_transpose_8x8(rows: [__m512i; 8]) -> [__m512i; 8] {
    ml_dsa::proof_harness::avx512_transpose_8x8_regs(rows)
}

pub fn ml_dsa_parallel_shake128_init_8(rho: &[u8; 32], nonces: &[[u8; 2]; 8]) -> [[u64; 8]; 25] {
    ml_dsa::proof_harness::parallel_shake128_init_8_lanes(rho, nonces)
}

pub fn ml_dsa_parallel_shake128_init_1(rho: &[u8; 32], nonce: [u8; 2]) -> [u64; 25] {
    ml_dsa::proof_harness::parallel_shake128_init_1_serial(rho, nonce)
}
