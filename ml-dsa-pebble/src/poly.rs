//! Conversions between centred integer polynomials and `Z_q` polynomials.
//!
//! Uses the formally verified branchless `ml_dsa_pebble_core::checks::{center, reduce_signed}`
//! functions.

use crate::fips204::{IPoly, Poly, inv_ntt, ntt, pointwise};
use ml_dsa_pebble_core::checks::{center, reduce_signed};
use zeroize::Zeroize;

pub fn to_mod(a: &IPoly) -> Poly {
    let mut r = [0u32; 256];
    for j in 0..256 {
        r[j] = reduce_signed(a[j] as i64);
    }
    r
}

pub fn vec_to_mod(v: &[IPoly]) -> Vec<Poly> {
    v.iter().map(to_mod).collect()
}

pub fn to_centered(a: &Poly) -> IPoly {
    let mut r = [0i32; 256];
    for j in 0..256 {
        r[j] = center(a[j]);
    }
    r
}

pub fn vec_to_centered(v: &[Poly]) -> Vec<IPoly> {
    v.iter().map(to_centered).collect()
}

pub fn flatten_i(v: &[IPoly]) -> Vec<i32> {
    v.iter().flat_map(|p| p.iter().copied()).collect()
}

pub fn flatten_u(v: &[Poly]) -> Vec<u32> {
    v.iter().flat_map(|p| p.iter().copied()).collect()
}

pub fn unflatten_u(v: &[u32]) -> Vec<Poly> {
    v.chunks(256).map(|c| c.try_into().unwrap()).collect()
}

pub fn add_i(a: &[IPoly], b: &[IPoly]) -> Vec<IPoly> {
    a.iter()
        .zip(b)
        .map(|(x, y)| {
            let mut r = [0i32; 256];
            for j in 0..256 {
                r[j] = x[j] + y[j];
            }
            r
        })
        .collect()
}

/// In-place polynomial vector addition `dst += rhs` without allocating or dropping intermediates.
pub fn add_i_assign(dst: &mut [IPoly], rhs: &[IPoly]) {
    for (x, y) in dst.iter_mut().zip(rhs) {
        for j in 0..256 {
            x[j] += y[j];
        }
    }
}

pub fn mul_small(c_hat: &Poly, v_hat: &[Poly]) -> Vec<IPoly> {
    v_hat
        .iter()
        .map(|x| {
            let mut p = pointwise(c_hat, x);
            inv_ntt(&mut p);
            let out = to_centered(&p);
            p.zeroize();
            out
        })
        .collect()
}

pub fn ntt_of(p: &Poly) -> Poly {
    let mut x = *p;
    ntt(&mut x);
    x
}

pub fn zeroize_ipoly_slice(v: &mut [IPoly]) {
    for p in v.iter_mut() {
        p.zeroize();
    }
}

pub fn zeroize_poly_slice(v: &mut [Poly]) {
    for p in v.iter_mut() {
        p.zeroize();
    }
}
