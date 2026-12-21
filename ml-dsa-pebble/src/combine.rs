//! `Pebble.Combine` (Alg. 9) and `Verify-AD` (Alg. 18) driving extracted core checks
//! and `tempoxyz/signatures`'s live `ml-dsa` FIPS 204 verifier.

use crate::fips204::{
    Poly, challenge_hash, compute_mu_for_level, ctilde_bytes, expand_a, mat_vec, ntt, pk_bytes,
    pk_decode, sample_in_ball, scalar_vec_ntt, sig_decode, sig_encode, vec_add, vec_high_bits,
    vec_make_hint, vec_ntt, vec_shift_d, vec_sub, verify_fips204,
};
use crate::gauss::sample_ad;
use crate::hash::h_ad;
use crate::msg::{dec_proof, enc_t0, enc_vec};
use crate::params::ApprovedParams;
use crate::poly::{add_i_assign, flatten_i, to_centered, vec_to_centered, vec_to_mod};
use ctutils::CtEq;
use ml_dsa_pebble_core::checks::{Q, combine_ok, party_share_norm_ok};
use ml_dsa_pebble_core::params::{ad_verify_norm_sq_ok, per_party_z_bound};
use zeroize::Zeroizing;

/// Check a single party's Round-3 share `z_j` against the honest per-party `||z_j||_inf` bound.
pub fn check_party_share_norm(p: &ApprovedParams, zj: &[Poly], is_designated: bool) -> bool {
    if zj.len() != p.l() || zj.iter().flatten().any(|&x| x >= Q) {
        return false;
    }
    let centered = Zeroizing::new(vec_to_centered(zj));
    let flat = Zeroizing::new(flatten_i(&centered));
    let bound = per_party_z_bound(p.core(), is_designated);
    party_share_norm_ok(&flat, bound)
}

/// `Pebble.Combine` for one session:
/// 1. Validates each party's `||z_j||_inf` via extracted `party_share_norm_ok`;
/// 2. Checks `||z||_inf < gamma1 - beta && ||e||_inf <= gamma2 && ||h||_1 <= omega` via
///    the extracted `ml_dsa_pebble_core::checks::combine_ok`;
/// 3. Verifies the final encoded signature with `tempoxyz/signatures`'s live `ml-dsa`
///    FIPS 204 verifier.
pub fn combine(
    p: &ApprovedParams,
    pk: &[u8],
    msg: &[u8],
    ctx: &[u8],
    ctilde: &[u8],
    w: &[Poly],
    zs: &[Vec<Poly>],
) -> Option<Vec<u8>> {
    let core = p.core();
    let (k, l) = (p.k(), p.l());
    if pk.len() != pk_bytes(&core)
        || ctilde.len() != ctilde_bytes(&core)
        || w.len() != k
        || zs.len() != p.t()
        || w.iter().flatten().any(|&x| x >= Q)
    {
        return None;
    }
    for (pos, zj) in zs.iter().enumerate() {
        if !check_party_share_norm(p, zj, pos == 0) {
            return None;
        }
    }
    let mut z = Zeroizing::new(vec![[0i32; 256]; l]);
    for zj in zs {
        let zj_c = Zeroizing::new(vec_to_centered(zj));
        add_i_assign(&mut z, &zj_c);
    }
    let zf = Zeroizing::new(flatten_i(&z));
    let (rho, t1) = pk_decode(&core, pk)?;
    let a_hat = expand_a(&rho, k, l);
    let zm = Zeroizing::new(vec_to_mod(&z));
    let mut c_hat = sample_in_ball(ctilde, p.tau());
    ntt(&mut c_hat);
    let r = Zeroizing::new(vec_sub(
        &mat_vec(&a_hat, &zm, k, l),
        &scalar_vec_ntt(&c_hat, &vec_ntt(&vec_shift_d(&t1))),
    ));
    let e = Zeroizing::new(vec_sub(w, &r));
    let ef = Zeroizing::new(e.iter().flat_map(to_centered).collect::<Vec<i32>>());
    let (h_polys, h_flat, _ones) = vec_make_hint(&e, &r, 2 * p.gamma2());

    // Delegate norm and hint-weight bounds to the verified core combine_ok check.
    if !combine_ok(
        &zf,
        &ef,
        &h_flat,
        p.gamma1() as i32,
        p.beta() as i32,
        p.gamma2() as i32,
        p.omega(),
    ) {
        return None;
    }

    let sig = sig_encode(&core, ctilde, &zm, &h_polys);
    // Verify the final signature against the live FIPS 204 ml-dsa verifier.
    if !verify_fips204(p.level(), pk, msg, ctx, &sig) {
        return None;
    }
    Some(sig)
}

/// `mu = H(tr || M')` for pure FIPS 204 ML-DSA with context `ctx`, delegated to `ml_dsa`.
pub fn mu_of(level: u32, pk: &[u8], msg: &[u8], ctx: &[u8]) -> Option<[u8; 64]> {
    compute_mu_for_level(level, pk, msg, ctx)
}

/// `Pebble-ADA.Verify-AD` (Alg. 18, strengthened):
/// 1. Live `ml-dsa` FIPS 204 verification;
/// 2. Canonical proof decoding `pi = (w_pr, t0)`;
/// 3. Challenge recomputation `c~ == H(mu, HighBits(w_pr + A y'))`;
/// 4. Residual `k`-part norm check `||A z - c (2^d t1 + t0) - w||_2^2 <= 0.53^2 * sigma1^2 * T * k * 256`
///    via extracted `ad_verify_norm_sq_ok` using **`sigma[1]` (`p.sigma1()`)**.
pub fn verify_ad(
    p: &ApprovedParams,
    pk: &[u8],
    msg: &[u8],
    ctx: &[u8],
    ad: &[u8],
    sig: &[u8],
    proof: &[u8],
) -> bool {
    let core = p.core();
    let Some(sad) = p.sigma_ad() else {
        return false;
    };
    if !verify_fips204(p.level(), pk, msg, ctx, sig) {
        return false;
    }
    let Some((w_pr, t0_raw)) = dec_proof(proof, p.k()) else {
        return false;
    };
    let t0 = Zeroizing::new(t0_raw);
    let Some(s) = sig_decode(&core, sig) else {
        return false;
    };
    let Some(mu) = mu_of(p.level(), pk, msg, ctx) else {
        return false;
    };
    let Some((rho, t1)) = pk_decode(&core, pk) else {
        return false;
    };
    let a_hat = expand_a(&rho, p.k(), p.l());
    let t0_enc = Zeroizing::new(enc_t0(&t0));
    let coins = h_ad(&enc_vec(&w_pr), &t0_enc, ad, pk);
    let Some(yp_raw) = sample_ad(sad, &coins, p.l()) else {
        return false;
    };
    let yp = Zeroizing::new(yp_raw);
    let yp_mod = Zeroizing::new(vec_to_mod(&yp));
    let w = vec_add(&w_pr, &mat_vec(&a_hat, &yp_mod, p.k(), p.l()));
    let recomputed_ctilde = challenge_hash(&core, &mu, &vec_high_bits(&w, 2 * p.gamma2()));
    if !recomputed_ctilde.ct_eq(&s.ctilde).to_bool() {
        return false;
    }
    let mut c_hat = sample_in_ball(&s.ctilde, p.tau());
    ntt(&mut c_hat);
    let t = Zeroizing::new(vec_add(&vec_shift_d(&t1), &t0));
    let t_ntt = Zeroizing::new(vec_ntt(&t));
    let r = Zeroizing::new(vec_sub(
        &mat_vec(&a_hat, &s.z, p.k(), p.l()),
        &scalar_vec_ntt(&c_hat, &t_ntt),
    ));
    let d = Zeroizing::new(vec_sub(&r, &w));
    let sq: u128 = d
        .iter()
        .flat_map(to_centered)
        .map(|x| (x as i64 * x as i64) as u128)
        .sum();
    // Check the k-part residual norm using sigma[1] (p.sigma1()).
    ad_verify_norm_sq_ok(sq, p.sigma1(), p.t() as u32, p.k() as u32)
}
