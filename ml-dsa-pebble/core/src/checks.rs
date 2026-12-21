//! Branchless coefficient arithmetic and Combine checks.

/// ML-DSA prime modulus `q = 2^23 - 2^13 + 1`.
pub const Q: u32 = 8380417;

/// `(q - 1) / 2 = 4190208`.
pub const Q_HALF: i32 = 4190208;

/// Barrett multiplier `floor(2^86 / q)` for branchless full-range `i64` reduction mod `q`.
pub const BARRETT_MU: i128 = 9232386939138740611;

/// Branchless centred representative of `r mod q` in `[-(q-1)/2, (q-1)/2]`, for `r < q`.
///
/// Uses an arithmetic right shift instead of a secret-dependent branch.
pub fn center(r: u32) -> i32 {
    let ri = r as i32;
    let mask = (Q_HALF - ri) >> 31;
    ri - ((Q as i32) & mask)
}

/// Branchless `x mod q` in `[0, q)` for ANY signed `x: i64`, via Barrett reduction.
///
/// Uses zero `% Q` division instructions and zero secret-dependent `if` branches.
pub fn reduce_signed(x: i64) -> u32 {
    let xi = x as i128;
    let q = Q as i128;
    let q_est = (xi * BARRETT_MU) >> 86;
    let r0 = xi - q_est * q;
    let m_neg = r0 >> 127;
    let r1 = r0 + (q & m_neg);
    let m_ge = (q - 1 - r1) >> 127;
    let r2 = r1 - (q & m_ge);
    r2 as u32
}

/// Branchless `|x| < bound` for every centred coefficient (entries must satisfy `x > i32::MIN`).
pub fn inf_norm_lt(v: &[i32], bound: i32) -> bool {
    let mut ok: u32 = 1;
    let mut j: usize = 0;
    while j < v.len() {
        let x = v[j];
        let s = x >> 31;
        let a = (x ^ s) - s;
        let lt = ((a as i64) - (bound as i64)) >> 63;
        ok = ok & ((lt & 1) as u32);
        j += 1;
    }
    ok != 0
}

/// Per-party Round-3 share norm check: `||z_j||_inf < bound`.
///
/// Allows immediate attributed abort on corrupted Round-3 shares instead of silent retries.
pub fn party_share_norm_ok(z_party: &[i32], bound: i32) -> bool {
    bound > 0 && inf_norm_lt(z_party, bound)
}

/// Number of non-zero entries in a 0/1 hint vector.
pub fn hint_weight(h: &[u32]) -> u32 {
    let mut c: u32 = 0;
    let mut j: usize = 0;
    while j < h.len() {
        if h[j] != 0 {
            c += 1;
        }
        j += 1;
    }
    c
}

/// Combine's acceptance predicate (Alg. 9 line 10):
/// `||z||_inf < gamma1 - beta && ||e||_inf <= gamma2 && ||h||_1 <= omega`.
pub fn combine_ok(
    z: &[i32],
    e: &[i32],
    h: &[u32],
    gamma1: i32,
    beta: i32,
    gamma2: i32,
    omega: u32,
) -> bool {
    inf_norm_lt(z, gamma1 - beta) && inf_norm_lt(e, gamma2 + 1) && hint_weight(h) <= omega
}

/// Constant-time equality of two 32-byte digests (used for transcript echo checks).
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    let mut j: usize = 0;
    while j < 32 {
        diff = diff | (a[j] ^ b[j]);
        j += 1;
    }
    diff == 0
}

/// Release gate for a Pebble-ADA `(sig, proof)` package: requires BOTH a valid FIPS 204
/// signature (`sig_ok`) AND a passing `Verify-AD` check (`proof_ok`).
pub fn release_ada_proof_ok(sig_ok: bool, proof_ok: bool) -> bool {
    sig_ok && proof_ok
}
