//! Sealed `ApprovedParams` wrapper matching exact verified parameter preconditions.
//!
//! External callers can ONLY construct `ApprovedParams` through the formally verified factory
//! methods `ApprovedParams::pebble` and `ApprovedParams::pebble_ada`. No floating-point
//! operations (`f64::ln`) exist anywhere.

use ml_dsa_pebble_core::params::{
    CoreParams, approved_pebble, approved_pebble_ada, params_valid, with_sessions,
};

/// Sealed parameter bundle guaranteed to satisfy all Lean formal preconditions.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ApprovedParams {
    inner: CoreParams,
}

impl std::fmt::Debug for ApprovedParams {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ApprovedParams")
            .field("level", &self.inner.level)
            .field("t", &self.inner.t)
            .field("n", &self.inner.n)
            .field("k_sessions", &self.inner.k_sessions)
            .field("sigma0", &self.inner.sigma0)
            .field("sigma1", &self.inner.sigma1)
            .field("sigma_ad", &self.inner.sigma_ad)
            .finish()
    }
}

impl ApprovedParams {
    /// Approved Pebble Table 3 parameters for `level in {44, 65, 87}` and `(t, n) in {(2,2), (2,3), (3,3)}`.
    pub fn pebble(level: u32, t: u32, n: u32) -> Option<Self> {
        let inner = approved_pebble(level, t, n)?;
        if !params_valid(inner) {
            return None;
        }
        Some(Self { inner })
    }

    /// Approved Pebble-ADA parameters, STRICTLY restricted to ML-DSA-44 (`k = l = 4`,
    /// `sigma_ad = 105424`). Returns `None` for ML-DSA-65 and ML-DSA-87.
    pub fn pebble_ada(level: u32, t: u32, n: u32) -> Option<Self> {
        let inner = approved_pebble_ada(level, t, n)?;
        if !params_valid(inner) {
            return None;
        }
        Some(Self { inner })
    }

    /// Adjust the parallel session count `K` within `[1, 1024]` via the extracted core check.
    pub fn with_sessions(self, k_sessions: u32) -> Option<Self> {
        let inner = with_sessions(self.inner, k_sessions)?;
        if !params_valid(inner) {
            return None;
        }
        Some(Self { inner })
    }

    pub fn core(&self) -> CoreParams {
        self.inner
    }

    pub fn level(&self) -> u32 {
        self.inner.level
    }

    pub fn k(&self) -> usize {
        self.inner.k as usize
    }

    pub fn l(&self) -> usize {
        self.inner.l as usize
    }

    pub fn eta(&self) -> u32 {
        self.inner.eta
    }

    pub fn tau(&self) -> usize {
        self.inner.tau as usize
    }

    pub fn beta(&self) -> u32 {
        self.inner.beta
    }

    pub fn gamma1(&self) -> u32 {
        self.inner.gamma1
    }

    pub fn gamma2(&self) -> u32 {
        self.inner.gamma2
    }

    pub fn omega(&self) -> u32 {
        self.inner.omega
    }

    pub fn lambda_bytes(&self) -> usize {
        self.inner.lambda_bytes as usize
    }

    pub fn t(&self) -> usize {
        self.inner.t as usize
    }

    pub fn n(&self) -> usize {
        self.inner.n as usize
    }

    pub fn k_sessions(&self) -> usize {
        self.inner.k_sessions as usize
    }

    pub fn sigma0(&self) -> u64 {
        self.inner.sigma0
    }

    pub fn sigma1(&self) -> u64 {
        self.inner.sigma1
    }

    /// Exact verified integer fixed-point `floor(ln(M) * 2^64)` (zero `f64::ln`).
    pub fn ln_m_q64(&self) -> u128 {
        self.inner.ln_m_q64
    }

    pub fn sigma_ad(&self) -> Option<u64> {
        if self.inner.sigma_ad == 0 {
            None
        } else {
            Some(self.inner.sigma_ad)
        }
    }

    pub fn is_ada(&self) -> bool {
        self.inner.sigma_ad != 0
    }
}
