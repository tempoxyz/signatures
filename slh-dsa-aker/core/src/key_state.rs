//! Pure extractable per-key signing state machine.
//!
//! Enforces:
//! - Hard per-key MAC abort retirement cap: MAX_MAC_ABORTS = 8.
//! - Dual per-key signing budgets: ATTEMPTS = 2^35, CANDIDATES = 2^64.
//! - Mode and prefix layout pinning, validating c > 0 for OTS modes BEFORE mutating state.
//! - Unique prefix registration and WOTS+ address-to-root monotonicity.

pub const ATTEMPTS: u64 = 1u64 << 35;
pub const CANDIDATES: u128 = 1u128 << 64;
pub const MAX_MAC_ABORTS: u64 = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SigningMode {
    Standard,
    Cached,
    Hybrid,
    PrefixOts,
}

impl core::fmt::Debug for SigningMode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SigningMode::Standard => f.write_str("Standard"),
            SigningMode::Cached => f.write_str("Cached"),
            SigningMode::Hybrid => f.write_str("Hybrid"),
            SigningMode::PrefixOts => f.write_str("PrefixOts"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PrefixLayout {
    pub l: usize,
    pub c: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WotsAddress {
    pub layer: usize,
    pub tree: u64,
    pub leaf: u32,
}

#[derive(Clone, PartialEq, Eq)]
pub struct WotsClaim {
    pub addr: WotsAddress,
    pub root: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KeyStateError {
    KeyRetired,
    ModePinned,
    LayoutChanged,
    MissingCachedLayers,
    BudgetExhausted,
    PrefixAlreadyUsed,
    WotsRootConflict,
}

impl core::fmt::Debug for KeyStateError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            KeyStateError::KeyRetired => f.write_str("KeyRetired"),
            KeyStateError::ModePinned => f.write_str("ModePinned"),
            KeyStateError::LayoutChanged => f.write_str("LayoutChanged"),
            KeyStateError::MissingCachedLayers => f.write_str("MissingCachedLayers"),
            KeyStateError::BudgetExhausted => f.write_str("BudgetExhausted"),
            KeyStateError::PrefixAlreadyUsed => f.write_str("PrefixAlreadyUsed"),
            KeyStateError::WotsRootConflict => f.write_str("WotsRootConflict"),
        }
    }
}

pub struct KeyState {
    pub mode: Option<SigningMode>,
    pub layout: Option<PrefixLayout>,
    pub prefixes: Vec<u64>,
    pub attempts: u64,
    pub candidates: u128,
    pub mac_aborts: u64,
    pub wots: Vec<WotsClaim>,
}

pub fn wots_addr_eq(a: &WotsAddress, b: &WotsAddress) -> bool {
    a.layer == b.layer && a.tree == b.tree && a.leaf == b.leaf
}

pub fn layout_eq(a: &PrefixLayout, b: &PrefixLayout) -> bool {
    a.l == b.l && a.c == b.c
}

#[allow(clippy::match_like_matches_macro)]
pub fn mode_eq(a: SigningMode, b: SigningMode) -> bool {
    match (a, b) {
        (SigningMode::Standard, SigningMode::Standard) => true,
        (SigningMode::Cached, SigningMode::Cached) => true,
        (SigningMode::Hybrid, SigningMode::Hybrid) => true,
        (SigningMode::PrefixOts, SigningMode::PrefixOts) => true,
        _ => false,
    }
}

#[allow(clippy::match_like_matches_macro)]
pub fn mode_requires_cached_layers(mode: SigningMode) -> bool {
    match mode {
        SigningMode::Hybrid => true,
        SigningMode::PrefixOts => true,
        _ => false,
    }
}

fn bytes_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn clone_bytes(src: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
    out
}

impl KeyState {
    pub fn new() -> KeyState {
        KeyState {
            mode: None,
            layout: None,
            prefixes: Vec::new(),
            attempts: 0,
            candidates: 0,
            mac_aborts: 0,
            wots: Vec::new(),
        }
    }

    /// True once the key has reached or exceeded the per-key MAC abort retirement cap.
    pub fn is_retired(&self) -> bool {
        self.mac_aborts >= MAX_MAC_ABORTS
    }

    /// Record a MAC check abort on this key. Once mac_aborts >= MAX_MAC_ABORTS,
    /// returns Err(KeyStateError::KeyRetired) and all future begin calls fail permanently.
    pub fn record_mac_abort(&mut self) -> Result<(), KeyStateError> {
        self.mac_aborts = self.mac_aborts.saturating_add(1);
        if self.mac_aborts >= MAX_MAC_ABORTS {
            Err(KeyStateError::KeyRetired)
        } else {
            Ok(())
        }
    }

    /// Begin a signing attempt. Validates ALL preconditions (retirement, OTS c > 0, mode/layout
    /// pinning, and dual budgets) BEFORE mutating any state field.
    pub fn begin(
        &mut self,
        mode: SigningMode,
        layout: Option<PrefixLayout>,
        budget: u64,
    ) -> Result<(), KeyStateError> {
        // 1. Hard per-key MAC-abort retirement check.
        if self.mac_aborts >= MAX_MAC_ABORTS {
            return Err(KeyStateError::KeyRetired);
        }

        // 2. Validate layout requirements BEFORE any state mutation.
        if mode_requires_cached_layers(mode) {
            match layout {
                Some(lc) => {
                    if lc.l == 0 || lc.c == 0 {
                        return Err(KeyStateError::MissingCachedLayers);
                    }
                }
                None => return Err(KeyStateError::MissingCachedLayers),
            }
        } else if mode_eq(mode, SigningMode::Cached) {
            match layout {
                Some(lc) => {
                    if lc.l == 0 {
                        return Err(KeyStateError::LayoutChanged);
                    }
                }
                None => return Err(KeyStateError::LayoutChanged),
            }
        } else {
            // Standard mode cannot use a prefix layout or a key already bound to a layout.
            if layout.is_some() || self.layout.is_some() {
                return Err(KeyStateError::ModePinned);
            }
        }

        // 3. Mode pinning check (read-only).
        if let Some(old_mode) = self.mode {
            if !mode_eq(old_mode, mode) {
                return Err(KeyStateError::ModePinned);
            }
        }

        // 4. Layout pinning check (read-only).
        if let Some(lc) = layout {
            if let Some(old_lc) = self.layout {
                if !layout_eq(&old_lc, &lc) {
                    return Err(KeyStateError::LayoutChanged);
                }
            }
        }

        // 5. Dual per-key signing budget check (read-only).
        if budget == 0 || self.attempts >= ATTEMPTS {
            return Err(KeyStateError::BudgetExhausted);
        }
        let next_candidates = match self.candidates.checked_add(budget as u128) {
            Some(v) => v,
            None => return Err(KeyStateError::BudgetExhausted),
        };
        if next_candidates > CANDIDATES {
            return Err(KeyStateError::BudgetExhausted);
        }

        // 6. All validations succeeded: commit mutations atomically.
        self.mode = Some(mode);
        if let Some(lc) = layout {
            self.layout = Some(lc);
        }
        self.attempts += 1;
        self.candidates = next_candidates;
        Ok(())
    }

    /// Register a newly allocated prefix for this key.
    pub fn register_prefix(&mut self, l: usize, c: usize, pv: u64) -> Result<(), KeyStateError> {
        if self.mac_aborts >= MAX_MAC_ABORTS {
            return Err(KeyStateError::KeyRetired);
        }
        if l == 0 {
            return Err(KeyStateError::LayoutChanged);
        }
        if let Some(old_mode) = self.mode {
            if mode_eq(old_mode, SigningMode::Standard) {
                return Err(KeyStateError::ModePinned);
            }
            if mode_requires_cached_layers(old_mode) && c == 0 {
                return Err(KeyStateError::MissingCachedLayers);
            }
        }
        let lc = PrefixLayout { l, c };
        if let Some(old_lc) = self.layout {
            if !layout_eq(&old_lc, &lc) {
                return Err(KeyStateError::LayoutChanged);
            }
        }
        let mut i: usize = 0;
        while i < self.prefixes.len() {
            if self.prefixes[i] == pv {
                return Err(KeyStateError::PrefixAlreadyUsed);
            }
            i += 1;
        }
        self.layout = Some(lc);
        self.prefixes.push(pv);
        Ok(())
    }

    /// Reserve a single WOTS+ (layer, tree, leaf) -> root binding.
    /// Idempotent when root matches an existing binding; rejects conflicting roots forever.
    pub fn reserve_wots(&mut self, addr: WotsAddress, root: &[u8]) -> Result<(), KeyStateError> {
        if self.mac_aborts >= MAX_MAC_ABORTS {
            return Err(KeyStateError::KeyRetired);
        }
        let mut i: usize = 0;
        while i < self.wots.len() {
            if wots_addr_eq(&self.wots[i].addr, &addr) {
                if bytes_eq_slice(&self.wots[i].root, root) {
                    return Ok(());
                } else {
                    return Err(KeyStateError::WotsRootConflict);
                }
            }
            i += 1;
        }
        self.wots.push(WotsClaim {
            addr,
            root: clone_bytes(root),
        });
        Ok(())
    }
}

impl Default for KeyState {
    fn default() -> Self {
        Self::new()
    }
}
