//! Replicated short secret sharing `RSS(N, T)` and `RSSRecover` (Pebble Fig. 1).

/// Number of set bits of `x`.
pub fn popcount(x: u32) -> u32 {
    let mut c: u32 = 0;
    let mut i: u32 = 0;
    while i < 32 {
        c += (x >> i) & 1;
        i += 1;
    }
    c
}

/// All subsets of `{0..n}` with exactly `size` elements, in increasing mask order (`n <= 16`).
pub fn subsets(n: u32, size: u32) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut m: u32 = 0;
    let top: u32 = 1u32 << n;
    while m < top {
        if popcount(m) == size {
            out.push(m);
        }
        m += 1;
    }
    out
}

/// Share subsets of `RSS(N, T)`: size `N - T + 1` (requires `1 <= T <= N <= 16`).
pub fn share_subsets(n: u32, t: u32) -> Vec<u32> {
    subsets(n, n - t + 1)
}

/// `max(I & act)`, or `32` when empty.
pub fn owner(mask: u32, act: u32) -> u32 {
    let both = mask & act;
    let mut best: u32 = 32;
    let mut i: u32 = 0;
    while i < 32 {
        if (both >> i) & 1 == 1 {
            best = i;
        }
        i += 1;
    }
    best
}

/// Subsets `RSSRecover(act)` assigns to party `i`.
pub fn recover(n: u32, t: u32, act: u32, i: u32) -> Vec<u32> {
    let all = share_subsets(n, t);
    let mut out: Vec<u32> = Vec::new();
    let mut j: usize = 0;
    while j < all.len() {
        if owner(all[j], act) == i {
            out.push(all[j]);
        }
        j += 1;
    }
    out
}

/// `act` is a valid signing set for `(N, T)`: exactly `T` parties below `N <= 16`.
pub fn valid_act(n: u32, t: u32, act: u32) -> bool {
    n <= 16 && 1 <= t && t <= n && (act >> n) == 0 && popcount(act) == t
}
