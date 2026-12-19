//! FIPS 205 Table 2, the six SHAKE parameter sets (w = 16).

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Params {
    pub n: usize,
    pub h: usize,
    pub d: usize,
    pub hp: usize,
    pub a: usize,
    pub k: usize,
    pub m: usize,
}

pub const SHAKE_128S: Params = Params {
    n: 16,
    h: 63,
    d: 7,
    hp: 9,
    a: 12,
    k: 14,
    m: 30,
};
pub const SHAKE_128F: Params = Params {
    n: 16,
    h: 66,
    d: 22,
    hp: 3,
    a: 6,
    k: 33,
    m: 34,
};
pub const SHAKE_192S: Params = Params {
    n: 24,
    h: 63,
    d: 7,
    hp: 9,
    a: 14,
    k: 17,
    m: 39,
};
pub const SHAKE_192F: Params = Params {
    n: 24,
    h: 66,
    d: 22,
    hp: 3,
    a: 8,
    k: 33,
    m: 42,
};
pub const SHAKE_256S: Params = Params {
    n: 32,
    h: 64,
    d: 8,
    hp: 8,
    a: 14,
    k: 22,
    m: 47,
};
pub const SHAKE_256F: Params = Params {
    n: 32,
    h: 68,
    d: 17,
    hp: 4,
    a: 9,
    k: 35,
    m: 49,
};

/// Parameter set by index 0..6: 128s, 128f, 192s, 192f, 256s, 256f.
pub fn by_index(i: usize) -> Params {
    if i == 0 {
        SHAKE_128S
    } else if i == 1 {
        SHAKE_128F
    } else if i == 2 {
        SHAKE_192S
    } else if i == 3 {
        SHAKE_192F
    } else if i == 4 {
        SHAKE_256S
    } else {
        SHAKE_256F
    }
}

pub fn params_eq(a: &Params, b: &Params) -> bool {
    a.n == b.n && a.h == b.h && a.d == b.d && a.hp == b.hp && a.a == b.a && a.k == b.k && a.m == b.m
}

pub fn valid_params(p: &Params) -> bool {
    params_eq(p, &SHAKE_128S)
        || params_eq(p, &SHAKE_128F)
        || params_eq(p, &SHAKE_192S)
        || params_eq(p, &SHAKE_192F)
        || params_eq(p, &SHAKE_256S)
        || params_eq(p, &SHAKE_256F)
}

pub fn valid_prefix(p: &Params, l: usize, c: usize, pv: u64, reserve: bool) -> bool {
    if !valid_params(p) {
        return false;
    }
    if l == 0 || l >= p.d || c > p.d - l {
        return false;
    }
    if reserve && c == 0 {
        return false;
    }
    let bits = match l.checked_mul(p.hp) {
        Some(v) => v,
        None => return false,
    };
    let total = match bits.checked_add(8) {
        Some(v) => v,
        None => return false,
    };
    if total >= 64 {
        return false;
    }
    pv < (1u64 << bits)
}

pub const W: usize = 16;
pub const LG_W: usize = 4;

pub fn len1(p: &Params) -> usize {
    2 * p.n
}
pub fn len2(_p: &Params) -> usize {
    3
}
pub fn len(p: &Params) -> usize {
    2 * p.n + 3
}
pub fn wots_bytes(p: &Params) -> usize {
    len(p) * p.n
}
pub fn xmss_bytes(p: &Params) -> usize {
    (len(p) + p.hp) * p.n
}
pub fn fors_bytes(p: &Params) -> usize {
    p.k * (p.a + 1) * p.n
}
pub fn sig_bytes(p: &Params) -> usize {
    p.n + fors_bytes(p) + p.d * xmss_bytes(p)
}
pub fn pk_bytes(p: &Params) -> usize {
    2 * p.n
}
pub fn sk_bytes(p: &Params) -> usize {
    4 * p.n
}
#[allow(clippy::manual_div_ceil)]
pub fn md_bytes(p: &Params) -> usize {
    (p.k * p.a + 7) / 8
}
#[allow(clippy::manual_div_ceil)]
pub fn tree_bytes(p: &Params) -> usize {
    (p.h - p.hp + 7) / 8
}
#[allow(clippy::manual_div_ceil)]
pub fn leaf_bytes(p: &Params) -> usize {
    (p.hp + 7) / 8
}
