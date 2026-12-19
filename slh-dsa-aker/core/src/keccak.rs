//! Pure `Keccak-f[1600]` (FIPS 202).
//! Lanes use the index x + 5*y. Within a lane, byte zero is least significant.

pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

pub const ROT: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

pub const PI_SRC: [usize; 25] = [
    0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21,
];

#[inline(always)]
pub fn rho_pi(a: &[u64; 25], d: &[u64; 5]) -> [u64; 25] {
    [
        (a[0] ^ d[0]).rotate_left(0),
        (a[6] ^ d[1]).rotate_left(44),
        (a[12] ^ d[2]).rotate_left(43),
        (a[18] ^ d[3]).rotate_left(21),
        (a[24] ^ d[4]).rotate_left(14),
        (a[3] ^ d[3]).rotate_left(28),
        (a[9] ^ d[4]).rotate_left(20),
        (a[10] ^ d[0]).rotate_left(3),
        (a[16] ^ d[1]).rotate_left(45),
        (a[22] ^ d[2]).rotate_left(61),
        (a[1] ^ d[1]).rotate_left(1),
        (a[7] ^ d[2]).rotate_left(6),
        (a[13] ^ d[3]).rotate_left(25),
        (a[19] ^ d[4]).rotate_left(8),
        (a[20] ^ d[0]).rotate_left(18),
        (a[4] ^ d[4]).rotate_left(27),
        (a[5] ^ d[0]).rotate_left(36),
        (a[11] ^ d[1]).rotate_left(10),
        (a[17] ^ d[2]).rotate_left(15),
        (a[23] ^ d[3]).rotate_left(56),
        (a[2] ^ d[2]).rotate_left(62),
        (a[8] ^ d[3]).rotate_left(55),
        (a[14] ^ d[4]).rotate_left(39),
        (a[15] ^ d[0]).rotate_left(41),
        (a[21] ^ d[1]).rotate_left(2),
    ]
}

#[inline(always)]
pub fn chi(b: &[u64; 25]) -> [u64; 25] {
    [
        b[0] ^ (!b[1] & b[2]),
        b[1] ^ (!b[2] & b[3]),
        b[2] ^ (!b[3] & b[4]),
        b[3] ^ (!b[4] & b[0]),
        b[4] ^ (!b[0] & b[1]),
        b[5] ^ (!b[6] & b[7]),
        b[6] ^ (!b[7] & b[8]),
        b[7] ^ (!b[8] & b[9]),
        b[8] ^ (!b[9] & b[5]),
        b[9] ^ (!b[5] & b[6]),
        b[10] ^ (!b[11] & b[12]),
        b[11] ^ (!b[12] & b[13]),
        b[12] ^ (!b[13] & b[14]),
        b[13] ^ (!b[14] & b[10]),
        b[14] ^ (!b[10] & b[11]),
        b[15] ^ (!b[16] & b[17]),
        b[16] ^ (!b[17] & b[18]),
        b[17] ^ (!b[18] & b[19]),
        b[18] ^ (!b[19] & b[15]),
        b[19] ^ (!b[15] & b[16]),
        b[20] ^ (!b[21] & b[22]),
        b[21] ^ (!b[22] & b[23]),
        b[22] ^ (!b[23] & b[24]),
        b[23] ^ (!b[24] & b[20]),
        b[24] ^ (!b[20] & b[21]),
    ]
}

#[inline(always)]
pub fn theta_d(a: &[u64; 25]) -> [u64; 5] {
    let mut parity = [0u64; 5];
    let mut x: usize = 0;
    while x < 5 {
        parity[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        x += 1;
    }
    let mut d = [0u64; 5];
    let mut x2: usize = 0;
    while x2 < 5 {
        d[x2] = parity[(x2 + 4) % 5] ^ parity[(x2 + 1) % 5].rotate_left(1);
        x2 += 1;
    }
    d
}

#[inline(always)]
pub fn round(a: &[u64; 25], rc: u64) -> [u64; 25] {
    let d = theta_d(a);
    let b = rho_pi(a, &d);
    let mut out = chi(&b);
    out[0] ^= rc;
    out
}

/// `Keccak-f[1600]` permutation.
pub fn permute(state: &mut [u64; 25]) {
    let mut a = *state;
    let mut i: usize = 0;
    while i < 24 {
        a = round(&a, RC[i]);
        i += 1;
    }
    *state = a;
}
