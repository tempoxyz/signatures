//! FIPS 205 §4.2 addresses (32 bytes, big-endian words).
pub const WOTS_HASH: u32 = 0;
pub const WOTS_PK: u32 = 1;
pub const TREE: u32 = 2;
pub const FORS_TREE: u32 = 3;
pub const FORS_ROOTS: u32 = 4;
pub const WOTS_PRF: u32 = 5;
pub const FORS_PRF: u32 = 6;

pub fn set_word(a: &mut [u8; 32], off: usize, v: u32) {
    a[off] = (v >> 24) as u8;
    a[off + 1] = (v >> 16) as u8;
    a[off + 2] = (v >> 8) as u8;
    a[off + 3] = v as u8;
}

pub fn get_word(a: &[u8; 32], off: usize) -> u32 {
    ((a[off] as u32) << 24)
        | ((a[off + 1] as u32) << 16)
        | ((a[off + 2] as u32) << 8)
        | (a[off + 3] as u32)
}

pub fn set_layer(a: &mut [u8; 32], l: u32) {
    set_word(a, 0, l)
}

pub fn set_tree(a: &mut [u8; 32], t: u64) {
    set_word(a, 4, 0);
    set_word(a, 8, (t >> 32) as u32);
    set_word(a, 12, t as u32);
}

pub fn set_type(a: &mut [u8; 32], ty: u32) {
    set_word(a, 16, ty);
    set_word(a, 20, 0);
    set_word(a, 24, 0);
    set_word(a, 28, 0);
}

pub fn set_keypair(a: &mut [u8; 32], i: u32) {
    set_word(a, 20, i)
}
pub fn get_keypair(a: &[u8; 32]) -> u32 {
    get_word(a, 20)
}
pub fn set_chain(a: &mut [u8; 32], i: u32) {
    set_word(a, 24, i)
}
pub fn set_tree_height(a: &mut [u8; 32], i: u32) {
    set_word(a, 24, i)
}
pub fn set_hash(a: &mut [u8; 32], i: u32) {
    set_word(a, 28, i)
}
pub fn set_tree_index(a: &mut [u8; 32], i: u32) {
    set_word(a, 28, i)
}
pub fn get_tree_index(a: &[u8; 32]) -> u32 {
    get_word(a, 28)
}

pub fn new_adrs(layer: u32, tree: u64, ty: u32) -> [u8; 32] {
    let mut a = [0u8; 32];
    set_layer(&mut a, layer);
    set_tree(&mut a, tree);
    set_type(&mut a, ty);
    a
}
