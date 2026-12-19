//! Pure FIPS 205 SLH-DSA SHAKE core (Algorithms 5-24).
use crate::adrs::*;
use crate::encode::*;
use crate::params::*;
use crate::pure_msg::pure_message;
use crate::shake::{shake256_3, shake256_4};

pub fn prf(n: usize, pk_seed: &[u8], sk_seed: &[u8], ad: &[u8; 32]) -> Vec<u8> {
    let mut out = zeros(n);
    shake256_3(pk_seed, ad, sk_seed, &mut out);
    out
}

pub fn thash(n: usize, pk_seed: &[u8], ad: &[u8; 32], m: &[u8]) -> Vec<u8> {
    let mut out = zeros(n);
    shake256_3(pk_seed, ad, m, &mut out);
    out
}

pub fn hash2(n: usize, pk_seed: &[u8], ad: &[u8; 32], l: &[u8], r: &[u8]) -> Vec<u8> {
    let mut out = zeros(n);
    shake256_4(pk_seed, ad, l, r, &mut out);
    out
}

pub fn prf_msg(n: usize, sk_prf: &[u8], opt_rand: &[u8], m: &[u8]) -> Vec<u8> {
    let mut out = zeros(n);
    shake256_3(sk_prf, opt_rand, m, &mut out);
    out
}

pub fn h_msg(p: &Params, r: &[u8], pk_seed: &[u8], pk_root: &[u8], m: &[u8]) -> Vec<u8> {
    let mut out = zeros(p.m);
    shake256_4(r, pk_seed, pk_root, m, &mut out);
    out
}

pub fn chain(n: usize, x: &[u8], i: u32, s: u32, pk_seed: &[u8], ad: &mut [u8; 32]) -> Vec<u8> {
    let mut tmp = Vec::new();
    extend(&mut tmp, x);
    let mut j = i;
    while j < i + s {
        set_hash(ad, j);
        tmp = thash(n, pk_seed, ad, &tmp);
        j += 1;
    }
    tmp
}

pub fn wots_prf_adrs(layer: u32, tree: u64, keypair: u32, c: u32) -> [u8; 32] {
    let mut a = new_adrs(layer, tree, WOTS_PRF);
    set_keypair(&mut a, keypair);
    set_chain(&mut a, c);
    a
}

pub fn wots_hash_adrs(layer: u32, tree: u64, keypair: u32, c: u32) -> [u8; 32] {
    let mut a = new_adrs(layer, tree, WOTS_HASH);
    set_keypair(&mut a, keypair);
    set_chain(&mut a, c);
    a
}

pub fn wots_pk_from_ends(
    p: &Params,
    ends: &[u8],
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
    keypair: u32,
) -> Vec<u8> {
    let mut a = new_adrs(layer, tree, WOTS_PK);
    set_keypair(&mut a, keypair);
    thash(p.n, pk_seed, &a, ends)
}

pub fn wots_pkgen(
    p: &Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
    keypair: u32,
) -> Vec<u8> {
    let mut ends = Vec::new();
    let mut i: usize = 0;
    while i < len(p) {
        let sa = wots_prf_adrs(layer, tree, keypair, i as u32);
        let sk = prf(p.n, pk_seed, sk_seed, &sa);
        let mut ha = wots_hash_adrs(layer, tree, keypair, i as u32);
        let e = chain(p.n, &sk, 0, (W - 1) as u32, pk_seed, &mut ha);
        extend(&mut ends, &e);
        i += 1;
    }
    wots_pk_from_ends(p, &ends, pk_seed, layer, tree, keypair)
}

pub fn wots_sign(
    p: &Params,
    m: &[u8],
    sk_seed: &[u8],
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
    keypair: u32,
) -> Vec<u8> {
    let digits = wots_digits(p, m);
    let mut sig = Vec::new();
    let mut i: usize = 0;
    while i < len(p) {
        let sa = wots_prf_adrs(layer, tree, keypair, i as u32);
        let sk = prf(p.n, pk_seed, sk_seed, &sa);
        let mut ha = wots_hash_adrs(layer, tree, keypair, i as u32);
        let v = chain(p.n, &sk, 0, digits[i], pk_seed, &mut ha);
        extend(&mut sig, &v);
        i += 1;
    }
    sig
}

pub fn wots_pk_from_sig(
    p: &Params,
    sig: &[u8],
    m: &[u8],
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
    keypair: u32,
) -> Vec<u8> {
    let digits = wots_digits(p, m);
    let mut ends = Vec::new();
    let mut i: usize = 0;
    while i < len(p) {
        let mut ha = wots_hash_adrs(layer, tree, keypair, i as u32);
        let v = chain(
            p.n,
            &sig[i * p.n..(i + 1) * p.n],
            digits[i],
            (W as u32) - 1 - digits[i],
            pk_seed,
            &mut ha,
        );
        extend(&mut ends, &v);
        i += 1;
    }
    wots_pk_from_ends(p, &ends, pk_seed, layer, tree, keypair)
}

#[allow(clippy::too_many_arguments)]
pub fn tree_hash(
    p: &Params,
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
    z: u32,
    i: u32,
    l: &[u8],
    r: &[u8],
) -> Vec<u8> {
    let mut a = new_adrs(layer, tree, TREE);
    set_tree_height(&mut a, z);
    set_tree_index(&mut a, i);
    hash2(p.n, pk_seed, &a, l, r)
}

pub fn xmss_leaves(p: &Params, sk_seed: &[u8], pk_seed: &[u8], layer: u32, tree: u64) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i: u32 = 0;
    while i < (1u32 << p.hp) {
        let pk = wots_pkgen(p, sk_seed, pk_seed, layer, tree, i);
        extend(&mut out, &pk);
        i += 1;
    }
    out
}

pub fn xmss_root_auth(
    p: &Params,
    leaves: &[u8],
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
    idx: u32,
) -> (Vec<u8>, Vec<u8>) {
    let n = p.n;
    let mut level = Vec::new();
    extend(&mut level, leaves);
    let mut auth = Vec::new();
    let mut count: usize = 1usize << p.hp;
    let mut z: u32 = 0;
    let mut pos: usize = idx as usize;
    while z < p.hp as u32 {
        let sib = pos ^ 1;
        extend(&mut auth, &level[sib * n..(sib + 1) * n]);
        let mut next = Vec::new();
        let mut i: usize = 0;
        while i < count / 2 {
            let node = tree_hash(
                p,
                pk_seed,
                layer,
                tree,
                z + 1,
                i as u32,
                &level[2 * i * n..(2 * i + 1) * n],
                &level[(2 * i + 1) * n..(2 * i + 2) * n],
            );
            extend(&mut next, &node);
            i += 1;
        }
        level = next;
        count /= 2;
        pos /= 2;
        z += 1;
    }
    (level, auth)
}

pub fn xmss_sign(
    p: &Params,
    m: &[u8],
    sk_seed: &[u8],
    idx: u32,
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
) -> Vec<u8> {
    let leaves = xmss_leaves(p, sk_seed, pk_seed, layer, tree);
    let (_root, auth) = xmss_root_auth(p, &leaves, pk_seed, layer, tree, idx);
    let mut sig = wots_sign(p, m, sk_seed, pk_seed, layer, tree, idx);
    extend(&mut sig, &auth);
    sig
}

pub fn root_from_auth(
    p: &Params,
    leaf: &[u8],
    auth: &[u8],
    idx: u32,
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
) -> Vec<u8> {
    let n = p.n;
    let mut node = Vec::new();
    extend(&mut node, leaf);
    let mut ti = idx;
    let mut k: usize = 0;
    while k < p.hp {
        if (idx >> k) & 1 == 0 {
            ti /= 2;
            node = tree_hash(
                p,
                pk_seed,
                layer,
                tree,
                (k + 1) as u32,
                ti,
                &node,
                &auth[k * n..(k + 1) * n],
            );
        } else {
            ti = (ti - 1) / 2;
            node = tree_hash(
                p,
                pk_seed,
                layer,
                tree,
                (k + 1) as u32,
                ti,
                &auth[k * n..(k + 1) * n],
                &node,
            );
        }
        k += 1;
    }
    node
}

pub fn xmss_pk_from_sig(
    p: &Params,
    idx: u32,
    sig: &[u8],
    m: &[u8],
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
) -> Vec<u8> {
    let wb = wots_bytes(p);
    let leaf = wots_pk_from_sig(p, &sig[0..wb], m, pk_seed, layer, tree, idx);
    root_from_auth(
        p,
        &leaf,
        &sig[wb..wb + p.hp * p.n],
        idx,
        pk_seed,
        layer,
        tree,
    )
}

pub fn path_at(p: &Params, idx_tree: u64, idx_leaf: u32, j: usize) -> (u64, u32) {
    if j == 0 {
        (idx_tree, idx_leaf)
    } else {
        let t = idx_tree >> (j * p.hp - p.hp);
        let leaf = (t & ((1u64 << p.hp) - 1)) as u32;
        let tree = if j * p.hp >= 64 {
            0
        } else {
            idx_tree >> (j * p.hp)
        };
        (tree, leaf)
    }
}

pub fn ht_sign(
    p: &Params,
    m: &[u8],
    sk_seed: &[u8],
    pk_seed: &[u8],
    idx_tree: u64,
    idx_leaf: u32,
) -> Vec<u8> {
    let mut sig = Vec::new();
    let mut root = Vec::new();
    extend(&mut root, m);
    let mut j: usize = 0;
    while j < p.d {
        let (tree, leaf) = path_at(p, idx_tree, idx_leaf, j);
        let s = xmss_sign(p, &root, sk_seed, leaf, pk_seed, j as u32, tree);
        if j + 1 < p.d {
            root = xmss_pk_from_sig(p, leaf, &s, &root, pk_seed, j as u32, tree);
        }
        extend(&mut sig, &s);
        j += 1;
    }
    sig
}

pub fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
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

pub fn ht_verify(
    p: &Params,
    m: &[u8],
    sig: &[u8],
    pk_seed: &[u8],
    idx_tree: u64,
    idx_leaf: u32,
    pk_root: &[u8],
) -> bool {
    let xb = xmss_bytes(p);
    let mut node = Vec::new();
    extend(&mut node, m);
    let mut j: usize = 0;
    while j < p.d {
        let (tree, leaf) = path_at(p, idx_tree, idx_leaf, j);
        node = xmss_pk_from_sig(
            p,
            leaf,
            &sig[j * xb..(j + 1) * xb],
            &node,
            pk_seed,
            j as u32,
            tree,
        );
        j += 1;
    }
    bytes_eq(&node, pk_root)
}

pub fn fors_prf_adrs(tree: u64, keypair: u32, idx: u32) -> [u8; 32] {
    let mut a = new_adrs(0, tree, FORS_PRF);
    set_keypair(&mut a, keypair);
    set_tree_index(&mut a, idx);
    a
}

pub fn fors_tree_adrs(tree: u64, keypair: u32, z: u32, i: u32) -> [u8; 32] {
    let mut a = new_adrs(0, tree, FORS_TREE);
    set_keypair(&mut a, keypair);
    set_tree_height(&mut a, z);
    set_tree_index(&mut a, i);
    a
}

pub fn fors_skgen(
    p: &Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    tree: u64,
    keypair: u32,
    idx: u32,
) -> Vec<u8> {
    prf(p.n, pk_seed, sk_seed, &fors_prf_adrs(tree, keypair, idx))
}

pub fn fors_leaf(
    p: &Params,
    sk: &[u8],
    pk_seed: &[u8],
    tree: u64,
    keypair: u32,
    idx: u32,
) -> Vec<u8> {
    thash(p.n, pk_seed, &fors_tree_adrs(tree, keypair, 0, idx), sk)
}

pub fn fors_root_auth(
    p: &Params,
    leaves: &[u8],
    pk_seed: &[u8],
    tree: u64,
    keypair: u32,
    t: u32,
    idx: u32,
) -> (Vec<u8>, Vec<u8>) {
    let n = p.n;
    let mut level = Vec::new();
    extend(&mut level, leaves);
    let mut auth = Vec::new();
    let mut count: usize = 1usize << p.a;
    let mut z: u32 = 0;
    let mut pos: usize = idx as usize;
    while z < p.a as u32 {
        let sib = pos ^ 1;
        extend(&mut auth, &level[sib * n..(sib + 1) * n]);
        let mut next = Vec::new();
        let mut i: usize = 0;
        let base = (t as usize) << (p.a - (z as usize) - 1);
        while i < count / 2 {
            let a = fors_tree_adrs(tree, keypair, z + 1, (base + i) as u32);
            let node = hash2(
                n,
                pk_seed,
                &a,
                &level[2 * i * n..(2 * i + 1) * n],
                &level[(2 * i + 1) * n..(2 * i + 2) * n],
            );
            extend(&mut next, &node);
            i += 1;
        }
        level = next;
        count /= 2;
        pos /= 2;
        z += 1;
    }
    (level, auth)
}

pub fn fors_sign(
    p: &Params,
    md: &[u8],
    sk_seed: &[u8],
    pk_seed: &[u8],
    tree: u64,
    keypair: u32,
) -> Vec<u8> {
    let indices = base_2b(md, p.a, p.k);
    let mut sig = Vec::new();
    let mut i: usize = 0;
    while i < p.k {
        let mut leaves = Vec::new();
        let mut j: u32 = 0;
        while j < (1u32 << p.a) {
            let g = ((i as u32) << p.a) + j;
            let sk = fors_skgen(p, sk_seed, pk_seed, tree, keypair, g);
            let lf = fors_leaf(p, &sk, pk_seed, tree, keypair, g);
            extend(&mut leaves, &lf);
            j += 1;
        }
        let g = ((i as u32) << p.a) + indices[i];
        let sk = fors_skgen(p, sk_seed, pk_seed, tree, keypair, g);
        extend(&mut sig, &sk);
        let (_root, auth) =
            fors_root_auth(p, &leaves, pk_seed, tree, keypair, i as u32, indices[i]);
        extend(&mut sig, &auth);
        i += 1;
    }
    sig
}

pub fn fors_pk_from_roots(
    p: &Params,
    roots: &[u8],
    pk_seed: &[u8],
    tree: u64,
    keypair: u32,
) -> Vec<u8> {
    let mut a = new_adrs(0, tree, FORS_ROOTS);
    set_keypair(&mut a, keypair);
    thash(p.n, pk_seed, &a, roots)
}

pub fn fors_pk_from_sig(
    p: &Params,
    sig: &[u8],
    md: &[u8],
    pk_seed: &[u8],
    tree: u64,
    keypair: u32,
) -> Vec<u8> {
    let n = p.n;
    let indices = base_2b(md, p.a, p.k);
    let mut roots = Vec::new();
    let mut i: usize = 0;
    while i < p.k {
        let off = i * (p.a + 1) * n;
        let g = ((i as u32) << p.a) + indices[i];
        let mut node = fors_leaf(p, &sig[off..off + n], pk_seed, tree, keypair, g);
        let mut ti = g;
        let mut j: usize = 0;
        while j < p.a {
            let au = &sig[off + (j + 1) * n..off + (j + 2) * n];
            if (indices[i] >> j) & 1 == 0 {
                ti /= 2;
                let a = fors_tree_adrs(tree, keypair, (j + 1) as u32, ti);
                node = hash2(n, pk_seed, &a, &node, au);
            } else {
                ti = (ti - 1) / 2;
                let a = fors_tree_adrs(tree, keypair, (j + 1) as u32, ti);
                node = hash2(n, pk_seed, &a, au, &node);
            }
            j += 1;
        }
        extend(&mut roots, &node);
        i += 1;
    }
    fors_pk_from_roots(p, &roots, pk_seed, tree, keypair)
}

pub fn slh_keygen_internal(
    p: &Params,
    sk_seed: &[u8],
    sk_prf: &[u8],
    pk_seed: &[u8],
) -> (Vec<u8>, Vec<u8>) {
    let leaves = xmss_leaves(p, sk_seed, pk_seed, (p.d - 1) as u32, 0);
    let (root, _auth) = xmss_root_auth(p, &leaves, pk_seed, (p.d - 1) as u32, 0, 0);
    let mut sk = Vec::new();
    extend(&mut sk, sk_seed);
    extend(&mut sk, sk_prf);
    extend(&mut sk, pk_seed);
    extend(&mut sk, &root);
    let mut pk = Vec::new();
    extend(&mut pk, pk_seed);
    extend(&mut pk, &root);
    (sk, pk)
}

pub fn slh_sign_with_r(p: &Params, m: &[u8], sk: &[u8], r: &[u8]) -> Vec<u8> {
    let n = p.n;
    let sk_seed = &sk[0..n];
    let pk_seed = &sk[2 * n..3 * n];
    let pk_root = &sk[3 * n..4 * n];
    let digest = h_msg(p, r, pk_seed, pk_root, m);
    let (md, idx_tree, idx_leaf) = split_digest(p, &digest);
    let mut sig = Vec::new();
    extend(&mut sig, r);
    let sf = fors_sign(p, &md, sk_seed, pk_seed, idx_tree, idx_leaf);
    let pk_fors = fors_pk_from_sig(p, &sf, &md, pk_seed, idx_tree, idx_leaf);
    extend(&mut sig, &sf);
    let sh = ht_sign(p, &pk_fors, sk_seed, pk_seed, idx_tree, idx_leaf);
    extend(&mut sig, &sh);
    sig
}

pub fn slh_sign_internal(p: &Params, m: &[u8], sk: &[u8], addrnd: &[u8]) -> Vec<u8> {
    let n = p.n;
    let r = prf_msg(n, &sk[n..2 * n], addrnd, m);
    slh_sign_with_r(p, m, sk, &r)
}

pub fn slh_verify_internal(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
    let n = p.n;
    if sig.len() != sig_bytes(p) || pk.len() != 2 * n {
        return false;
    }
    let pk_seed = &pk[0..n];
    let pk_root = &pk[n..2 * n];
    let r = &sig[0..n];
    let fb = fors_bytes(p);
    let digest = h_msg(p, r, pk_seed, pk_root, m);
    let (md, idx_tree, idx_leaf) = split_digest(p, &digest);
    let pk_fors = fors_pk_from_sig(p, &sig[n..n + fb], &md, pk_seed, idx_tree, idx_leaf);
    ht_verify(
        p,
        &pk_fors,
        &sig[n + fb..],
        pk_seed,
        idx_tree,
        idx_leaf,
        pk_root,
    )
}

pub fn slh_sign(p: &Params, m: &[u8], ctx: &[u8], sk: &[u8], addrnd: &[u8]) -> Option<Vec<u8>> {
    match pure_message(m, ctx) {
        Ok(mp) => Some(slh_sign_internal(p, &mp, sk, addrnd)),
        Err(_) => None,
    }
}

pub fn slh_verify(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool {
    match pure_message(m, ctx) {
        Ok(mp) => slh_verify_internal(p, &mp, sig, pk),
        Err(_) => false,
    }
}
