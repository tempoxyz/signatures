#!/usr/bin/env python3
"""Run all 6 exported ML-DSA ELF kernels natively and compare against FIPS 204 Python references."""
import ctypes, mmap, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elfinfo import load_elf

Q = 8380417
QINV = 58728449
TWO_GAMMA2_44 = 190464
TWO_GAMMA2_6587 = 523776
GAMMA2_44 = TWO_GAMMA2_44 // 2
GAMMA2_6587 = TWO_GAMMA2_6587 // 2
POW2D = 1 << 13

def u32(x): return x & 0xffffffff
def s32(x):
    x &= 0xffffffff
    return x - 0x100000000 if x >= 0x80000000 else x
def s64(x):
    x &= 0xffffffffffffffff
    return x - 0x10000000000000000 if x >= 0x8000000000000000 else x

def montgomery_reduce(a):
    t = s32(s32(a) * QINV)
    return s32(s64(a - t * Q) >> 32)

def reduce32(a):
    t = s32(a + (1 << 22)) >> 23
    return s32(a - t * Q)

def butterfly_ref(u, v, zeta):
    t = montgomery_reduce(s64(zeta * v))
    hi = s32(u + t)
    lo = s32(u - t)
    return hi, lo, reduce32(hi)

def high_bits_44_ref(x):
    a1 = u32(x + 127) >> 7
    r1 = u32(u32(a1 * 11275) + (1 << 23)) >> 24
    wrap = u32(s32(u32(43 - r1)) >> 31)
    return r1 ^ (wrap & r1)

def high_bits_6587_ref(x):
    a1 = u32(x + 127) >> 7
    r1 = u32(u32(a1 * 1025) + (1 << 21)) >> 22
    return r1 & 15

def use_hint_44_ref(h, r):
    r1 = high_bits_44_ref(r)
    r0 = u32(r - u32(r1 * TWO_GAMMA2_44))
    neg = u32(s32(r0) >> 31)
    r0 = u32(r0 + (neg & Q))
    hinted = h & 1
    up = 1 if u32(r0 - 1) < GAMMA2_44 else 0
    moved = u32(r1 + u32(hinted * u32(up + u32(u32(1 - up) * 43))))
    return u32(moved - u32(44 * (1 if moved >= 44 else 0)))

def use_hint_6587_ref(h, r):
    r1 = high_bits_6587_ref(r)
    r0 = u32(r - u32(r1 * TWO_GAMMA2_6587))
    neg = u32(s32(r0) >> 31)
    r0 = u32(r0 + (neg & Q))
    hinted = h & 1
    up = 1 if u32(r0 - 1) < GAMMA2_6587 else 0
    moved = u32(r1 + u32(hinted * u32(up + u32(u32(1 - up) * 15))))
    return u32(moved - u32(16 * (1 if moved >= 16 else 0)))

def mod_plus_minus_ref(x):
    raw_mod = x & (POW2D - 1)
    if raw_mod <= (POW2D >> 1):
        return raw_mod
    return u32(raw_mod + Q - POW2D)

def power2round_ref(x):
    r1 = u32(x + (1 << 12) - 1) >> 13
    r0 = u32(x - u32(r1 << 13))
    neg = u32(s32(r0) >> 31)
    r0c = u32(r0 + (neg & Q))
    return (r0c << 32) | r1

def norm_reaches_ref(x, bound):
    upper = u32(Q - bound + 1)
    return u32(bound - 1 - x) & u32(x - upper)

def elem_infinity_norm_ref(x):
    return x if x <= (Q - 1) // 2 else u32(Q - x)

def fips204_decompose_ref(r, two_gamma2):
    # FIPS 204 Algorithm 36 (canonical r in [0, Q))
    gamma2 = two_gamma2 // 2
    r_plus = r % Q
    r0_raw = r_plus % two_gamma2
    r0_signed = r0_raw if r0_raw <= gamma2 else r0_raw - two_gamma2
    if r_plus - r0_signed == Q - 1:
        r1 = 0
        r0_signed -= 1
    else:
        r1 = (r_plus - r0_signed) // two_gamma2
    r0 = r0_signed if r0_signed >= 0 else r0_signed + Q
    return (r0 << 32) | r1

def load_fn(code, ctype):
    buf = mmap.mmap(-1, 4096, prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
    buf.write(code)
    addr = ctypes.addressof(ctypes.c_char.from_buffer(buf))
    return buf, ctype(addr)

def main():
    elf = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 10000
    info = load_elf(elf)
    syms = info['symbols']

    b1, fn_bf = load_fn(syms['mldsa_butterfly']['code'],
                        ctypes.CFUNCTYPE(ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
                                         ctypes.POINTER(ctypes.c_int32)))
    b2, fn_hb44 = load_fn(syms['mldsa_high_bits_44']['code'], ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32))
    b3, fn_hb6587 = load_fn(syms['mldsa_high_bits_6587']['code'], ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32))
    b4, fn_uh44 = load_fn(syms['mldsa_use_hint_44']['code'], ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32))
    b5, fn_uh6587 = load_fn(syms['mldsa_use_hint_6587']['code'], ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32))
    b6, fn_mpm = load_fn(syms['mldsa_mod_plus_minus']['code'], ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32))
    b7, fn_p2r = load_fn(syms['mldsa_power2round']['code'], ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_uint32))
    b8, fn_nr = load_fn(syms['mldsa_norm_reaches']['code'], ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32))
    b9, fn_inorm = load_fn(syms['mldsa_elem_infinity_norm']['code'], ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32))
    b10, fn_dec44 = load_fn(syms['mldsa_elem_decompose_44']['code'], ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_uint32))
    b11, fn_dec6587 = load_fn(syms['mldsa_elem_decompose_65_87']['code'], ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_uint32))
    _keepalive = (b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11)

    rng = random.Random(0x204_8380417)
    edge_bf = [
        (0, 0, 0), (1, 1, 1753), (Q - 1, Q - 1, 1753), (-Q + 1, Q - 1, -1753),
        (0x7fffffff, 0x7fffffff, 0x7fffffff), (-0x80000000, -0x80000000, -0x80000000),
        (4 * Q, -4 * Q, 25847),
    ]
    out = (ctypes.c_int32 * 2)()
    for u, v, z in edge_bf + [(rng.randint(-8 * Q, 8 * Q), rng.randint(-8 * Q, 8 * Q), rng.randint(-Q, Q)) for _ in range(n)]:
        ret = fn_bf(u, v, z, out)
        assert (out[0], out[1], ret) == butterfly_ref(u, v, z)

    edge_u32 = [0, 1, 127, 128, GAMMA2_44 - 1, GAMMA2_44, GAMMA2_44 + 1,
                GAMMA2_6587 - 1, GAMMA2_6587, GAMMA2_6587 + 1,
                Q - 2, Q - 1, Q, 0x7fffffff, 0xffffffff]
    samples = edge_u32 + [rng.randint(0, Q - 1) for _ in range(n)] + [rng.randint(0, 0xffffffff) for _ in range(1000)]
    for x in samples:
        assert fn_hb44(x) == high_bits_44_ref(x), f"hb44 mismatch at {x}"
        assert fn_hb6587(x) == high_bits_6587_ref(x), f"hb6587 mismatch at {x}"

    for x in samples:
        for h in (0, 1, 2, 3, 0xffffffff):
            assert fn_uh44(h, x) == use_hint_44_ref(h, x), f"uh44 mismatch at ({h}, {x})"
            assert fn_uh6587(h, x) == use_hint_6587_ref(h, x), f"uh6587 mismatch at ({h}, {x})"

    for x in list(range(POW2D)) + samples:
        assert fn_mpm(x) == mod_plus_minus_ref(x), f"mpm mismatch at {x}"

    canonical_samples = [x for x in samples if x < Q] + [
        0, 1, 4095, 4096, 4097, 8191, 8192,
        GAMMA2_44 - 1, GAMMA2_44, GAMMA2_44 + 1, TWO_GAMMA2_44 - 1, TWO_GAMMA2_44,
        GAMMA2_6587 - 1, GAMMA2_6587, GAMMA2_6587 + 1, TWO_GAMMA2_6587 - 1, TWO_GAMMA2_6587,
        (Q - 1) // 2 - 1, (Q - 1) // 2, (Q - 1) // 2 + 1,
        Q - GAMMA2_44 - 1, Q - GAMMA2_44, Q - GAMMA2_6587 - 1, Q - GAMMA2_6587,
        Q - 4097, Q - 4096, Q - 4095, Q - 2, Q - 1,
    ]
    for x in canonical_samples:
        assert fn_p2r(x) == power2round_ref(x), f"p2r mismatch at {x}"
        assert fn_dec44(x) == fips204_decompose_ref(x, TWO_GAMMA2_44), f"dec44 mismatch at {x}"
        assert fn_dec6587(x) == fips204_decompose_ref(x, TWO_GAMMA2_6587), f"dec6587 mismatch at {x}"
        # Also check agreement with fast HighBits on canonical field elements:
        assert (fn_dec44(x) & 0xffffffff) == fn_hb44(x), f"dec44.r1 != hb44 at {x}"
        assert (fn_dec6587(x) & 0xffffffff) == fn_hb6587(x), f"dec6587.r1 != hb6587 at {x}"
    for x in samples:
        assert fn_inorm(x) == elem_infinity_norm_ref(x), f"inorm mismatch at {x}"
        for b in (1, 131072 - 78, 95232 - 78, 261888 - 196, Q // 2):
            assert fn_nr(x, b) == norm_reaches_ref(x, b), f"nr mismatch at ({x}, {b})"

    total = (len(edge_bf) + n + 2 * len(samples) + 2 * 5 * len(samples) + POW2D + len(samples)
             + 3 * len(canonical_samples) + 6 * len(samples))
    print(f"native_test: 11 kernels, {total} cases matched FIPS 204 reference")

if __name__ == '__main__':
    main()
