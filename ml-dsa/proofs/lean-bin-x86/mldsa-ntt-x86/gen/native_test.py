#!/usr/bin/env python3
"""Run the fixture's exact mldsa_ntt_butterfly bytes natively and compare against
a FIPS 204 Python reference."""
import ctypes, mmap, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elfinfo import load_elf

Q = 8380417
QINV = 58728449  # q^-1 mod 2^32 (signed i32)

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

def main():
    elf = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 10000
    info = load_elf(elf)
    code = info['code']
    buf = mmap.mmap(-1, 4096, prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
    buf.write(code)
    fn_addr = ctypes.addressof(ctypes.c_char.from_buffer(buf))
    fn = ctypes.CFUNCTYPE(ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
                          ctypes.POINTER(ctypes.c_int32))(fn_addr)

    rng = random.Random(0x204_8380417)
    edge = [
        (0, 0, 0),
        (1, 1, 1753),
        (Q - 1, Q - 1, 1753),
        (-Q + 1, Q - 1, -1753),
        (0x7fffffff, 0x7fffffff, 0x7fffffff),
        (-0x80000000, -0x80000000, -0x80000000),
        (4 * Q, -4 * Q, 25847),
    ]
    out = (ctypes.c_int32 * 2)()
    for u, v, z in edge + [(rng.randint(-8 * Q, 8 * Q), rng.randint(-8 * Q, 8 * Q), rng.randint(-Q, Q)) for _ in range(n)]:
        ret = fn(u, v, z, out)
        hi, lo, red = butterfly_ref(u, v, z)
        assert (out[0], out[1], ret) == (hi, lo, red), (
            f"mismatch for ({u}, {v}, {z}): got ({out[0]}, {out[1]}, {ret}), expected ({hi}, {lo}, {red})"
        )
    print(f"native_test: {len(edge) + n} cases matched reference")

if __name__ == '__main__':
    main()
