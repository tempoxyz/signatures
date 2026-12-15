#!/usr/bin/env python3
"""Run the RustCrypto slh-dsa fixture's exact slhdsa_rustcrypto_sk_ct_eq bytes natively and
compare against the Python reference specification for 64-byte SigningKey<Shake128s> equality.

Usage: python3 -I gen/native_test.py <elf> [random-count]
"""
import ctypes, mmap, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elfinfo import load_elf

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_long]
libc.mprotect.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
MAP_FIXED_NOREPLACE = 0x100000


def load(info):
    page = 4096
    lo = info['sym_addr'] & ~(page - 1)
    hi = (info['sym_addr'] + len(info['code']) + page - 1) & ~(page - 1)
    p = libc.mmap(lo, hi - lo, mmap.PROT_READ | mmap.PROT_WRITE,
                  mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0)
    if p != lo:
        raise OSError(ctypes.get_errno(), 'mmap at %#x failed (got %r)' % (lo, p))
    ctypes.memmove(info['sym_addr'], info['code'], len(info['code']))
    if libc.mprotect(lo, hi - lo, mmap.PROT_READ | mmap.PROT_EXEC) != 0:
        raise OSError(ctypes.get_errno(), 'mprotect failed')
    return ctypes.CFUNCTYPE(ctypes.c_uint8, ctypes.c_void_p, ctypes.c_void_p)(info['sym_addr'])


def main():
    elf = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    f = load(load_elf(elf))
    rng = random.Random(0x534c48445341)

    cases = [
        (bytes(64), bytes(64)),
        (bytes([0xff] * 64), bytes([0xff] * 64)),
        (bytes(range(64)), bytes(range(64))),
        (bytes(64), bytes([0xff] * 64)),
    ]
    # Single-bit flip at every one of the 512 bit positions in SigningKey<Shake128s>
    base_key = bytes(rng.getrandbits(8) for _ in range(64))
    cases.append((base_key, base_key))
    for bit in range(512):
        mod = bytearray(base_key)
        mod[bit // 8] ^= 1 << (bit % 8)
        cases.append((base_key, bytes(mod)))
        cases.append((bytes(mod), base_key))
    # Random equal and unequal pairs
    for _ in range(n):
        a = bytes(rng.getrandbits(8) for _ in range(64))
        cases.append((a, a))
        b = bytes(rng.getrandbits(8) for _ in range(64))
        cases.append((a, b))

    G = b'\xA5' * 8
    for idx, (a, b) in enumerate(cases):
        ba = ctypes.create_string_buffer(G + a + G, 80)
        bb = ctypes.create_string_buffer(G + b + G, 80)
        got = f(ctypes.addressof(ba) + 8, ctypes.addressof(bb) + 8)
        want = 1 if a == b else 0
        if got != want or ba.raw != G + a + G or bb.raw != G + b + G:
            print('MISMATCH case', idx, 'got', got, 'want', want)
            return 1
    print('native_test: %d cases (incl. all 512 single-bit flips) match SigningKey<Shake128s>::ct_eq spec' % len(cases))
    return 0


if __name__ == '__main__':
    sys.exit(main())
