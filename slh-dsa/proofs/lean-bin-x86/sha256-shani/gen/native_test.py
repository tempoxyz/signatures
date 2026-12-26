#!/usr/bin/env python3
"""Run the fixture's exact rust_pq_sha256_compress bytes natively and compare with a
reference SHA-256 compression function written from FIPS 180-4 in Python.

The code and .rodata bytes are copied from the ELF into fresh anonymous pages mapped at their
link-time addresses (the binary is static non-PIE and the code addresses the round constants
and the shuffle mask RIP-relatively), then the function is called through ctypes on an
8-word state buffer and a 64-byte block. The reference is cross-checked against hashlib.
Requires a CPU with the SHA extensions (fails, never skips, without them).
Usage: python3 -I gen/native_test.py <elf> [random-count]
"""
import ctypes, hashlib, mmap, os, random, struct, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elfinfo import load_elf

M = 0xffffffff

def _primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % p for p in out if p * p <= k):
            out.append(k)
        k += 1
    return out

def _icbrt(n):
    x = int(round(n ** (1 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x

def _isqrt(n):
    import math
    return math.isqrt(n)

# FIPS 180-4 4.2.2: first 32 bits of the fractional parts of the cube roots of the first 64 primes
K = [_icbrt(p << 96) & M for p in _primes(64)]
# FIPS 180-4 5.3.3: first 32 bits of the fractional parts of the square roots of the first 8 primes
IV = [_isqrt(p << 64) & M for p in _primes(8)]

def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M

def compress(st, block):
    w = list(struct.unpack('>16I', block))
    for t in range(16, 64):
        s0 = rotr(w[t - 15], 7) ^ rotr(w[t - 15], 18) ^ (w[t - 15] >> 3)
        s1 = rotr(w[t - 2], 17) ^ rotr(w[t - 2], 19) ^ (w[t - 2] >> 10)
        w.append((s1 + w[t - 7] + s0 + w[t - 16]) & M)
    a, b, c, d, e, f, g, h = st
    for t in range(64):
        t1 = (h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + K[t] + w[t]) & M
        t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) & M
        a, b, c, d, e, f, g, h = (t1 + t2) & M, a, b, c, (d + t1) & M, e, f, g
    return [(x + y) & M for x, y in zip(st, [a, b, c, d, e, f, g, h])]

def selftest():
    assert K[0] == 0x428a2f98 and K[63] == 0xc67178f2
    assert IV[0] == 0x6a09e667 and IV[7] == 0x5be0cd19
    rng = random.Random(1)
    for n in [0, 3, 55]:
        msg = bytes(rng.getrandbits(8) for _ in range(n))
        blk = msg + b'\x80' + b'\0' * (55 - n) + struct.pack('>Q', 8 * n)
        assert struct.pack('>8I', *compress(IV, blk)) == hashlib.sha256(msg).digest()

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_long]
libc.mprotect.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
MAP_FIXED_NOREPLACE = 0x100000

def load(info):
    page = 4096
    lo = min(info['rodata_addr'], info['sym_addr']) & ~(page - 1)
    hi = (max(info['rodata_addr'] + len(info['rodata']), info['sym_addr'] + len(info['code'])) + page - 1) & ~(page - 1)
    p = libc.mmap(lo, hi - lo, mmap.PROT_READ | mmap.PROT_WRITE,
                  mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0)
    if p != lo:
        raise OSError(ctypes.get_errno(), 'mmap at %#x failed (got %r)' % (lo, p))
    ctypes.memmove(info['rodata_addr'], info['rodata'], len(info['rodata']))
    ctypes.memmove(info['sym_addr'], info['code'], len(info['code']))
    if libc.mprotect(lo, hi - lo, mmap.PROT_READ | mmap.PROT_EXEC) != 0:
        raise OSError(ctypes.get_errno(), 'mprotect failed')
    return ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p)(info['sym_addr'])

def has_sha():
    try:
        flags = open('/proc/cpuinfo').read()
    except OSError:
        return False
    return ' sha_ni' in flags and ' ssse3' in flags and ' sse4_1' in flags

def main():
    elf = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    selftest()
    if not has_sha():
        print('native_test: CPU lacks sha_ni/ssse3/sse4_1; cannot run the code')
        return 1
    f = load(load_elf(elf))
    rng = random.Random(0x736861323536)
    cases = [(IV, b'\0' * 64), ([0] * 8, b'\0' * 64), ([M] * 8, b'\xff' * 64),
             (IV, bytes(range(64))), ([1 << i for i in range(8)], bytes(64 - i for i in range(64)))]
    cases += [([rng.getrandbits(32) for _ in range(8)], bytes(rng.getrandbits(8) for _ in range(64)))
              for _ in range(n)]
    G = 0xA5A5A5A5
    for i, (st, blk) in enumerate(cases):
        buf = (ctypes.c_uint32 * 10)(G, *st, G)
        bb = (ctypes.c_uint8 * 66)(0x5a, *blk, 0x5a)
        f(ctypes.addressof(buf) + 4, ctypes.addressof(bb) + 1)
        got = list(buf)[1:9]
        if got != compress(st, blk) or buf[0] != G or buf[9] != G or bytes(bb)[1:65] != blk:
            print('MISMATCH case', i)
            return 1
    # hash a multi-block message through the code and compare with hashlib
    msg = bytes(rng.getrandbits(8) for _ in range(1000))
    padded = msg + b'\x80' + b'\0' * ((55 - len(msg)) % 64) + struct.pack('>Q', 8 * len(msg))
    buf = (ctypes.c_uint32 * 8)(*IV)
    for o in range(0, len(padded), 64):
        bb = (ctypes.c_uint8 * 64)(*padded[o:o + 64])
        f(ctypes.addressof(buf), ctypes.addressof(bb))
    if struct.pack('>8I', *buf) != hashlib.sha256(msg).digest():
        print('MISMATCH hashlib chained')
        return 1
    print('native_test: %d compressions + a %d-block message match the FIPS 180-4 reference and hashlib'
          % (len(cases), len(padded) // 64))
    return 0

if __name__ == '__main__':
    sys.exit(main())
