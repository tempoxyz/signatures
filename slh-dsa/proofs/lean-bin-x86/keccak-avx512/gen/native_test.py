#!/usr/bin/env python3
"""Run the fixture's exact slhdsa::shake256::stream_x86::absorb bytes natively and compare with
a FIPS 202 Keccak reference in Python.

The code and .rodata bytes are copied from the ELF into fresh anonymous pages mapped at their
link-time addresses (the binary is static non-PIE and the code addresses the .rodata
RIP-relatively), then the function is called through ctypes on (state, blocks) pairs.
Usage: python3 -I gen/native_test.py <elf> [random-count]
"""
import ctypes, mmap, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elfinfo import load_elf

M = (1 << 64) - 1
RATE = 136  # SHAKE256 rate in bytes = 1088 bits

ROT = [0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14]

def rc_table():
    def rc(t):
        if t % 255 == 0:
            return 1
        r = [1,0,0,0,0,0,0,0]
        for _ in range(t % 255):
            r = [0] + r
            r[0] ^= r[8]; r[4] ^= r[8]; r[5] ^= r[8]; r[6] ^= r[8]
            r = r[:8]
        return r[0]
    out = []
    for i in range(24):
        v = 0
        for j in range(7):
            v |= rc(j + 7 * i) << ((1 << j) - 1)
        out.append(v)
    return out

RC = rc_table()

def rotl(x, n):
    n %= 64
    return ((x << n) | (x >> (64 - n))) & M if n else x

def keccak_f(a):
    a = list(a)
    for r in range(24):
        c = [a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20] for x in range(5)]
        d = [c[(x-1)%5] ^ rotl(c[(x+1)%5], 1) for x in range(5)]
        a = [a[i] ^ d[i%5] for i in range(25)]
        b = [0]*25
        for x in range(5):
            for y in range(5):
                b[y + 5*((2*x+3*y)%5)] = rotl(a[x+5*y], ROT[x+5*y])
        a = [b[i] ^ ((~b[(i%5+1)%5 + 5*(i//5)] & M) & b[(i%5+2)%5 + 5*(i//5)]) for i in range(25)]
        a[0] ^= RC[r]
    return a

def absorb_ref(state, blocks_bytes):
    """Reference absorb: XOR each 136-byte block into the rate lanes and permute."""
    s = list(state)
    off = 0
    while off + RATE <= len(blocks_bytes):
        block = blocks_bytes[off:off+RATE]
        for i in range(17):  # 17 rate lanes = 136 bytes
            word = int.from_bytes(block[8*i:8*i+8], 'little')
            s[i] ^= word
        s = keccak_f(s)
        off += RATE
    return s

def selftest():
    assert RC[0] == 1 and RC[23] == 0x8000000080008008
    z = keccak_f([0]*25)
    assert z[0] == 0xF1258F7940E1DDE7, hex(z[0])
    # Test absorb_ref with one block of zeros
    s = absorb_ref([0]*25, bytes(RATE))
    assert s == keccak_f([0]*25)  # XOR of zeros is identity, then permute
    # Test absorb with known bytes
    s2 = absorb_ref([0]*25, bytes(range(RATE)))
    expected = list(range(17))
    expected = [int.from_bytes(bytes(range(8*i, 8*i+8)), 'little') for i in range(17)]
    state_xored = expected + [0]*8
    assert s2 == keccak_f(state_xored)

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
    # absorb(s: *mut u64, blocks: *const u8, blocks_len: usize) — Rust &[u8] = (ptr, len)
    fn = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t)(info['sym_addr'])
    return fn

def main():
    elf = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    selftest()
    fn = load(load_elf(elf))
    rng = random.Random(0x6b656363616b)
    G = 0xA5A5A5A5A5A5A5A5

    cases = []
    # 0 blocks
    cases.append(([0]*25, b''))
    # 1 block of zeros
    cases.append(([0]*25, bytes(RATE)))
    # 1 block of sequential bytes
    cases.append(([0]*25, bytes(range(RATE))))
    # 2 blocks
    cases.append(([0]*25, bytes(range(RATE)) + bytes(range(RATE))))
    # 3 blocks with nonzero initial state
    cases.append(([rng.getrandbits(64) for _ in range(25)],
                  bytes([rng.getrandbits(8) for _ in range(3*RATE)])))
    # Random cases
    for _ in range(n):
        nblocks = rng.randint(0, 5)
        state = [rng.getrandbits(64) for _ in range(25)]
        blocks = bytes([rng.getrandbits(8) for _ in range(nblocks * RATE)])
        cases.append((state, blocks))

    for i, (state, blocks) in enumerate(cases):
        buf = (ctypes.c_uint64 * 27)(G, *state, G)
        blk = (ctypes.c_ubyte * len(blocks))(*blocks) if blocks else (ctypes.c_ubyte * 0)()
        fn(ctypes.addressof(buf) + 8, ctypes.addressof(blk), len(blocks))
        got = list(buf)[1:26]
        expected = absorb_ref(state, blocks)
        if got != expected or buf[0] != G or buf[26] != G:
            print('MISMATCH case %d (nblocks=%d)' % (i, len(blocks) // RATE))
            for j in range(25):
                if got[j] != expected[j]:
                    print('  lane %d: got %016x expected %016x' % (j, got[j], expected[j]))
            return 1

    print('native_test: %d cases match the FIPS 202 absorb reference' % len(cases))
    return 0

if __name__ == '__main__':
    sys.exit(main())
