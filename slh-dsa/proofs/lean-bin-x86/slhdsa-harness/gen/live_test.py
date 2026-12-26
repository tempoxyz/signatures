#!/usr/bin/env python3
"""Live stdin/stdout test of the freestanding x86-64 SLH-DSA harness ELF.

Runs the ELF (one process per operation) on NIST ACVP vectors from ../../vectors for
SLH-DSA-SHAKE-128s/f and SLH-DSA-SHA2-128s/f: keyGen (all cases), sigGen (external, pure
interface; the first cases of each group), sigVer (external interface, all cases, both
accepted and rejected ones), plus a keygen -> sign -> verify round trip with tampered
signature / message / context rejection. Usage:
    python3 -I gen/live_test.py <elf> <vectors-dir> [--quick]
Exit status 0 iff every case passes.
"""
import json, os, subprocess, sys

SETS = [('shake-128s', 6, 16), ('shake-128f', 7, 16), ('sha2-128s', 0, 16), ('sha2-128f', 1, 16)]


def run(elf, op, idx, payload):
    r = subprocess.run([elf], input=bytes([op, idx]) + payload, capture_output=True, timeout=600)
    return r.returncode, r.stdout


def main():
    elf, vdir = sys.argv[1], sys.argv[2]
    quick = '--quick' in sys.argv[3:]
    fails, total = [], 0

    def check(name, ok):
        nonlocal total
        total += 1
        if not ok:
            fails.append(name)

    for setname, idx, n in SETS:
        v = json.load(open(os.path.join(vdir, 'slh-dsa-%s.json' % setname)))
        counts = [0, 0, 0]
        for g in v['keyGen']:
            for t in g['tests']:
                seeds = bytes.fromhex(t['skSeed'] + t['skPrf'] + t['pkSeed'])
                rc, out = run(elf, 0, idx, seeds)
                check('%s keyGen tcId %s' % (setname, t['tcId']),
                      rc == 0 and out == bytes.fromhex(t['sk'] + t['pk']))
                counts[0] += 1
        for g in v['sigGen']:
            if g['signatureInterface'] != 'external' or g['preHash'] != 'pure':
                continue
            det = g['deterministic'] in (True, 'True')
            for t in g['tests'][: (1 if quick else 2)]:
                sk = bytes.fromhex(t['sk'])
                rnd = sk[2 * n:3 * n] if det else bytes.fromhex(t['additionalRandomness'])
                ctx = bytes.fromhex(t['context'])
                msg = bytes.fromhex(t['message'])
                rc, out = run(elf, 1, idx, sk + rnd + bytes([len(ctx)]) + ctx + msg)
                check('%s sigGen tcId %s' % (setname, t['tcId']),
                      rc == 0 and out == bytes.fromhex(t['signature']))
                counts[1] += 1
        for g in v['sigVer']:
            if g['signatureInterface'] != 'external' or g['preHash'] != 'pure':
                continue
            for t in g['tests']:
                ctx = bytes.fromhex(t['context'])
                sig = bytes.fromhex(t['signature'])
                payload = bytes.fromhex(t['pk']) + sig + bytes([len(ctx)]) + ctx + bytes.fromhex(t['message'])
                rc, out = run(elf, 2, idx, payload)
                want = bytes([1 if t['testPassed'] in (True, 'True') else 0])
                # A signature of the wrong length is malformed input (exit 2) for the harness.
                ok = (rc == 0 and out == want) or (want == b'\x00' and rc == 2 and out == b'')
                check('%s sigVer tcId %s' % (setname, t['tcId']), ok)
                counts[2] += 1
        # round trip
        seeds = bytes(range(1, 3 * n + 1))
        rc, kp = run(elf, 0, idx, seeds)
        check('%s roundtrip keygen' % setname, rc == 0 and len(kp) == 6 * n)
        sk, pk = kp[:4 * n], kp[4 * n:]
        msg, ctx = b'hash-based signatures', b'ctx'
        rc, sig = run(elf, 1, idx, sk + bytes([4]) * n + bytes([len(ctx)]) + ctx + msg)
        check('%s roundtrip sign' % setname, rc == 0 and len(sig) > 0)

        def ver(s, c, m):
            r, o = run(elf, 2, idx, pk + s + bytes([len(c)]) + c + m)
            return r, o
        check('%s roundtrip verify' % setname, ver(sig, ctx, msg) == (0, b'\x01'))
        check('%s reject other ctx' % setname, ver(sig, b'other', msg) == (0, b'\x00'))
        check('%s reject other msg' % setname, ver(sig, ctx, msg[:-1]) == (0, b'\x00'))
        for pos in [0, n, len(sig) // 2, len(sig) - 1]:
            bad = bytearray(sig)
            bad[pos] ^= 1
            check('%s reject flipped sig byte %d' % (setname, pos), ver(bytes(bad), ctx, msg) == (0, b'\x00'))
        check('%s malformed input exit 2' % setname, run(elf, 2, idx, pk)[0] == 2)
        print('%s: keyGen %d, sigGen %d, sigVer %d, round trip + 8 rejections' % (setname, *counts))
    print('%d/%d cases pass' % (total - len(fails), total))
    for f in fails:
        print('FAIL', f)
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
