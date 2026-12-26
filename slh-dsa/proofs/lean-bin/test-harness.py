#!/usr/bin/env python3
"""Differential test: the harness ELF (run natively on arm64 Linux in Docker) against the
host oracle, over all twelve parameter sets and the three operations, plus malformed inputs."""
import os, random, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ELF = os.path.join(HERE, "bin/slhdsa-harness.elf")  # the pinned binary the proofs are about
ORACLE = os.path.join(HERE, "harness-oracle/target/release/harness-oracle")
N = [16, 16, 24, 24, 32, 32] * 2
SIG = {0: 7856, 1: 17088, 2: 16224, 3: 35664, 4: 29792, 5: 49856}

def cases(rng):
    for s in range(12):
        n = N[s]
        seeds = rng.randbytes(3 * n)
        yield f"keygen/{s}", bytes([0, s]) + seeds
        yield ("sk", s, seeds)
    yield "bad/empty", b""
    yield "bad/op", bytes([7, 0])
    yield "bad/set", bytes([0, 12]) + bytes(48)
    yield "bad/short", bytes([2, 6]) + bytes(10)

def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    tmp = tempfile.mkdtemp()
    inputs = []
    pending = []
    for c in cases(rng):
        if c[0] == "sk":
            pending.append(c)
        else:
            inputs.append(c)
    # keygen first, through the oracle, to get keys for sign/verify
    for _, s, seeds in pending:
        n = N[s]
        kg = subprocess.run([ORACLE], input=bytes([0, s]) + seeds, capture_output=True).stdout
        sk, pk = kg[:4 * n], kg[4 * n:]
        ctx = rng.randbytes(rng.randrange(0, 40))
        m = rng.randbytes(rng.randrange(0, 300))
        inputs.append((f"sign/{s}", bytes([1, s]) + sk + rng.randbytes(n) + bytes([len(ctx)]) + ctx + m))
        sig = subprocess.run([ORACLE], input=inputs[-1][1], capture_output=True).stdout
        inputs.append((f"verify-ok/{s}", bytes([2, s]) + pk + sig + bytes([len(ctx)]) + ctx + m))
        bad = bytearray(sig); bad[rng.randrange(len(bad))] ^= 1 << rng.randrange(8)
        inputs.append((f"verify-bad/{s}", bytes([2, s]) + pk + bytes(bad) + bytes([len(ctx)]) + ctx + m))
    script = []
    for i, (name, data) in enumerate(inputs):
        open(os.path.join(tmp, f"{i}.in"), "wb").write(data)
        script.append(f"/e/{os.path.basename(ELF)} < /t/{i}.in > /t/{i}.out; echo $? > /t/{i}.rc")
    open(os.path.join(tmp, "run.sh"), "w").write("\n".join(script) + "\n")
    subprocess.run(["docker", "run", "--rm", "--platform", "linux/arm64",
                    "-v", f"{os.path.dirname(ELF)}:/e:ro", "-v", f"{tmp}:/t",
                    "busybox", "sh", "/t/run.sh"], check=True)
    fails = 0
    for i, (name, data) in enumerate(inputs):
        want = subprocess.run([ORACLE], input=data, capture_output=True)
        got = open(os.path.join(tmp, f"{i}.out"), "rb").read()
        rc = int(open(os.path.join(tmp, f"{i}.rc")).read())
        ok = got == want.stdout and rc == want.returncode
        if name.startswith("verify-ok"): ok = ok and got == b"\x01"
        if name.startswith("verify-bad"): ok = ok and got == b"\x00"
        fails += not ok
        print(("ok  " if ok else "FAIL"), name, f"rc={rc}", f"out={len(got)}B")
    print(f"{len(inputs) - fails}/{len(inputs)} passed")
    sys.exit(1 if fails else 0)

main()
