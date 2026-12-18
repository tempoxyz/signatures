#!/usr/bin/env python3
"""Fail-closed verification of AWS-LC vs RustCrypto ML-DSA x86-64 ELF equivalence proofs.

    python3 -I -B check.py [--skip-negative]

Checks:
1. Reproducible double-build of fixture/awslc_mldsa_kernels.c into freestanding x86-64 ELFs.
2. Exact symbol address and byte-for-byte code match between built ELF and AwslcMldsaX86/Code.lean.
3. Full `lake build` of AwslcMldsaX86 (importing MldsaX86).
4. `#print axioms` audit on all headline ELF-to-ELF equivalence and correctness theorems.
5. Forbidden-token scan across all .lean files.
6. Negative control: flipping 1 code byte in Code.lean must make Decodes.lean fail to elaborate.
"""
import hashlib
import os
import re
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN = re.compile(
    r"\b(sorry|native_decide|bv_decide|admit|implemented_by|extern)\b|^\s*(private\s+)?axiom\s",
    re.M,
)
HEADLINE = [
    "AwslcMldsaX86.elf_equiv_mldsa_butterfly",
    "AwslcMldsaX86.elf_equiv_mldsa_high_bits_44",
    "AwslcMldsaX86.elf_equiv_mldsa_high_bits_6587",
    "AwslcMldsaX86.awslc_butterfly_correct",
    "AwslcMldsaX86.awslc_high_bits_44_correct",
    "AwslcMldsaX86.awslc_high_bits_6587_correct",
]
SYMS = [
    ("awslc_mldsa_butterfly", "base_butterfly", "code_butterfly"),
    ("awslc_mldsa_high_bits_44", "base_highBits44", "code_highBits44"),
    ("awslc_mldsa_high_bits_6587", "base_highBits6587", "code_highBits6587"),
]

failures = []


def step(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + (": " + detail if detail else ""))
    if not ok:
        failures.append(name)


def run(cmd, cwd=HERE):
    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)


def extract_elf_symbols(elf_path):
    raw = open(elf_path, "rb").read()
    # Parse ELF64 program headers (PT_LOAD) to map vaddr -> file offset
    e_phoff = struct.unpack_from("<Q", raw, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", raw, 54)
    loads = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, _, p_offset, p_vaddr, _, p_filesz = struct.unpack_from("<IIQQQQ", raw, off)
        if p_type == 1:
            loads.append((p_vaddr, p_offset, p_filesz))

    def read_vaddr(addr, size):
        for vaddr, foff, fsz in loads:
            if vaddr <= addr and addr + size <= vaddr + fsz:
                start = foff + (addr - vaddr)
                return list(raw[start : start + size])
        raise ValueError(f"vaddr {addr:#x} size {size} not in PT_LOAD")

    nm = subprocess.check_output(["nm", "-S", "--defined-only", elf_path], text=True)
    out = {}
    for line in nm.splitlines():
        parts = line.split()
        if len(parts) == 4:
            addr = int(parts[0], 16)
            size = int(parts[1], 16)
            out[parts[3]] = (addr, read_vaddr(addr, size))
    return out


def parse_code_lean(path):
    src = open(path).read()
    bases = {}
    codes = {}
    for m in re.finditer(r"def\s+(base_\w+)\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+|\d+)", src):
        bases[m.group(1)] = int(m.group(2), 0)
    for m in re.finditer(r"def\s+(code_\w+)\s*:\s*List\s+Nat\s*:=\s*\[(.*?)\]", src, re.S):
        codes[m.group(1)] = [int(x, 0) for x in re.findall(r"0x[0-9a-fA-F]+|\d+", m.group(2))]
    return bases, codes


def main():
    args = set(sys.argv[1:])
    src_c = os.path.join(HERE, "fixture", "awslc_mldsa_kernels.c")
    code_lean = os.path.join(HERE, "AwslcMldsaX86", "Code.lean")

    # 1. Reproducible double-build of freestanding C ELF
    with tempfile.TemporaryDirectory(prefix="awslc-mldsa-elf-") as d:
        e1 = os.path.join(d, "k1.elf")
        e2 = os.path.join(d, "k2.elf")
        gcc_cmd = [
            "gcc", "-O2", "-ffreestanding", "-nostdlib", "-fno-pie", "-no-pie",
            "-fno-asynchronous-unwind-tables", "-fcf-protection=none", "-Wl,--build-id=none",
            src_c,
        ]
        r1 = run(gcc_cmd + ["-o", e1])
        r2 = run(gcc_cmd + ["-o", e2])
        ok = r1.returncode == 0 and r2.returncode == 0
        h1 = hashlib.sha256(open(e1, "rb").read()).hexdigest() if ok else None
        h2 = hashlib.sha256(open(e2, "rb").read()).hexdigest() if ok else None
        step("reproducible ELF build", ok and h1 == h2, f"{h1} / {h2}")

        # 2. Symbol address & code bytes match Code.lean
        if ok:
            elf_syms = extract_elf_symbols(e1)
            bases, codes = parse_code_lean(code_lean)
            for sym, base_name, code_name in SYMS:
                addr, byt = elf_syms[sym]
                match = bases.get(base_name) == addr and codes.get(code_name) == byt
                step(f"Code.lean matches ELF ({sym})", match, f"{addr:#x}, {len(byt)} bytes")

    # 3. lake build
    rb = run(["lake", "build"])
    step("lake build", rb.returncode == 0, rb.stderr.strip()[:200] if rb.returncode else "ok")

    # 4. #print axioms audit
    audit_src = "import AwslcMldsaX86\n" + "\n".join(f"#print axioms {t}" for t in HEADLINE) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=HERE, delete=False) as tf:
        tf.write(audit_src)
        tf_path = tf.name
    try:
        ra = run(["lake", "env", "lean", tf_path])
    finally:
        os.unlink(tf_path)
    if ra.returncode != 0:
        step("axioms audit", False, ra.stderr.strip()[:300])
    else:
        for t in HEADLINE:
            m = re.search(rf"'{re.escape(t)}' depends on axioms: \[(.*?)\]", ra.stdout)
            if m:
                axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
                step(f"axioms {t}", axs <= ALLOWED_AXIOMS, str(sorted(axs)))
            elif re.search(rf"'{re.escape(t)}' does not depend on any axioms", ra.stdout):
                step(f"axioms {t}", True, "[]")
            else:
                step(f"axioms {t}", False, "not found in output")

    # 5. Forbidden-token scan
    bad = []
    for root, dirs, files in os.walk(HERE):
        dirs[:] = [x for x in dirs if x not in {".lake", "target", "sign_verify_equiv"}]
        for fn in files:
            if fn.endswith(".lean"):
                p = os.path.join(root, fn)
                txt = open(p).read()
                m = FORBIDDEN.search(txt)
                if m:
                    bad.append(f"{os.path.relpath(p, HERE)}: {m.group(0).strip()}")
    step("forbidden-token scan", not bad, "clean" if not bad else "; ".join(bad))

    # 6. Negative control: flip 1 code byte in Code.lean -> Decodes.lean must fail
    if "--skip-negative" not in args:
        orig = open(code_lean).read()
        mutated = orig.replace("0x48,0x63,0xc6", "0x48,0x63,0xc7", 1)
        assert mutated != orig, "mutation did not change Code.lean"
        try:
            open(code_lean, "w").write(mutated)
            rn = run(["lake", "build", "AwslcMldsaX86.Decodes"])
            step("negative control (1-byte flip)", rn.returncode != 0,
                 "rejected as expected" if rn.returncode != 0 else "UNEXPECTED PASS")
        finally:
            open(code_lean, "w").write(orig)
            # Restore clean .olean cache
            run(["lake", "build"])

    if failures:
        print(f"\nFAILED ({len(failures)}): {', '.join(failures)}")
        sys.exit(1)
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
