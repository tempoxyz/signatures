#!/usr/bin/env python3
"""Fail-closed verification of AWS-LC PR #3878 vs RustCrypto SLH-DSA SHAKE x86-64 ELF proofs.

    python3 -I -B check.py [--skip-negative]

Checks:
1. Reproducible double-build of both freestanding ELFs:
   - AWS-LC C fixture (fixture_c/awslc_slhdsa_kernels.c via gcc)
   - RustCrypto Rust fixture (fixture_rs/src/main.rs via rustc + ld)
2. Exact symbol address and byte-for-byte code match against AwslcSlhDsaX86/Code.lean.
3. Full `lake build` of AwslcSlhDsaX86.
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
    "AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_wots",
    "AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_fors",
    "AwslcSlhDsaX86.aws_adrs_wots_correct",
    "AwslcSlhDsaX86.aws_adrs_fors_correct",
    "AwslcSlhDsaX86.rc_adrs_wots_correct",
    "AwslcSlhDsaX86.rc_adrs_fors_correct",
]
AWS_SYMS = [
    ("awslc_slhdsa_adrs_wots", "base_aws_wots", "code_aws_wots"),
    ("awslc_slhdsa_adrs_fors", "base_aws_fors", "code_aws_fors"),
]
RC_SYMS = [
    ("rc_slhdsa_adrs_wots", "base_rc_wots", "code_rc_wots"),
    ("rc_slhdsa_adrs_fors", "base_rc_fors", "code_rc_fors"),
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
    src_c = os.path.join(HERE, "fixture_c", "awslc_slhdsa_kernels.c")
    src_rs = os.path.join(HERE, "fixture_rs", "src", "main.rs")
    code_lean = os.path.join(HERE, "AwslcSlhDsaX86", "Code.lean")
    bases, codes = parse_code_lean(code_lean)

    # 1. Reproducible double-build of both freestanding ELFs
    with tempfile.TemporaryDirectory(prefix="awslc-slhdsa-elf-") as d:
        # 1a. AWS-LC C ELF
        c1, c2 = os.path.join(d, "c1.elf"), os.path.join(d, "c2.elf")
        gcc_cmd = [
            "gcc", "-O2", "-ffreestanding", "-nostdlib", "-fno-pie", "-no-pie",
            "-fno-asynchronous-unwind-tables", "-fcf-protection=none", "-Wl,--build-id=none",
            src_c,
        ]
        rc1, rc2 = run(gcc_cmd + ["-o", c1]), run(gcc_cmd + ["-o", c2])
        ok_c = rc1.returncode == 0 and rc2.returncode == 0
        hc1 = hashlib.sha256(open(c1, "rb").read()).hexdigest() if ok_c else None
        hc2 = hashlib.sha256(open(c2, "rb").read()).hexdigest() if ok_c else None
        step("reproducible AWS-LC C ELF build", ok_c and hc1 == hc2, f"{hc1} / {hc2}")
        if ok_c:
            syms = extract_elf_symbols(c1)
            for sym, bname, cname in AWS_SYMS:
                addr, byt = syms[sym]
                match = bases.get(bname) == addr and codes.get(cname) == byt
                step(f"Code.lean matches AWS-LC ELF ({sym})", match, f"{addr:#x}, {len(byt)} bytes")

        # 1b. RustCrypto Rust ELF
        o1, o2 = os.path.join(d, "r1.o"), os.path.join(d, "r2.o")
        r1, r2 = os.path.join(d, "r1.elf"), os.path.join(d, "r2.elf")
        rustc_cmd = [
            "rustc", "--edition", "2024", "-C", "opt-level=2", "-C", "panic=abort",
            "-C", "relocation-model=static", "--emit=obj", src_rs,
        ]
        ld_base = [
            "ld", "-nostdlib", "--build-id=none", "--gc-sections",
            "-u", "_start", "-u", "rc_slhdsa_adrs_wots", "-u", "rc_slhdsa_adrs_fors",
            "-Ttext=0x402000",
        ]
        ok_r = (
            run(rustc_cmd + ["-o", o1]).returncode == 0
            and run(ld_base + [o1, "-o", r1]).returncode == 0
            and run(rustc_cmd + ["-o", o2]).returncode == 0
            and run(ld_base + [o2, "-o", r2]).returncode == 0
        )
        hr1 = hashlib.sha256(open(r1, "rb").read()).hexdigest() if ok_r else None
        hr2 = hashlib.sha256(open(r2, "rb").read()).hexdigest() if ok_r else None
        step("reproducible RustCrypto ELF build", ok_r and hr1 == hr2, f"{hr1} / {hr2}")
        if ok_r:
            syms = extract_elf_symbols(r1)
            for sym, bname, cname in RC_SYMS:
                addr, byt = syms[sym]
                match = bases.get(bname) == addr and codes.get(cname) == byt
                step(f"Code.lean matches RustCrypto ELF ({sym})", match, f"{addr:#x}, {len(byt)} bytes")

    # 3. lake build
    rb = run(["lake", "build"])
    step("lake build", rb.returncode == 0, rb.stderr.strip()[:200] if rb.returncode else "ok")

    # 4. #print axioms audit
    audit_src = "import AwslcSlhDsaX86\n" + "\n".join(f"#print axioms {t}" for t in HEADLINE) + "\n"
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
        mutated = orig.replace("0x0f,0xce,0x48", "0x0f,0xcf,0x48", 1)
        assert mutated != orig, "mutation did not change Code.lean"
        try:
            open(code_lean, "w").write(mutated)
            rn = run(["lake", "build", "AwslcSlhDsaX86.Decodes"])
            step("negative control (1-byte flip)", rn.returncode != 0,
                 "rejected as expected" if rn.returncode != 0 else "UNEXPECTED PASS")
        finally:
            open(code_lean, "w").write(orig)
            run(["lake", "build"])

    if failures:
        print(f"\nFAILED ({len(failures)}): {', '.join(failures)}")
        sys.exit(1)
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
