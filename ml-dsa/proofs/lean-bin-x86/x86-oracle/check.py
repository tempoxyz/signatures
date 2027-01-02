#!/usr/bin/env python3
"""End-to-end Zen 4 AVX-512 EVEX differential oracle (real silicon vs Janus ExecEVEX).

    python3 -I -B check.py

1. Verifies host CPU exposes AVX-512F/BW/VL/DQ (AMD EPYC 9554 Zen 4);
2. Verifies the compiled ELF `mldsa_shoup_butterfly_avx512` (111 bytes at 0x204e80) and
   .rodata section (11264 bytes at 0x200180) match `../mldsa-avx512-x86/MldsaAvx512X86/Code.lean`;
3. Compiles and runs `silicon_harness.c` on real Zen 4 silicon to execute the exact
   compiled ELF machine code across 1,500 edge-case + randomized 512-bit vectors (plus
   128 standalone `vpbroadcastq` and `vpternlogd 0xF8` EVEX probe vectors);
4. Runs the Lean 4 Janus `ExecEVEX` differential checker
   and asserts 100% bit-for-bit 512-bit equality on all 16 lanes of both r1 and r2.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ELF_PATH = os.path.normpath(
    os.path.join(
        HERE,
        "..",
        "mldsa-avx512-x86",
        "fixture",
        "target",
        "x86_64-unknown-linux-gnu",
        "release",
        "mldsa-avx512-fixture",
    )
)
CODE_LEAN = os.path.normpath(
    os.path.join(HERE, "..", "mldsa-avx512-x86", "MldsaAvx512X86", "Code.lean")
)

failures = []


def step(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + (": " + detail if detail else ""))
    if not ok:
        failures.append(name)


def run(cmd, **kw):
    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")
    return subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, text=True, **kw)


def parse_lean_nat(src, def_name):
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+|\d+)", src)
    if not m:
        raise ValueError(f"Could not find Nat {def_name} in Code.lean")
    return int(m.group(1), 0)


def parse_lean_byte_list(src, def_name):
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s+Nat\s*:=\s*\[(.*?)\]", src, re.S)
    if m:
        return bytes(int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", m.group(1)))
    m_cat = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s+Nat\s*:=\s*([^\n]+)", src)
    if m_cat and "++" in m_cat.group(1):
        parts = [p.strip() for p in m_cat.group(1).split("++")]
        return b"".join(parse_lean_byte_list(src, p) for p in parts)
    raise ValueError(f"Could not find {def_name} in Code.lean")


def extract_elf_bytes(elf_data, vaddr, length):
    if elf_data[:4] != b"\x7fELF" or elf_data[4] != 2:
        raise ValueError("Not a 64-bit ELF")
    e_phoff = struct.unpack_from("<Q", elf_data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", elf_data, 54)
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, _p_flags, p_offset, p_vaddr, _p_paddr, p_filesz = struct.unpack_from(
            "<IIQQQQ", elf_data, off
        )
        if p_type == 1 and p_vaddr <= vaddr and vaddr + length <= p_vaddr + p_filesz:
            foff = p_offset + (vaddr - p_vaddr)
            return elf_data[foff : foff + length]
    raise ValueError(f"vaddr {hex(vaddr)} not found in PT_LOAD segments")


def main(tmp):
    # 1. Verify Zen 4 AVX-512 silicon flags
    cpuinfo = open("/proc/cpuinfo", "r", encoding="utf-8").read()
    model_m = re.search(r"^model name\s*:\s*(.+)$", cpuinfo, re.M)
    flags_m = re.search(r"^flags\s*:\s*(.+)$", cpuinfo, re.M)
    model = model_m.group(1).strip() if model_m else "unknown"
    flags = set(flags_m.group(1).split()) if flags_m else set()
    req_flags = {"avx512f", "avx512bw", "avx512vl", "avx512dq"}
    missing = sorted(req_flags - flags)
    step("host AVX-512 silicon", not missing, f"{model}; required={sorted(req_flags)}" if not missing else f"missing {missing}")

    if failures:
        sys.exit(1)

    # 2. Verify ELF matches Code.lean byte-for-byte
    if not os.path.exists(ELF_PATH) or not os.path.exists(CODE_LEAN):
        step("ELF vs Code.lean", False, "missing ELF or Code.lean")
        sys.exit(1)
    elf_data = open(ELF_PATH, "rb").read()
    code_src = open(CODE_LEAN, "r", encoding="utf-8").read()
    code_base = parse_lean_nat(code_src, "base")
    code_len = parse_lean_nat(code_src, "codeLen")
    ro_base = parse_lean_nat(code_src, "roBase")
    ro_len = parse_lean_nat(code_src, "roLen")
    lean_code = parse_lean_byte_list(code_src, "code")
    lean_ro = parse_lean_byte_list(code_src, "roBytes")
    elf_code = extract_elf_bytes(elf_data, code_base, code_len)
    elf_ro = extract_elf_bytes(elf_data, ro_base, ro_len)
    step(
        "ELF vs Code.lean",
        elf_code == lean_code and elf_ro == lean_ro and len(lean_code) == code_len and len(lean_ro) == ro_len,
        f"text={len(elf_code)}B@{hex(code_base)} rodata={len(elf_ro)}B@{hex(ro_base)} exact match",
    )

    if failures:
        sys.exit(1)

    # 3. Build C silicon harness
    harness_bin = os.path.join(tmp, "silicon_harness")
    r = run(["gcc", "-O2", "-Wall", "-Wextra", "-o", harness_bin, "silicon_harness.c"])
    step("build silicon_harness", r.returncode == 0, r.stderr.strip() if r.returncode else "gcc -O2 ok")
    if r.returncode != 0:
        sys.exit(1)

    # 4. Run silicon harness on real Zen 4 CPU
    bf_vec = os.path.join(tmp, "butterfly_vectors.txt")
    pr_vec = os.path.join(tmp, "probe_vectors.txt")
    r = run([harness_bin, ELF_PATH, bf_vec, pr_vec])
    step("run silicon_harness", r.returncode == 0, (r.stdout.strip() or r.stderr.strip()))
    if r.returncode != 0:
        sys.exit(1)

    # 5. Run Lean 4 Janus ExecEVEX differential checker directly against prebuilt Janus .oleans
    r = run(["lake", "env", "lean", "--run", "Main.lean", bf_vec, pr_vec])
    detail = r.stdout.strip() if r.returncode == 0 else (r.stderr.strip() or r.stdout.strip())
    step("Janus ExecEVEX differential check", r.returncode == 0, detail)

    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(tmp)
