#!/usr/bin/env python3
"""Generate lean-binary/RpqBinary/Program.lean from the harness ELF.

Usage: gen.py ELF OUT.lean LEAN_BINARY_DIR

Reads the machine code of `rpq_compress_portable` and the library's
`sha256::schedule` straight from the ELF (symbol table + PT_LOAD segments),
checks the K table the code addresses with ADRP/ADD, decodes every word with
the Lean model's own `decode` (a `lake env lean` probe) and writes the words
plus one `fetch_<addr>` lemma per word. Never edit the output by hand.
"""
import hashlib
import os
import re
import struct
import subprocess
import sys
import tempfile

K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

# Addresses the proof is written against; a rebuild that moves them fails here.
EXPECT = {"compress": (0x8C70, 0x170), "schedule": (0x8E34, 0x26C), "k": 0x3DBBC}


def die(msg):
    sys.exit(f"gen.py: {msg}")


def parse_elf(data):
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        die("not a little-endian ELF64 file")
    (_e_type, e_machine) = struct.unpack_from("<HH", data, 16)
    if e_machine != 183:
        die("not AArch64")
    e_phoff, e_shoff = struct.unpack_from("<QQ", data, 32)
    e_phentsize, e_phnum, e_shentsize, e_shnum, _shstrndx = struct.unpack_from("<HHHHH", data, 54)
    phdrs = []
    for i in range(e_phnum):
        p_type, p_flags, p_offset, p_vaddr, _p, p_filesz, p_memsz, _a = struct.unpack_from(
            "<IIQQQQQQ", data, e_phoff + i * e_phentsize)
        phdrs.append((p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz))
    shdrs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
    syms = {}
    for sh in shdrs:
        if sh[1] != 2:  # SHT_SYMTAB
            continue
        strtab = shdrs[sh[6]]
        for j in range(sh[5] // 24):
            st_name, st_info, _o, _shndx, st_value, st_size = struct.unpack_from(
                "<IBBHQQ", data, sh[4] + j * 24)
            end = data.index(b"\0", strtab[4] + st_name)
            name = data[strtab[4] + st_name:end].decode()
            if name:
                syms.setdefault(name, []).append((st_value, st_size, st_info & 0xF))
    return phdrs, syms


def read_va(data, phdrs, va, n, need_exec):
    for p_type, p_flags, p_offset, p_vaddr, p_filesz, _m in phdrs:
        if p_type == 1 and p_vaddr <= va and va + n <= p_vaddr + p_filesz:
            if need_exec and not (p_flags & 1):
                die(f"{va:#x} is not in an executable segment")
            return data[p_offset + va - p_vaddr: p_offset + va - p_vaddr + n]
    die(f"{va:#x}+{n} is not file-backed by one PT_LOAD segment")


def one_sym(syms, pred, what):
    hits = [(n, v) for n, vs in syms.items() if pred(n) for v in vs if v[2] == 2]
    if len(hits) != 1:
        die(f"expected exactly one {what} function symbol, found {[h[0] for h in hits]}")
    return hits[0]


def main():
    elf, out, leandir = sys.argv[1], sys.argv[2], sys.argv[3]
    data = open(elf, "rb").read()
    digest = hashlib.sha256(data).hexdigest()
    phdrs, syms = parse_elf(data)
    _, (c_va, c_sz, _) = one_sym(syms, lambda n: n == "rpq_compress_portable", "rpq_compress_portable")
    sname, (s_va, s_sz, _) = one_sym(
        syms, lambda n: re.fullmatch(r"_RNvNtCs\w+_6slhdsa6sha2568schedule", n) is not None, "schedule")
    if (c_va, c_sz) != EXPECT["compress"] or (s_va, s_sz) != EXPECT["schedule"]:
        die(f"layout moved: compress {c_va:#x}/{c_sz:#x}, schedule {s_va:#x}/{s_sz:#x}")
    cw = struct.unpack(f"<{c_sz // 4}I", read_va(data, phdrs, c_va, c_sz, True))
    sw = struct.unpack(f"<{s_sz // 4}I", read_va(data, phdrs, s_va, s_sz, True))
    kaddr = None
    for i in range(len(cw) - 1):
        w, w2 = cw[i], cw[i + 1]
        if (w & 0x9F00001F) == 0x90000003 and (w2 & 0xFFC003FF) == 0x91000063:
            imm = (((w >> 5) & 0x7FFFF) << 2) | ((w >> 29) & 3)
            if imm >= 1 << 20:
                imm -= 1 << 21
            kaddr = ((c_va + 4 * i) & ~0xFFF) + (imm << 12) + ((w2 >> 10) & 0xFFF)
    if kaddr != EXPECT["k"]:
        die(f"K table address {kaddr}")
    if list(struct.unpack("<64I", read_va(data, phdrs, kaddr, 256, False))) != K:
        die("bytes at the K address are not the FIPS 180-4 constants")
    words = [(c_va + 4 * i, w) for i, w in enumerate(cw)] + [(s_va + 4 * i, w) for i, w in enumerate(sw)]
    with tempfile.TemporaryDirectory() as td:
        probe = os.path.join(td, "Probe.lean")
        with open(probe, "w") as f:
            f.write("import RpqBinary.Model\nopen RpqBinary\n")
            f.write("#eval IO.println (String.intercalate \"\\n\" ([")
            f.write(", ".join(f"{w:#x}" for _, w in words))
            f.write("].map fun (w : Nat) => toString (repr (decode (BitVec.ofNat 32 w)))))\n")
        res = subprocess.run(["lake", "env", "lean", probe], cwd=leandir, capture_output=True, text=True)
        if res.returncode != 0:
            die("decode probe failed: " + res.stderr[-2000:] + res.stdout[-2000:])
        dec = [" ".join(l.split()) for l in res.stdout.strip().split("\n")]
    if len(dec) != len(words):
        die(f"probe output length mismatch {len(dec)} != {len(words)}")
    o = ["import RpqBinary.Model\nimport RpqBinary.Attr\n\n"]
    o.append("/-!\n# The verified machine code (generated: do not edit)\n\n")
    o.append(f"Generated by `scripts/binary-compress/gen.py` from the release harness ELF\n"
             f"(`lean-binary/harness`, target `aarch64-unknown-linux-gnu`), sha256\n`{digest}`.\n\n"
             f"* `rpq_compress_portable` at `{c_va:#x}`, {c_sz} bytes;\n"
             f"* `{sname}` at `{s_va:#x}`, {s_sz} bytes;\n"
             f"* the K table at `{kaddr:#x}` (checked to hold the FIPS 180-4 constants).\n\n"
             f"Addresses are the ELF's link-time addresses (load bias 0).\n-/\n\n")
    o.append("namespace RpqBinary.Program\nopen RpqBinary\n\n")

    def arr(name, base, ws):
        o.append(f"def {name}Base : Nat := {base:#x}\n")
        o.append(f"def {name}Words : Array W32 := #[\n")
        for i in range(0, len(ws), 6):
            o.append("  " + ", ".join(f"{w:#010x}#32" for w in ws[i:i + 6]) + ("," if i + 6 < len(ws) else "") + "\n")
        o.append("]\n\n")
    arr("compress", c_va, cw)
    arr("schedule", s_va, sw)
    o.append("""/-- The loader-mapped text of the two functions (absolute address to word). -/
def code (a : W64) : Option W32 :=
  let n := a.toNat
  if n % 4 ≠ 0 then none
  else if compressBase ≤ n ∧ n < compressBase + 4 * compressWords.size then
    compressWords[(n - compressBase) / 4]?
  else if scheduleBase ≤ n ∧ n < scheduleBase + 4 * scheduleWords.size then
    scheduleWords[(n - scheduleBase) / 4]?
  else none

/-- Fetch and decode. -/
def fetch (a : W64) : Option Instr := (code a).bind decode

""")
    o.append(f"def compressEntry : W64 := {c_va:#x}#64\ndef scheduleEntry : W64 := {s_va:#x}#64\n")
    o.append(f"def kAddr : W64 := {kaddr:#x}#64\n")
    o.append("def kBytes : List (BitVec 8) := [" + ", ".join(
        f"{b:#04x}#8" for b in read_va(data, phdrs, kaddr, 256, False)) + "]\n\n")
    for (a, w), d in zip(words, dec):
        o.append(f"@[rpq_fetch] theorem fetch_{a:x} : fetch {a:#x}#64 = {d} := by decide +kernel\n")
    o.append("\nend RpqBinary.Program\n")
    with open(out, "w") as f:
        f.write("".join(o))
    print(f"wrote {out}: {len(words)} words, K at {kaddr:#x}, elf sha256 {digest}")


if __name__ == "__main__":
    main()
