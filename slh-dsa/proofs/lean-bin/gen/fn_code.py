#!/usr/bin/env python3
"""Generate the Code module of one harness function over the shared `Harness.Text.textProg`:
its words, one fetch theorem per instruction, `hasCode` (a slice check), and the constants the
position-independent proofs are stated with:

- `<name>At_<callee> base`: each `bl` target that is a proved function (or `memcpy`, `memset`,
  `memcmp`), from the entry `base`;
- `<name>Rel base L`: each address the code forms with `adr`, or `adrp` and the `add`/load/store
  that completes it, equals the `Layout` field it names, written as the stepper produces it;
- `<name>Rel_harness`: the relation at the pinned entry and `Layout.harness`.

A relink regenerates these with the words; the proofs, stated with the names, are unchanged.

usage: fn_code.py ELF SYMBOL_SUBSTRING NAMESPACE NAME OUT.lean
       fn_code.py --regen ELF CODE.lean...      (rerun on existing Code modules, keeping their args)
       fn_code.py --pi ELF ENTRY_HEX SIZE NAME  (print only the position-independent block)"""
import glob, os, re, struct, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# Data addresses the proved code forms, by `Layout` field (`Harness/Layout.lean`).
FIELDS = {
    0x200a88: "rc",
    0x2001c0: "adrsShl0", 0x200220: "adrsShl1",  0x200260: "adrsShl3",
    0x200230: "adrsShl4",
    0x2001f0: "outShl0", 0x2001e0: "outShl1", 0x200200: "outShl2", 0x200280: "outShl3",
    0x2001c0: "forsTyp", 0x2001c8: "treeTyp",
}
# Symbols: field, start, size (offsets into them stay constants).
REGIONS = [("heap", 0x244638, 0x1000008), ("input", 0x1244640, 0x100000)]
EXTERN = {"memcpy": "memcpy", "memset": "memset", "memcmp": "memcmp"}
MASK = "0xfffffffffffff000#64"


def load(elf):
    d = open(elf, "rb").read()
    shoff, = struct.unpack_from("<Q", d, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", d, 0x3a)
    secs = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + shentsize * i) for i in range(shnum)]
    sname = lambda s, tab: d[tab + s[0]:].split(b"\0")[0].decode()
    text = [s for s in secs if sname(s, secs[shstrndx][4]) == ".text"][0]
    symtab = [s for s in secs if s[1] == 2][0]
    strtab = secs[symtab[6]]
    syms = []
    for i in range(symtab[5] // 24):
        st_name, st_info, _, _, st_value, st_size = struct.unpack_from("<IBBHQQ", d, symtab[4] + 24 * i)
        n = d[strtab[4] + st_name:].split(b"\0")[0].decode()
        if st_info & 0xf == 2:
            syms.append((n, st_value, st_size))
    return d, text[3], text[4], syms


def word(d, TEXT, TOFF, a):
    return struct.unpack_from("<I", d, TOFF + (a - TEXT))[0]


def sx(v, bits):
    return v - (1 << bits) if v >> (bits - 1) else v


def registry():
    """Proved functions by symbol, from the Code modules' headers."""
    reg = {}
    for f in glob.glob(os.path.join(ROOT, "Harness", "**", "*Code.lean"), recursive=True):
        t = open(f).read()
        m = re.search(r"Machine code of `([^`]+)`", t)
        n = re.search(r"def (\w+)Base :", t)
        if m and n:
            reg[m.group(1)] = n.group(1)
    return reg


def field(T):
    if T in FIELDS:
        return f"L.{FIELDS[T]}"
    for b, f in FIELDS.items():
        if b < T < b + 16:
            return f"(L.{f} + {T - b}#64)"
    for f, b, n in REGIONS:
        if b <= T < b + n:
            return f"L.{f}" if T == b else f"(L.{f} + 0x{T - b:x}#64)"
    return None


def at(k):
    return "base" if k == 0 else f"(base + 0x{k:x}#64)"


def signed(e, v):
    return e if v == 0 else (f"{e} + 0x{v:x}#64" if v > 0 else f"{e} - 0x{-v:x}#64")


def is_ldst(u):
    return u & 0x3b000000 == 0x39000000


def pi_block(d, TEXT, TOFF, syms, entry, size, name):
    reg = registry()
    byaddr = {v: n for n, v, _ in syms}
    offs, rels = [], []
    n = size // 4
    ws = [word(d, TEXT, TOFF, entry + 4 * i) for i in range(n)]
    for i, w in enumerate(ws):
        k = 4 * i
        if w & 0xfc000000 == 0x94000000:  # bl
            tgt = entry + k + 4 * sx(w & 0x3ffffff, 26)
            sym = byaddr.get(tgt, "")
            cal = reg.get(sym) or EXTERN.get(sym)
            if cal and cal != name and cal not in [c for c, _, _ in offs]:
                offs.append((cal, tgt, k))
        elif w & 0x1f000000 == 0x10000000:  # adr / adrp
            imm = sx(((w >> 5) & 0x7ffff) << 2 | (w >> 29) & 3, 21)
            rd = w & 31
            if not w >> 31:  # adr
                T = entry + k + imm
                f = field(T)
                if f:
                    rels.append((f"{signed('base', T - entry)} = {f}", f"adr x{rd} at +0x{k:x}"))
                continue
            P = imm << 12
            page = (entry + k) & ~0xfff
            e = signed(f"({at(k)} &&& {MASK})", P)
            for j in range(i + 1, n):  # what completes the page, until rd is redefined
                u = ws[j]
                rn, rt = (u >> 5) & 31, u & 31
                lo = None
                if u & 0xff800000 == 0x91000000 and rn == rd:  # add xd, xn, #imm
                    lo = (u >> 10) & 0xfff
                elif is_ldst(u) and rn == rd:  # ldr/str (unsigned offset)
                    sz, v, opc = u >> 30, (u >> 26) & 1, (u >> 22) & 3
                    scale = 16 if (v and sz == 0 and opc >= 2) else 1 << sz
                    lo = ((u >> 10) & 0xfff) * scale
                if lo is not None:
                    f = field(page + P + lo)
                    if f:
                        r = f"{e} + 0x{lo:x}#64 = {f}" if lo else f"{e} = {f}"
                        if r not in [x for x, _ in rels]:
                            rels.append((r, f"adrp x{rd} at +0x{k:x}, completed by +0x{lo:x} at +0x{4 * j:x}"))
                writes = rt == rd and not (is_ldst(u) and not (u >> 22) & 1) \
                    and u & 0xfc000000 not in (0x94000000, 0x14000000) and u & 0xff000000 != 0x54000000
                if writes:
                    break
    out = ["", "/-! ## Position-independent constants (regenerated with the words) -/", ""]
    for cal, tgt, k in offs:
        out.append(f"/-- Where the `bl` at `+0x{k:x}` goes: `{cal}`. -/")
        out.append(f"abbrev {name}At_{cal} (base : BitVec 64) : BitVec 64 := {signed('base', tgt - entry)}")
        out.append("")
    body = " ∧\n  ".join(r for r, _ in rels) if rels else "True"
    out.append("/-- The data addresses the code forms from its own pc, as `Layout` fields:")
    for r, c in rels:
        out.append(f"  {c};")
    out.append("in the form the stepper produces them. -/")
    bv = "base" if rels else "_base"
    lv = "L" if rels else "_L"
    out.append(f"def {name}Rel ({bv} : BitVec 64) ({lv} : Harness.Layout) : Prop :=\n  {body}")
    out.append("")
    out.append(f"theorem {name}Rel_harness : {name}Rel 0x{entry:x}#64 Harness.Layout.harness := by\n  unfold {name}Rel; decide")
    out.append("")
    return "\n".join(out), len(rels)


def gen(elf, sub, ns, name, out, exact=False):
    d, TEXT, TOFF, syms = load(elf)
    cands = [s for s in syms if (s[0] == sub if exact else sub in s[0])]
    assert len(cands) == 1, cands
    sym, entry, size = cands[0]
    k = (entry - TEXT) // 4
    words = [f"0x{word(d, TEXT, TOFF, entry + 4 * i):08x}#32" for i in range(size // 4)]
    rows = ",\n    ".join(", ".join(words[i:i + 6]) for i in range(0, len(words), 6))
    pi, nrel = pi_block(d, TEXT, TOFF, syms, entry, size, name)
    open(out, "w").write(f"""/-
Machine code of `{sym}` (`0x{entry:x}`, {size // 4} instructions) in the shared
`Harness.Text.textProg` (generated by `gen/fn_code.py`).
-/
import Harness.Text
import Harness.Layout

namespace {ns}
open Arm64 ProofLib.ProgramReflection ProofLib.GenDecodes

def {name}Base : BitVec 64 := 0x{entry:x}#64

def {name}Words : List (BitVec 32) := [
    {rows}]

-- One fetch theorem per instruction; generation fails if any word does not decode.
gen_concrete_fetches h{name} Harness.Text.textProg_tree Harness.Text.textProg_fetch_addr 0x{TEXT:x} [(0x{entry - TEXT:x}, 0x{entry - TEXT + size - 4:x})]

theorem {name}_hasCode : Harness.Text.textProg.hasCode 0x{entry:x}#64 {name}Words :=
  Harness.Text.textProg_hasWords {k} {size // 4} _ rfl (by decide +kernel)
{pi}
end {ns}
""")
    print(sym, hex(entry), size // 4, f"rel={nrel}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "--regen":
        elf = a[1]
        for f in a[2:]:
            t = open(f).read()
            sym = re.search(r"Machine code of `([^`]+)`", t).group(1)
            ns = re.search(r"namespace (\S+)", t).group(1)
            name = re.search(r"def (\w+)Base :", t).group(1)
            gen(elf, sym, ns, name, f, exact=True)
    elif a[0] == "--pi":
        d, TEXT, TOFF, syms = load(a[1])
        print(pi_block(d, TEXT, TOFF, syms, int(a[2], 16), int(a[3]), a[4])[0])
    else:
        gen(*a[:5])
