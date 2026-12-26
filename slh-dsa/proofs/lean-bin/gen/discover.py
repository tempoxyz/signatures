"""Recover the loop invariant of a compiled Keccak-f[1600] `permute` by emulation.

Usage: uv run --with unicorn --with capstone --with pyelftools discover.py ELF SYMBOL_SUBSTRING
Prints JSON: entry, size, header/exit/ret pcs, frame size, and for every loop-header visit the
location of each lane as (register | stack offset, left rotation), checked against all 24 rounds."""
import json, random, sys
from elftools.elf.elffile import ELFFile
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_ARM
from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE
from unicorn.arm64_const import *
from keccak import rotl, round_, RC, keccak_f

elf_path, sym = sys.argv[1], sys.argv[2]
f = open(elf_path, "rb"); elf = ELFFile(f)
symtab = elf.get_section_by_name(".symtab")
cands = [s for s in symtab.iter_symbols() if sym in s.name and s["st_info"]["type"] == "STT_FUNC"]
assert len(cands) == 1, [s.name for s in cands]
fs = cands[0]; entry, size = fs["st_value"], fs["st_size"]

text = None
for seg in elf.iter_segments():
    if seg["p_type"] == "PT_LOAD" and seg["p_vaddr"] <= entry < seg["p_vaddr"] + seg["p_memsz"]:
        code = seg.data()[entry - seg["p_vaddr"]: entry - seg["p_vaddr"] + size]
md = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
insns = list(md.disasm(code, entry))
assert len(insns) * 4 == size
bne = [i for i in insns if i.mnemonic == "b.ne"]
assert len(bne) == 1
header = int(bne[0].op_str.lstrip("#"), 16); exitpc = bne[0].address + 4
retpc = [i.address for i in insns if i.mnemonic == "ret"][0]
assert insns[0].mnemonic == "sub" and insns[0].op_str.startswith("sp, sp")
frame = int(insns[0].op_str.split("#")[1], 16)

REGS = {f"x{i}": getattr(__import__("unicorn.arm64_const", fromlist=[f"UC_ARM64_REG_X{i}"]), f"UC_ARM64_REG_X{i}") for i in range(29)}
REGS["x29"] = UC_ARM64_REG_X29; REGS["x30"] = UC_ARM64_REG_X30

REG_SEED = 0x5E00_0000_0000_0000
SLOT_SEED = 0xA5A5_0000_0000_0000
def run(lanes):
    mu = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    for seg in elf.iter_segments():
        if seg["p_type"] != "PT_LOAD": continue
        lo = seg["p_vaddr"] & ~0xfff; hi = (seg["p_vaddr"] + seg["p_memsz"] + 0xfff) & ~0xfff
        mu.mem_map(lo, hi - lo)
        mu.mem_write(seg["p_vaddr"], seg.data())
    STACK = 0x7000_0000; mu.mem_map(STACK - 0x10000, 0x20000)
    STATE = 0x6000_0000; mu.mem_map(STATE, 0x1000)
    mu.mem_write(STATE, b"".join(l.to_bytes(8, "little") for l in lanes))
    sp0 = STACK; mu.reg_write(UC_ARM64_REG_SP, sp0)
    mu.reg_write(UC_ARM64_REG_X0, STATE)
    RET = 0xdead0000; mu.mem_map(RET, 0x1000)
    for r in range(1, 30): mu.reg_write(REGS[f"x{r}"], REG_SEED + r)
    mu.mem_write(sp0 - frame, b"".join((SLOT_SEED + j).to_bytes(8, "little") for j in range(frame // 8)))
    visits = []
    def hook(uc, addr, sz, _):
        if addr == header:
            regs = {n: uc.reg_read(c) for n, c in REGS.items()}
            sp = uc.reg_read(UC_ARM64_REG_SP)
            stack = {off: int.from_bytes(uc.mem_read(sp + off, 8), "little") for off in range(0, frame, 8)}
            visits.append((regs, stack, sp))
    mu.reg_write(UC_ARM64_REG_X30, RET)
    mu.hook_add(UC_HOOK_CODE, hook)
    mu.emu_start(entry, RET)
    out = [int.from_bytes(mu.mem_read(STATE + 8 * i, 8), "little") for i in range(25)]
    return visits, out, sp0, mu

rng = random.Random(1)
lanes = [rng.getrandbits(64) for _ in range(25)]
visits, out, sp0, _ = run(lanes)
assert out == keccak_f(lanes), "emulated permute != keccak_f"
assert len(visits) == 24

def locate(regs, stack, L):
    m = {}
    for i, v in enumerate(L):
        hits = [(f"reg:{n}", r) for n, x in regs.items() for r in range(64) if rotl(v, r) == x]
        hits += [(f"stack:{o}", r) for o, x in stack.items() for r in range(64) if rotl(v, r) == x]
        m[i] = set(hits)
    return m

L = lanes; maps = []
for k, (regs, stack, sp) in enumerate(visits):
    maps.append(locate(regs, stack, L))
    L = round_(L, RC[k])
inv = {i: set.intersection(*[m[i] for m in maps]) for i in range(25)}
assert all(inv[i] for i in range(25)), "some lane has no fixed location"
# a location may not hold two lanes
locs = [l for i in range(25) for (l, _) in inv[i]]
assert len(locs) == len(set(locs))
# the counter: a location holding 8k (or k) at visit k
regs0 = [v[0] for v in visits]; st0 = [v[1] for v in visits]
counter = None
for n in REGS:
    seq = [r[n] for r in regs0]
    if seq == [8 * k for k in range(24)]: counter = ("reg:" + n, 8)
for o in st0[0]:
    seq = [s[o] for s in st0]
    if seq == [8 * k for k in range(24)]: counter = counter or (f"stack:{o}", 8)
# classify the frame slots at the first header visit
regs0v, stack0, sp_h = visits[0]
STATE = 0x6000_0000
lane_slot = {int(l.split(":")[1]): (i, r) for i in range(25) for (l, r) in inv[i] if l.startswith("stack:")}
slots = {}
for o in range(0, frame, 8):
    v = stack0[o]
    if o in lane_slot: slots[o] = ["lane", *lane_slot[o]]
    elif counter and counter[0] == f"stack:{o}": slots[o] = ["counter"]
    elif v == STATE: slots[o] = ["p"]
    elif v == 0xdead0000: slots[o] = ["save", 30]
    elif REG_SEED < v <= REG_SEED + 29: slots[o] = ["save", v - REG_SEED]
    elif SLOT_SEED <= v < SLOT_SEED + frame // 8: slots[o] = ["orig", v - SLOT_SEED]
    else: slots[o] = ["temp"]

# static facts: sp-relative accesses per region, registers written, SIMD use
def sp_offsets(ins):
    out = []
    for i in ins:
        if "[sp" not in i.op_str: continue
        mem = i.op_str[i.op_str.index("[sp"):]
        off = int(mem.split("#")[1].rstrip("]!"), 16) if "#" in mem else 0
        width = 16 if i.mnemonic in ("stp", "ldp") else 8
        out += [off, off + 8] if width == 16 else [off]
    return sorted(set(out))
def written(ins):
    w = set()
    for i in ins:
        if i.mnemonic in ("str", "stp", "b.ne", "cmp", "ret", "nop", "b"): continue
        regs = i.op_str.split(",")
        w.add(regs[0].strip())
        if i.mnemonic == "ldp": w.add(regs[1].strip())
    return sorted(w)
pro = [i for i in insns if i.address < header]
body = [i for i in insns if header <= i.address < exitpc]
epi = [i for i in insns if i.address >= exitpc]
adr = [i for i in body + pro if i.mnemonic == "adr"]
assert len(adr) == 1
rc_base = int(adr[0].op_str.split("#")[1], 16)
simd = any(any(t in i.op_str for t in ("v", "q", "d", "s")) and i.mnemonic not in ("sub", "add", "ldp", "stp", "ldr", "str", "adr", "subs", "bic") for i in insns)
print(json.dumps({"entry": entry, "size": size, "ninsns": len(insns), "header": header,
                  "exit": exitpc, "ret": retpc, "frame": frame, "rc_base": rc_base,
                  "n_pro": len(pro), "n_body": len(body), "n_epi": len(epi),
                  "body_slots": sp_offsets(body), "epi_slots": sp_offsets(epi),
                  "written_pro": written(pro), "written_body": written(body), "written_epi": written(epi),
                  "slots": slots,
                  "lanes": {i: sorted(inv[i]) for i in range(25)}, "counter": counter}, indent=1))
sys.exit(0)
print(json.dumps({"entry": entry, "size": size, "ninsns": len(insns), "header": header,
                  "exit": exitpc, "ret": retpc, "frame": frame,
                  "lanes": {i: sorted(inv[i]) for i in range(25)}, "counter": counter,
                  "sp_at_header": visits[0][2] - sp0}, indent=1))
