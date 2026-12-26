#!/usr/bin/env python3
"""Generate per-word Lean proofs that the hand model and the Sail Arm model agree.

Input: a dump of the hand decoder over the objdump words, one line per word,
'<word as decimal>|<repr of RpqBinary.decode word>' (produced by
'lake env lean Bridge/DumpDecode.lean' in the bridge project).

Output: bridge/Bridge/Proofs/<Class>.lean (one theorem 'sim_<hex>' : StepSim w per
word of a proved class) and bridge/Bridge/Proofs.lean importing them.
"""
import re, sys, os

# Classes whose generated proofs check; the others (rev32, memory, SIMD) are covered only
# by the differential test.  Pass a class list as argv[3] to experiment.
PROVED = ["addSubImm", "addSubReg", "logReg", "extr", "adrp", "bl", "bcond", "ret"]

# Branch classes: proved as 'StepSimC' (StepSim plus the 'Cfg' precondition, Bridge/Branch.lean)
# from a proof template; bcond splits on the four flags; the ret template reads X30 (the only
# ret in the objdump is 'ret' = ret x30; other Rn are rejected below).  CHUNK words per generated file so the
# slower bcond proofs build in parallel.
BRANCH = {"bl": "proof_bl.tmpl", "bcond": "proof_bcond.tmpl", "ret": "proof_ret.tmpl"}
CHUNK = {"bl": 8, "bcond": 4, "ret": 8}
HERE = os.path.dirname(os.path.abspath(__file__))

def branch_theorem(w, rep):
    cls, _, inst = parse(rep)
    if cls == "ret": assert inst == "Instr.ret 30", inst
    t = open(os.path.join(HERE, BRANCH[cls])).read()
    return cls, t.replace("{HEX}", f"{w:08x}").replace("{HX}", f"0x{w:08x}#32").replace("{INST}", inst).rstrip()

DECODE_FNS = [l.strip() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "keep_decode.txt")) if l.strip()]

EXEC_FNS = """execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
execute_aarch64_instrs_integer_arithmetic_add_sub_immediate
execute_aarch64_instrs_integer_arithmetic_address_pc_rel
execute_aarch64_instrs_integer_logical_shiftedreg
execute_aarch64_instrs_branch_unconditional_immediate
execute_aarch64_instrs_branch_conditional_cond
execute_aarch64_instrs_branch_unconditional_register
execute_aarch64_instrs_integer_ins_ext_extract_immediate
execute_aarch64_instrs_integer_arithmetic_rev""".split()

CLASS_FNS = {
    "addSubImm": ("execute_aarch64_instrs_integer_arithmetic_add_sub_immediate", []),
    "addSubReg": ("execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg", ["ShiftReg", "DecodeShift", "ROR"]),
    "logReg": ("execute_aarch64_instrs_integer_logical_shiftedreg", ["ShiftReg", "DecodeShift", "ROR"]),
    "extr": ("execute_aarch64_instrs_integer_ins_ext_extract_immediate", []),
    "rev32": ("execute_aarch64_instrs_integer_arithmetic_rev", []),
    "adrp": ("execute_aarch64_instrs_integer_arithmetic_address_pc_rel", []),
    "bcond": ("execute_aarch64_instrs_branch_conditional_cond", ["ConditionHolds", "BranchTo", "BranchNotTaken"]),
    "bl": ("execute_aarch64_instrs_branch_unconditional_immediate", ["BranchTo"]),
    "ret": ("execute_aarch64_instrs_branch_unconditional_register", ["BranchTo"]),
}

def group(w):
    b = lambda hi, lo: (w >> lo) & ((1 << (hi - lo + 1)) - 1)
    if b(31, 31) == 0 and b(28, 25) == 0: return "Reserved"
    if b(31, 31) == 1 and b(28, 25) == 0: return "SME"
    if b(28, 25) == 1: return "Unallocated1"
    if b(28, 25) == 2: return "SVE"
    if b(28, 25) == 3: return "Unallocated2"
    if b(28, 26) == 0b100: return "DataProcImm"
    if b(28, 26) == 0b101: return "BranchExcSys"
    if b(27, 27) == 1 and b(25, 25) == 0: return "LoadStore"
    if b(27, 25) == 0b101: return "DataProcReg"
    return "DataProcFPSIMD"

def read_regs(cls, args):
    """GPRs (< 31) the instruction reads, from the hand decoder's fields."""
    nums = [a for a in args]
    if cls == "addSubImm": regs = [nums[4]]
    elif cls in ("addSubReg",): regs = [nums[4], nums[5]]
    elif cls == "logReg": regs = [nums[4], nums[5]]
    elif cls == "extr": regs = [nums[2], nums[3]]
    elif cls == "rev32": regs = [nums[1]]
    elif cls == "ret": regs = [nums[0]]
    else: regs = []
    out = []
    for r in regs:
        try:
            v = int(r)
        except ValueError:
            continue
        if v < 31 and v not in out: out.append(v)
    return out

def parse(rep):
    rep = rep.replace("RpqBinary.", "")
    m = re.match(r"Instr\.(\w+)\s*(.*)$", rep)
    cls, rest = m.group(1), m.group(2)
    toks = re.findall(r"\([^()]*\)|\S+", rest)
    return cls, toks, rep

CASES = ("rcases (show i = 0" + "".join(f" ∨ i = {j}" for j in range(1, 31)) +
         " by omega) with " + " | ".join(["h"] * 31) + " <;> subst h")

MONAD = ("EStateM.run, bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get, "
         "EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, "
         "Std.ExtDHashMap.get?_insert")

HELPERS = ("Sail.BitVec.extractLsb, andM, orM, Sail.BitVec.slice, toBool, undefined_bitvector, "
           "PreSail.undefined_bitvector, PreSail.choose, trivialChoiceSource, X_read, get_R, read_gpr, X_set, set_R, "
           "write_gpr, PreSail.sail_assert, SP_read, SP_set, Sail.BitVec.zeroExtend, awc_eq0, awc_eq1, "
           "BitVec.join1, BitVec.access, PreSail.undefined_bool, PreSail.undefined_int, PreSail.internal_pick, "
           "undefined_LogicalOp, undefined_ShiftType, PC_read, Zeros, sign_extend, Sail.BitVec.signExtend, "
           "hSP, hEL, awc_flags0, awc_flags1, nzcv_n, nzcv_z, nzcv_c, nzcv_v, shl_int_zero")

HAND = "exec, XSP, setXSP, setX, next, addSubW, Option.bind, setFlags"

def theorem(w, rep):
    cls, toks, inst = parse(rep)
    g = group(w)
    regs = read_regs(cls, toks)
    hx = f"0x{w:08x}#32"
    lines = [f"theorem sim_{w:08x} : StepSim {hx} := by",
             "  intro s st h",
             f"  rw [show decode {hx} = some ({inst}) from by decide +kernel]",
             f"  have dG : ∀ pc, __DecodeA64 pc {hx} = __DecodeA64_{g} pc {hx} := fun pc => by",
             "    unfold __DecodeA64; rfl",
             "  obtain ⟨hr, hsp, hpc, ⟨ps, hps, hN, hZ, hC, hV, hSP, hEL⟩, ⟨see, hsee⟩, ⟨bt, hbt⟩⟩ := h"]
    gs = []
    for r in regs:
        lines.append(f"  have g{r} := hr {r} (by omega); simp only [gprVal] at g{r}")
        gs.append(f"g{r}")
    gl = "".join(", " + x for x in gs)
    lines.append(f"  simp [bridge_step, dG, __DecodeA64_{g}, {MONAD}, hpc, hsee, hbt, hps, hsp{gl}, "
                 "Sail.BitVec.extractLsb, andM, Sail.BitVec.slice, toBool]")
    lines.append("  dsimp [" + ", ".join(DECODE_FNS) + "]")
    ex, extra = CLASS_FNS[cls]
    lines.append(f"  simp [{MONAD}, hpc, hsee, hbt, hps, hsp{gl}, {HELPERS}, {ex}" + "".join(", " + e for e in extra) + f", {HAND}]")
    lines.append("  all_goals (try refine ⟨_, rfl, ?_⟩)")
    lines.append("  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩")
    lines.append("  · intro i hi; have := hr i hi")
    lines.append("    " + CASES + " <;> (simp only [gprVal] at this; simp [gprVal, upd, Std.ExtDHashMap.get?_insert, this, X, shiftBy, logOp, extractLsb_31_0', upd_pc_page, shl_int_zero]; try rfl)")
    lines.append("  all_goals simp [Std.ExtDHashMap.get?_insert, X, shiftBy, logOp, extractLsb_31_0', nzcv_n, nzcv_z, nzcv_c, nzcv_v, *]")
    return cls, "\n".join(lines)

HEADER = """import Bridge.Rel
import Bridge.Arith

/-! Generated by sail/gen_proofs.py: per-word simulation theorems ({cls}). -/

open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary

namespace Bridge
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

"""

def main():
    dump, outdir = sys.argv[1], sys.argv[2]
    only = sys.argv[3].split(",") if len(sys.argv) > 3 and sys.argv[3] else None
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else None
    by_cls = {}
    for line in open(dump):
        line = line.strip()
        if "|" not in line: continue
        w, rep = line.split("|", 1)
        if rep == "none": continue
        cls = parse(rep)[0]
        if cls not in (only or PROVED): continue
        by_cls.setdefault(cls, []).append((int(w), rep))
    os.makedirs(os.path.join(outdir, "Proofs"), exist_ok=True)
    mods, thms = [], []
    for f in os.listdir(os.path.join(outdir, "Proofs")):
        if f.endswith(".lean"): os.remove(os.path.join(outdir, "Proofs", f))
    for cls, items in sorted(by_cls.items()):
        items = sorted(set(items))
        if limit: items = items[:limit]
        name = cls[0].upper() + cls[1:]
        if cls in BRANCH:
            n = CHUNK[cls]
            chunks = [items[i:i + n] for i in range(0, len(items), n)]
            hdr = HEADER.format(cls=cls).replace("import Bridge.Rel\nimport Bridge.Arith\n", "import Bridge.Branch\n")
            for k, ch in enumerate(chunks):
                body = hdr + "\n\n".join(branch_theorem(w, rep)[1] for w, rep in ch) + "\n\nend Bridge\n"
                m = name if len(chunks) == 1 else f"{name}{k + 1}"
                open(os.path.join(outdir, "Proofs", m + ".lean"), "w").write(body)
                mods.append(m)
        else:
            body = HEADER.format(cls=cls) + "\n\n".join(theorem(w, rep)[1] for w, rep in items) + "\n\nend Bridge\n"
            open(os.path.join(outdir, "Proofs", name + ".lean"), "w").write(body)
            mods.append(name)
        thms += [f"Bridge.sim_{w:08x}" for w, _ in items]
    open(os.path.join(outdir, "Proofs.lean"), "w").write(
        "".join(f"import Bridge.Proofs.{m}\n" for m in mods) +
        "\n/-! Generated by sail/gen_proofs.py: all per-word simulation theorems. -/\n")
    open(os.path.join(outdir, "..", "Axioms.lean"), "w").write(
        "import Bridge.Proofs\n\n/-! Generated by sail/gen_proofs.py: axioms used by every per-word theorem.\n"
        "Expected: only propext, Classical.choice, Quot.sound. -/\n\n" +
        "".join(f"#print axioms {t}\n" for t in thms))
    print(" ".join(mods), len(thms))

if __name__ == "__main__":
    main()
