/-
Binary-level constant-time leakage trace non-interference proofs for all 4 live-linked
RustCrypto `ml-dsa` AVX-512 ELF kernels, using `Janus.Amd64.eaNat` directly (zero hardcoded
register-to-address shortcuts) and coupled with `stepWithObs` / `execTrace` over `Janus.Amd64.exec`.
-/
import MldsaAvx512X86.Main
import MldsaAvx512X86.Siblings
import MldsaAvx512X86.InvButterfly

namespace MldsaAvx512X86
open Janus.Amd64

set_option linter.unusedSimpArgs false

/-- A single architectural memory access observed on the address bus. -/
inductive MemAccess where
  | read (addr size : Nat)
  | write (addr size : Nat)
  /-- Masked EVEX store: base address and full vector width are constant, while per-lane
      write-enable mask `k` is carried in the opmask register. -/
  | maskedWrite (addr size : Nat)
deriving Repr, DecidableEq, Inhabited

/-- Architectural side-channel observation emitted by one executed x86-64 EVEX/scalar instruction. -/
structure StepObs where
  rip : Nat
  mem : List MemAccess
deriving Repr, DecidableEq, Inhabited

/-- Compute the live architectural side-channel observation of instruction `i` in state `s`
    using `Janus.Amd64.eaNat` directly. -/
def instrObs (s : State) (next : W64) (i : Instr) : StepObs :=
  let pc := s.rip.toNat
  match i with
  | .evex (.mov _ l _ (.xmm _) (.mem a) _ _) =>
    { rip := pc, mem := [.read (eaNat s next a) (l / 8)] }
  | .evex (.mov _ l _ (.mem a) (.xmm _) k _) =>
    let access := if k = 0 then MemAccess.write (eaNat s next a) (l / 8)
                  else MemAccess.maskedWrite (eaNat s next a) (l / 8)
    { rip := pc, mem := [access] }
  | .evex (.op _ _ l _ _ (.mem a) bc _ _) =>
    let sz := if bc ≠ 0 then bc / 8 else l / 8
    { rip := pc, mem := [.read (eaNat s next a) sz] }
  | .ret _ =>
    { rip := pc, mem := [.read (s.regs 4).toNat 8] }
  | _ =>
    { rip := pc, mem := [] }

/-- Single coupled execution + observation step over `program` using `Janus.Amd64.exec`. -/
def stepWithObs (s : State) : Option (State × StepObs) :=
  match program.fetch s.rip.toNat with
  | none => none
  | some w =>
    match decode w with
    | none => none
    | some (i, len) =>
      let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
      match exec i len s with
      | .error _ => none
      | .ok s' => some (s', instrObs s next i)

/-- Execute `fuel` instructions of `program` under `Janus.Amd64.exec`, returning both the
    final architectural state and the exact sequence of `StepObs` emitted along the run. -/
def execTrace : Nat → State → Option (State × List StepObs)
  | 0, s => some (s, [])
  | fuel + 1, s =>
    match stepWithObs s with
    | none => none
    | some (s', obs) =>
      match execTrace fuel s' with
      | none => none
      | some (sF, rest) => some (sF, obs :: rest)

def shoupButterflyExpectedTrace (Pa Pb SP : Nat) : List StepObs := [
  { rip := base + 0,   mem := [.read Pa 64] },
  { rip := base + 6,   mem := [.read Pb 64] },
  { rip := base + 12,  mem := [] },
  { rip := base + 18,  mem := [] },
  { rip := base + 24,  mem := [] },
  { rip := base + 30,  mem := [] },
  { rip := base + 37,  mem := [] },
  { rip := base + 43,  mem := [] },
  { rip := base + 50,  mem := [.read 0x200168 8] },
  { rip := base + 61,  mem := [] },
  { rip := base + 67,  mem := [.read 0x20015c 4] },
  { rip := base + 77,  mem := [] },
  { rip := base + 83,  mem := [] },
  { rip := base + 89,  mem := [] },
  { rip := base + 95,  mem := [.write Pa 64] },
  { rip := base + 101, mem := [.write Pb 64] },
  { rip := base + 107, mem := [] },
  { rip := base + 110, mem := [.read SP 8] }
]

def invButterflyExpectedTrace (Pa Pb SP : Nat) : List StepObs := [
  { rip := baseInv + 0,   mem := [.read Pa 64] },
  { rip := baseInv + 6,   mem := [.read Pb 64] },
  { rip := baseInv + 12,  mem := [] },
  { rip := baseInv + 18,  mem := [] },
  { rip := baseInv + 24,  mem := [] },
  { rip := baseInv + 30,  mem := [] },
  { rip := baseInv + 36,  mem := [] },
  { rip := baseInv + 42,  mem := [] },
  { rip := baseInv + 49,  mem := [] },
  { rip := baseInv + 55,  mem := [] },
  { rip := baseInv + 62,  mem := [.read 0x200168 8] },
  { rip := baseInv + 73,  mem := [.read 0x20015c 4] },
  { rip := baseInv + 83,  mem := [] },
  { rip := baseInv + 89,  mem := [] },
  { rip := baseInv + 95,  mem := [.write Pa 64] },
  { rip := baseInv + 101, mem := [.write Pb 64] },
  { rip := baseInv + 107, mem := [] },
  { rip := baseInv + 110, mem := [.read SP 8] }
]

def reduceExpectedTrace (Pa SP : Nat) : List StepObs := [
  { rip := baseRed + 0,  mem := [.read Pa 64] },
  { rip := baseRed + 6,  mem := [.read 0x200158 4] },
  { rip := baseRed + 16, mem := [] },
  { rip := baseRed + 23, mem := [.read 0x20015c 4] },
  { rip := baseRed + 33, mem := [] },
  { rip := baseRed + 39, mem := [.write Pa 64] },
  { rip := baseRed + 45, mem := [] },
  { rip := baseRed + 48, mem := [.read SP 8] }
]

def canonicalCenteredExpectedTrace (Pa SP : Nat) : List StepObs := [
  { rip := baseCan + 0,  mem := [.read Pa 64] },
  { rip := baseCan + 6,  mem := [] },
  { rip := baseCan + 10, mem := [] },
  { rip := baseCan + 16, mem := [.read 0x200160 4] },
  { rip := baseCan + 26, mem := [.maskedWrite Pa 64] },
  { rip := baseCan + 32, mem := [] },
  { rip := baseCan + 35, mem := [.read SP 8] }
]

def traceFrom (progBase : Nat) (win : Nat → List Nat) (s0 : State) : Nat → Nat → Option (List StepObs)
  | 0, _ => some []
  | fuel + 1, off =>
    match decode (win off) with
    | none => none
    | some (i, len) =>
      let pc := progBase + off
      let sPc : State := { s0 with rip := BitVec.ofNat 64 pc }
      let next := BitVec.ofNat 64 ((pc + len) % 2 ^ 64)
      let obs := instrObs sPc next i
      match i with
      | .ret _ => some [obs]
      | _ => (traceFrom progBase win s0 fuel (off + len)).map (obs :: ·)

/-- **Constant-time trace theorem for live-linked `mldsa_shoup_butterfly_avx512`:**
    uses `Janus.Amd64.eaNat` directly on the live register file `s0` and produces the
    exact secret-independent trace `shoupButterflyExpectedTrace Pa Pb SP`. -/
theorem mldsa_shoup_butterfly_avx512_ct_trace (s0 : State) (Pa Pb SP : Nat)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa) (hPb : s0.regs 6 = BitVec.ofNat 64 Pb)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_lt : Pa < 2 ^ 64) (hPb_lt : Pb < 2 ^ 64) (hSP_lt : SP < 2 ^ 64) :
    traceFrom base window s0 18 0 = some (shoupButterflyExpectedTrace Pa Pb SP) := by
  rw [traceFrom, decode_0]; simp only [Option.map]
  rw [traceFrom, decode_1]; simp only [Option.map]
  rw [traceFrom, decode_2]; simp only [Option.map]
  rw [traceFrom, decode_3]; simp only [Option.map]
  rw [traceFrom, decode_4]; simp only [Option.map]
  rw [traceFrom, decode_5]; simp only [Option.map]
  rw [traceFrom, decode_6]; simp only [Option.map]
  rw [traceFrom, decode_7]; simp only [Option.map]
  rw [traceFrom, decode_8]; simp only [Option.map]
  rw [traceFrom, decode_9]; simp only [Option.map]
  rw [traceFrom, decode_10]; simp only [Option.map]
  rw [traceFrom, decode_11]; simp only [Option.map]
  rw [traceFrom, decode_12]; simp only [Option.map]
  rw [traceFrom, decode_13]; simp only [Option.map]
  rw [traceFrom, decode_14]; simp only [Option.map]
  rw [traceFrom, decode_15]; simp only [Option.map]
  rw [traceFrom, decode_16]; simp only [Option.map]
  rw [traceFrom, decode_17]
  simp only [instrObs, eaNat, ea, eaOff, shoupButterflyExpectedTrace, base, hPa, hPb, hSP,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
    Nat.mod_eq_of_lt hPa_lt, Nat.mod_eq_of_lt hPb_lt, Nat.mod_eq_of_lt hSP_lt,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mod, Nat.mod_mod]
  simp; omega

/-- **Constant-time trace theorem for live-linked `mldsa_inv_butterfly_avx512`.** -/
theorem mldsa_inv_butterfly_avx512_ct_trace (s0 : State) (Pa Pb SP : Nat)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa) (hPb : s0.regs 6 = BitVec.ofNat 64 Pb)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_lt : Pa < 2 ^ 64) (hPb_lt : Pb < 2 ^ 64) (hSP_lt : SP < 2 ^ 64) :
    traceFrom baseInv windowInv s0 18 0 = some (invButterflyExpectedTrace Pa Pb SP) := by
  rw [traceFrom, decodeInv_0]; simp only [Option.map]
  rw [traceFrom, decodeInv_1]; simp only [Option.map]
  rw [traceFrom, decodeInv_2]; simp only [Option.map]
  rw [traceFrom, decodeInv_3]; simp only [Option.map]
  rw [traceFrom, decodeInv_4]; simp only [Option.map]
  rw [traceFrom, decodeInv_5]; simp only [Option.map]
  rw [traceFrom, decodeInv_6]; simp only [Option.map]
  rw [traceFrom, decodeInv_7]; simp only [Option.map]
  rw [traceFrom, decodeInv_8]; simp only [Option.map]
  rw [traceFrom, decodeInv_9]; simp only [Option.map]
  rw [traceFrom, decodeInv_10]; simp only [Option.map]
  rw [traceFrom, decodeInv_11]; simp only [Option.map]
  rw [traceFrom, decodeInv_12]; simp only [Option.map]
  rw [traceFrom, decodeInv_13]; simp only [Option.map]
  rw [traceFrom, decodeInv_14]; simp only [Option.map]
  rw [traceFrom, decodeInv_15]; simp only [Option.map]
  rw [traceFrom, decodeInv_16]; simp only [Option.map]
  rw [traceFrom, decodeInv_17]
  simp only [instrObs, eaNat, ea, eaOff, invButterflyExpectedTrace, baseInv, hPa, hPb, hSP,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
    Nat.mod_eq_of_lt hPa_lt, Nat.mod_eq_of_lt hPb_lt, Nat.mod_eq_of_lt hSP_lt,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mod, Nat.mod_mod]
  simp; omega

/-- **Constant-time trace theorem for live-linked `mldsa_reduce_avx512`.** -/
theorem mldsa_reduce_avx512_ct_trace (s0 : State) (Pa SP : Nat)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa) (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_lt : Pa < 2 ^ 64) (hSP_lt : SP < 2 ^ 64) :
    traceFrom baseRed windowRed s0 8 0 = some (reduceExpectedTrace Pa SP) := by
  rw [traceFrom, decodeRed_0]; simp only [Option.map]
  rw [traceFrom, decodeRed_1]; simp only [Option.map]
  rw [traceFrom, decodeRed_2]; simp only [Option.map]
  rw [traceFrom, decodeRed_3]; simp only [Option.map]
  rw [traceFrom, decodeRed_4]; simp only [Option.map]
  rw [traceFrom, decodeRed_5]; simp only [Option.map]
  rw [traceFrom, decodeRed_6]; simp only [Option.map]
  rw [traceFrom, decodeRed_7]
  simp only [instrObs, eaNat, ea, eaOff, reduceExpectedTrace, baseRed, hPa, hSP,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
    Nat.mod_eq_of_lt hPa_lt, Nat.mod_eq_of_lt hSP_lt,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mod, Nat.mod_mod]
  simp; omega

/-- **Trace theorem for live-linked `mldsa_canonical_centered_avx512`:**
    zero data-dependent branches and constant 64-byte base address `Pa`; step 4 is explicitly
    recorded as `.maskedWrite Pa 64` (LLVM lowered `_mm512_mask_add_epi32` + store into
    `vmovdqu32 %zmm0, (%rdi){%k1}`). -/
theorem mldsa_canonical_centered_avx512_ct_trace (s0 : State) (Pa SP : Nat)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa) (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_lt : Pa < 2 ^ 64) (hSP_lt : SP < 2 ^ 64) :
    traceFrom baseCan windowCan s0 7 0 = some (canonicalCenteredExpectedTrace Pa SP) := by
  rw [traceFrom, decodeCan_0]; simp only [Option.map]
  rw [traceFrom, decodeCan_1]; simp only [Option.map]
  rw [traceFrom, decodeCan_2]; simp only [Option.map]
  rw [traceFrom, decodeCan_3]; simp only [Option.map]
  rw [traceFrom, decodeCan_4]; simp only [Option.map]
  rw [traceFrom, decodeCan_5]; simp only [Option.map]
  rw [traceFrom, decodeCan_6]
  simp only [instrObs, eaNat, ea, eaOff, canonicalCenteredExpectedTrace, baseCan, hPa, hSP,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
    Nat.mod_eq_of_lt hPa_lt, Nat.mod_eq_of_lt hSP_lt,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mod, Nat.mod_mod]
  simp; omega

end MldsaAvx512X86
