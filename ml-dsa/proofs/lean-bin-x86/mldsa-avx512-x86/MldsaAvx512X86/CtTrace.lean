/-
Binary-level constant-time leakage trace non-interference proofs for all 4 live-linked
RustCrypto `ml-dsa` AVX-512 ELF kernels, using `Janus.Amd64.eaNat` directly (zero hardcoded
register-to-address shortcuts) and coupled with `stepWithObs` / `execTrace` over `Janus.Amd64.exec`.
-/
import MldsaAvx512X86.Main
import MldsaAvx512X86.Siblings
import MldsaAvx512X86.InvButterfly
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A single architectural memory access observed on the address bus. -/
inductive MemAccess where
  | read (addr size : Nat)
  | write (addr size : Nat)
  /-- Masked EVEX store: base address and full vector width are constant, while per-lane
      write-enable mask `k` is carried in the opmask register (and may be data-dependent). -/
  | maskedWrite (addr size : Nat)
deriving Repr, DecidableEq, Inhabited

/-- Architectural side-channel observation emitted by one executed x86-64 EVEX/scalar instruction. -/
structure StepObs where
  rip : Nat
  mem : List MemAccess
  divOperands : List Nat := []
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
  | .evex (.bcast _ c _ _ (.mem a) _ _) =>
    { rip := pc, mem := [.read (eaNat s next a) (c / 8)] }
  | .div _ w src =>
    let divisor := match src with
      | .reg r => (s.regs r).toNat % 2 ^ w
      | .high r => (s.regs r).toNat / 256 % 256
      | .mem a => s.mem.readLE (eaNat s next a) (w / 8)
    let dividendLo := (s.regs 0).toNat % 2 ^ w
    let dividendHi := if w = 8 then 0 else (s.regs 2).toNat % 2 ^ w
    { rip := pc,
      mem := match src with | .mem a => [.read (eaNat s next a) (w / 8)] | _ => [],
      divOperands := [dividendLo, dividendHi, divisor] }
  | .push _ =>
    { rip := pc, mem := [.write ((s.regs 4 - 8#64).toNat) 8] }
  | .pop _ =>
    { rip := pc, mem := [.read (s.regs 4).toNat 8] }
  | .ret _ =>
    { rip := pc, mem := [.read (s.regs 4).toNat 8] }
  -- Fail-closed: every remaining Instr constructor is explicitly listed.
  -- If a new constructor is added to Janus.Amd64.Instr, this match becomes
  -- incomplete and the CT proofs will not compile until it is classified.
  | .alu _ _ _ _ | .test _ _ _ | .mov _ _ _ | .movx _ _ _ _ _ | .lea _ _ _
  | .unary _ _ _ | .mul1 _ _ _ | .imul _ _ _ _ | .shift _ _ _ _ | .rcx _ _ _ _
  | .shd _ _ _ _ _ | .bit _ _ _ _ | .count _ _ _ _ | .bswap _ _ | .setcc _ _
  | .cmov _ _ _ _ | .jcc _ _ | .jmp _ | .jmpInd _ | .call _ | .callInd _ | .leave | .nop
  | .xchg _ _ _ | .cbw _ | .cwd _ | .flagOp _ | .sseMov _ _ _ | .sseOp _ _ _
  | .pshufd _ _ _ | .pshuflw _ _ _ | .movsd _ _ _ | .pmovmskb _ _ _ | .vmov _ _ _ _
  | .vop _ _ _ _ _ | .vptest _ _ _ | .vpbroadcastb _ _ _ | .vzeroupper | .movdq _ _ _ _
  | .movq _ _ | .xadd _ _ _ | .cmpxchg _ _ _ | .cmpxchgDbl _ _ | .setDF _
  | .movs _ _ | .stos _ _ | .sseArith _ _ _ _ | .sseComi _ _ _ _ | .sseCmp _ _ _ _
  | .cvtsi2f _ _ _ _ | .cvtf2si _ _ _ _ _ | .cvtff _ _ _ | .sseRound _ _ _ _
  | .fpLogic _ _ _ | .andn _ _ _ _ | .blsx _ _ _ _ | .bextr _ _ _ _
  | .bzhi _ _ _ _ | .shiftx _ _ _ _ _ | .rorx _ _ _ _ | .mulx _ _ _ _
  | .pdep _ _ _ _ | .pext _ _ _ _ | .movbe _ _ _ | .vfmas _ _ _ _ _ _ _
  | .locked _ _ _ | .syscall | .envRead _ | .trap _ | .pushfq | .popfq
  | .x87 _ _ | .sse _ | .crypto _ | .avx _ | .evex _ =>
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
  { rip := base + 50,  mem := [.read 0x2004f0 8] },
  { rip := base + 61,  mem := [] },
  { rip := base + 67,  mem := [.read 0x2001bc 4] },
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
  { rip := baseInv + 62,  mem := [.read 0x2004f0 8] },
  { rip := baseInv + 73,  mem := [.read 0x2001bc 4] },
  { rip := baseInv + 83,  mem := [] },
  { rip := baseInv + 89,  mem := [] },
  { rip := baseInv + 95,  mem := [.write Pa 64] },
  { rip := baseInv + 101, mem := [.write Pb 64] },
  { rip := baseInv + 107, mem := [] },
  { rip := baseInv + 110, mem := [.read SP 8] }
]

def reduceExpectedTrace (Pa SP : Nat) : List StepObs := [
  { rip := baseRed + 0,  mem := [.read Pa 64] },
  { rip := baseRed + 6,  mem := [.read 0x200188 4] },
  { rip := baseRed + 16, mem := [] },
  { rip := baseRed + 23, mem := [.read 0x2001bc 4] },
  { rip := baseRed + 33, mem := [] },
  { rip := baseRed + 39, mem := [.write Pa 64] },
  { rip := baseRed + 45, mem := [] },
  { rip := baseRed + 48, mem := [.read SP 8] }
]

def canonicalCenteredExpectedTrace (Pa SP : Nat) : List StepObs := [
  { rip := baseCan + 0,  mem := [.read Pa 64] },
  { rip := baseCan + 6,  mem := [] },
  { rip := baseCan + 10, mem := [] },
  { rip := baseCan + 16, mem := [.read 0x2001d0 4] },
  { rip := baseCan + 26, mem := [.maskedWrite Pa 64] },
  { rip := baseCan + 32, mem := [] },
  { rip := baseCan + 35, mem := [.read SP 8] }
]

/-! ## Compositional live `execTrace` stepping helpers over `Janus.Amd64.exec` -/

private def TraceTo (steps : Nat) (s0 s1 : State) (obs : List StepObs) : Prop :=
  ∀ n, execTrace (n + steps) s0 = (execTrace n s1).map (fun p => (p.1, obs ++ p.2))

private theorem TraceTo.trans {n1 n2 : Nat} {s0 s1 s2 : State} {obs1 obs2 : List StepObs}
    (h1 : TraceTo n1 s0 s1 obs1) (h2 : TraceTo n2 s1 s2 obs2) :
    TraceTo (n1 + n2) s0 s2 (obs1 ++ obs2) := by
  intro n
  rw [show n + (n1 + n2) = (n + n2) + n1 by omega, h1, h2]
  cases execTrace n s2 with
  | none => rfl
  | some p => simp [List.append_assoc]

private theorem TraceTo.single {s0 s1 : State} {w : List Nat} {i : Instr} {len : Nat}
    (hfetch : program.fetch s0.rip.toNat = some w)
    (hdec : decode w = some (i, len))
    (hexec : exec i len s0 = .ok s1) :
    let next := BitVec.ofNat 64 ((s0.rip.toNat + len) % 2 ^ 64)
    TraceTo 1 s0 s1 [instrObs s0 next i] := by
  intro next n
  simp only [execTrace, stepWithObs, hfetch, hdec, hexec, next]
  cases execTrace n s1 <;> simp

private theorem TraceTo.finish {steps : Nat} {s0 sF : State} {obs : List StepObs}
    (h : TraceTo steps s0 sF obs) :
    execTrace steps s0 = some (sF, obs) := by
  have h0 := h 0
  simp [execTrace] at h0
  exact h0

private theorem ct_rip_toNat {b off : Nat} (hlt : b + off < 2 ^ 64) :
    (BitVec.ofNat 64 (b + off)).toNat = b + off := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem ct_next_rip {b off len : Nat} (hlt : b + off + len < 2 ^ 64) :
    BitVec.ofNat 64 (((BitVec.ofNat 64 (b + off)).toNat + len) % 2 ^ 64) =
      BitVec.ofNat 64 (b + (off + len)) := by
  rw [ct_rip_toNat (by omega), Nat.mod_eq_of_lt hlt, Nat.add_assoc]

private theorem ct_eaNat_reg0 (s : State) (next : W64) (r P : Nat)
    (hr : s.regs r = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) :
    eaNat s next { base := some r, index := none, scale := 0, disp := 0, rip := false, fs := false } = P := by
  simp only [eaNat, ea, eaOff, hr, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (0 : BitVec 64).toNat = 0 from rfl]
  omega

private theorem ct_fetch_window (off : Nat) (hoff : off < codeLen := by decide) :
    program.fetch (base + off) = some (window off) := by
  simp only [program, Program.fetch, Program.fetchIn, base, baseCan, baseInv, baseNtt, baseInvNtt,
    baseRed, codeLen, window] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have hc3 : codeInvNtt.length = 3718 := codeInvNtt_length
  have hc4 : codeRed.length = 49 := by decide
  have hc5 : code.length = 111 := by decide
  have h0 : ¬ (0x203f00 ≤ 0x204e80 + off ∧ 0x204e80 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x204e80 + off ∧ 0x204e80 + off < 0x203f30 + codeInv.length) := by omega
  have h2 : ¬ (0x203fa0 ≤ 0x204e80 + off ∧ 0x204e80 + off < 0x203fa0 + codeNtt.length) := by omega
  have h3 : ¬ (0x203fb0 ≤ 0x204e80 + off ∧ 0x204e80 + off < 0x203fb0 + codeInvNtt.length) := by omega
  have h4 : ¬ (0x204e40 ≤ 0x204e80 + off ∧ 0x204e80 + off < 0x204e40 + codeRed.length) := by omega
  have hle : 0x204e80 ≤ 0x204e80 + off := Nat.le_add_right _ _
  have hlt : 0x204e80 + off < 0x204e80 + code.length := by omega
  simp [h0, h1, h2, h3, h4, hle, hlt]

private theorem ct_fetch_windowInv (off : Nat) (hoff : off < codeInvLen := by decide) :
    program.fetch (baseInv + off) = some (windowInv off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, codeInvLen, windowInv] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have h0 : ¬ (0x203f00 ≤ 0x203f30 + off ∧ 0x203f30 + off < 0x203f00 + codeCan.length) := by omega
  have hle : 0x203f30 ≤ 0x203f30 + off := Nat.le_add_right _ _
  have hlt : 0x203f30 + off < 0x203f30 + codeInv.length := by omega
  simp [h0, hle, hlt]

private theorem ct_fetch_windowRed (off : Nat) (hoff : off < codeRedLen := by decide) :
    program.fetch (baseRed + off) = some (windowRed off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt, baseInvNtt,
    baseRed, codeRedLen, windowRed] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have hc3 : codeInvNtt.length = 3718 := codeInvNtt_length
  have hc4 : codeRed.length = 49 := by decide
  have h0 : ¬ (0x203f00 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203f30 + codeInv.length) := by omega
  have h2 : ¬ (0x203fa0 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203fa0 + codeNtt.length) := by omega
  have h3 : ¬ (0x203fb0 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203fb0 + codeInvNtt.length) := by omega
  have hle : 0x204e40 ≤ 0x204e40 + off := Nat.le_add_right _ _
  have hlt : 0x204e40 + off < 0x204e40 + codeRed.length := by omega
  simp [h0, h1, h2, h3, hle, hlt]

private theorem ct_fetch_windowCan (off : Nat) (hoff : off < codeCanLen := by decide) :
    program.fetch (baseCan + off) = some (windowCan off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, codeCanLen, windowCan] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hle : 0x203f00 ≤ 0x203f00 + off := Nat.le_add_right _ _
  have hlt : 0x203f00 + off < 0x203f00 + codeCan.length := by omega
  simp [hle, hlt]

private theorem ct_step_load64 {s : State} {b off len e rd addr : Nat} {w : List Nat} {a : Addr}
    (hlt : b + off + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.evex (.mov e 512 false (.xmm rd) (.mem a) 0 false), len))
    (hea : eaNat s (BitVec.ofNat 64 (b + (off + len))) a = addr)
    (haddr_hi : addr + 64 ≤ 2 ^ 47)
    (hacc : s.mem.accessible addr 64 false = true) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [.read addr 64] }] ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧ s'.mem = s.mem ∧ s'.regs = s.regs := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hrip]; exact ct_next_rip hlt
  let s' : State := { ExecEVEX.setZ s 512 rd (s.mem.readLE addr 64) with
                      rip := BitVec.ofNat 64 (b + (off + len)) }
  have hex : exec (.evex (.mov e 512 false (.xmm rd) (.mem a) 0 false)) len s = .ok s' := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, hea, load,
      show ¬(addr + 64 > 2 ^ 47) by omega, hacc, Bool.false_eq_true, false_and, ↓reduceIte,
      ExecEVEX.done, ExecEVEX.merge, show 512 / 8 = 64 from rfl, s']
    rfl
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  dsimp only at ht; rw [hnext] at ht
  simpa only [instrObs, hripN, hea, show 512 / 8 = 64 from rfl] using ht

private theorem ct_step_store64 {s : State} {b off len e rs addr : Nat} {w : List Nat} {a : Addr}
    (hlt : b + off + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.evex (.mov e 512 false (.mem a) (.xmm rs) 0 false), len))
    (hea : eaNat s (BitVec.ofNat 64 (b + (off + len))) a = addr)
    (haddr_hi : addr + 64 ≤ 2 ^ 47)
    (hacc_r : s.mem.accessible addr 64 false = true)
    (hacc_w : s.mem.accessible addr 64 true = true) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [.write addr 64] }] ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = s.mem.writeLE addr 64 (s.zmm rs) ∧ s'.regs = s.regs := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hrip]; exact ct_next_rip hlt
  let s' : State := { s with mem := s.mem.writeLE addr 64 (s.zmm rs),
                             rip := BitVec.ofNat 64 (b + (off + len)) }
  have hex : exec (.evex (.mov e 512 false (.mem a) (.xmm rs) 0 false)) len s = .ok s' := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.stMasked, ExecEVEX.getZ, hea, store,
      show ¬(addr + 64 > 2 ^ 47) by omega, hacc_r, hacc_w, Bool.false_eq_true, false_and, ↓reduceIte,
      show 512 / 8 = 64 from rfl, s']
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  dsimp only at ht; rw [hnext] at ht
  simpa only [instrObs, hripN, hea, show 512 / 8 = 64 from rfl, ↓reduceIte] using ht

private theorem ct_step_bcastG {s : State} {b off len c rd r : Nat} {w : List Nat}
    (hlt : b + off + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.evex (.bcastG c 512 rd r 0 false), len)) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧ s'.mem = s.mem ∧ s'.regs = s.regs := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hrip]; exact ct_next_rip hlt
  let v := ExecEVEX.repl c 512 ((s.regs r).toNat % 2 ^ c)
  let s' : State := { ExecEVEX.setZ s 512 rd v with rip := BitVec.ofNat 64 (b + (off + len)) }
  have hex : exec (.evex (.bcastG c 512 rd r 0 false)) len s = .ok s' := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.done, ExecEVEX.merge, ↓reduceIte, s', v]
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  simpa only [instrObs, hripN] using ht

private theorem ct_step_op_rr {s : State} {b off len e rd r1 r2 : Nat} {op : EOp} {w : List Nat}
    (hlt : b + off + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.evex (.op op e 512 rd r1 (.xmm r2) 0 0 false), len))
    (hcnt : ExecEVEX.EOp.count op = false := by decide) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧ s'.mem = s.mem ∧ s'.regs = s.regs := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hrip]; exact ct_next_rip hlt
  let v := ExecEVEX.evalOp op e 512 (s.zmm rd) (s.zmm r1) (s.zmm r2)
  let s' : State := { ExecEVEX.setZ s 512 rd v with rip := BitVec.ofNat 64 (b + (off + len)) }
  have hex : exec (.evex (.op op e 512 rd r1 (.xmm r2) 0 0 false)) len s = .ok s' := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, hcnt, Bool.false_eq_true,
      ExecEVEX.done, ExecEVEX.merge, ↓reduceIte, s', v]
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  simpa only [instrObs, hripN] using ht

private theorem ct_step_op_bcast {s : State} {b off len e rd r1 bc sz addr : Nat} {op : EOp}
    {w : List Nat} {a : Addr}
    (hlt : b + off + len < 2 ^ 64)
    (hbc_ne : bc ≠ 0)
    (hsz : bc / 8 = sz)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.evex (.op op e 512 rd r1 (.mem a) bc 0 false), len))
    (hea : eaNat s (BitVec.ofNat 64 (b + (off + len))) a = addr)
    (haddr_hi : addr + sz ≤ 2 ^ 47)
    (hacc : s.mem.accessible addr sz false = true)
    (hcnt : ExecEVEX.EOp.count op = false := by decide) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [.read addr sz] }] ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧ s'.mem = s.mem ∧ s'.regs = s.regs := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hrip]; exact ct_next_rip hlt
  let v := ExecEVEX.evalOp op e 512 (s.zmm rd) (s.zmm r1) (ExecEVEX.repl bc 512 (s.mem.readLE addr sz))
  let s' : State := { ExecEVEX.setZ s 512 rd v with rip := BitVec.ofNat 64 (b + (off + len)) }
  have hbcT : (bc ≠ 0) = True := eq_true hbc_ne
  have hex : exec (.evex (.op op e 512 rd r1 (.mem a) bc 0 false)) len s = .ok s' := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, hea, hcnt, hsz, load,
      show ¬(addr + sz > 2 ^ 47) by omega, hacc, Bool.false_eq_true, hbcT, ↓reduceIte,
      ExecEVEX.done, ExecEVEX.merge, s', v]
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  dsimp only at ht; rw [hnext] at ht
  simpa only [instrObs, hripN, hea, hbcT, ↓reduceIte, hsz] using ht

private theorem ct_step_uop_r {s : State} {b off len e rd r1 imm : Nat} {uop : EUOp} {w : List Nat}
    (hlt : b + off + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.evex (.uop uop e 512 rd (.xmm r1) 0 imm 0 false), len)) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧ s'.mem = s.mem ∧ s'.regs = s.regs := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hrip]; exact ct_next_rip hlt
  let v := ExecEVEX.evalUop uop e 512 (s.zmm r1) imm
  let s' : State := { ExecEVEX.setZ s 512 rd v with rip := BitVec.ofNat 64 (b + (off + len)) }
  have hex : exec (.evex (.uop uop e 512 rd (.xmm r1) 0 imm 0 false)) len s = .ok s' := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, ExecEVEX.done,
      ExecEVEX.merge, ↓reduceIte, s', v]
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  simpa only [instrObs, hripN] using ht

private theorem ct_step_vzeroupper {s : State} {b off len : Nat} {w : List Nat}
    (hlt : b + off + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.vzeroupper, len)) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧ s'.mem = s.mem ∧ s'.regs = s.regs := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hrip]; exact ct_next_rip hlt
  let s' : State :=
    { s with
      ymmHi := fun i => if i < 16 then 0 else s.ymmHi i
      zmmHi := fun i => if i < 16 then 0 else s.zmmHi i
      rip := BitVec.ofNat 64 (b + (off + len)) }
  have hex : exec .vzeroupper len s = .ok s' := by
    simp only [exec, hnext, State.setRip, s']
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  simpa only [instrObs, hripN] using ht

private theorem ct_step_ret0 {s : State} {b off SP : Nat} {w : List Nat}
    (hlt : b + off < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.ret 0, 1))
    (hrsp : s.regs 4 = BitVec.ofNat 64 SP)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hSP_r : s.mem.accessible SP 8 false = true)
    (hra_hi : s.mem.readLE SP 8 < 2 ^ 47) :
    ∃ s', TraceTo 1 s s' [{ rip := b + off, mem := [.read SP 8] }] := by
  have hripN : s.rip.toNat = b + off := by rw [hrip]; exact ct_rip_toNat hlt
  have hSP_64 : SP < 2 ^ 64 := by omega
  have hsp_toNat : (BitVec.ofNat 64 SP).toNat = SP := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSP_64]
  let ra := s.mem.readLE SP 8
  have hra_lt : ra < 2 ^ 64 := by omega
  let s' : State := (s.setReg 4 (BitVec.ofNat 64 SP + BitVec.ofNat 64 (8 + 0))).setRip (BitVec.ofNat 64 ra)
  have hex : exec (.ret 0) 1 s = .ok s' := by
    simp only [exec, load, branchTo, hrsp, hsp_toNat, show ¬(SP + 8 > 2 ^ 47) by omega,
      hSP_r, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hra_lt, hra_hi, ↓reduceIte, s', ra]
  refine ⟨s', ?_⟩
  have ht := TraceTo.single (by rw [hripN]; exact hfetch) hdec hex
  simpa only [instrObs, hripN, hrsp, hsp_toNat] using ht

private theorem ct_allN_true_of (n : Nat) (f : Nat → Bool) (hf : ∀ i < n, f i = true) :
    ExecSSE.allN n f = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold ExecSSE.allN
    rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]
    rfl

private theorem ct_accessible_lane4 (m : Memory) (Pa : Nat) (w : Bool)
    (h : m.accessible Pa 64 w = true) {i : Nat} (hi : i < 16) :
    m.accessible (Pa + i * 4) 4 w = true := by
  unfold Janus.Arm64.Memory.accessible at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hsub⟩ := h.1
    exact ⟨r, hr, ⟨⟨⟨by omega, by omega⟩, hsub.1.2⟩, hsub.2⟩⟩
  · cases h.2 with
    | inl hnw => exact Or.inl hnw
    | inr hall =>
      refine Or.inr fun r hr => ?_
      rcases hall r hr with h1 | h2
      · rcases h1 with hw | hle
        · exact Or.inl (Or.inl hw)
        · exact Or.inl (Or.inr (by omega))
      · exact Or.inr (by omega)

private theorem ct_writeMasked_accessible (m : Memory) (Pa : Nat) (p : Nat → Bool) (v : Nat) :
    ∀ n addr sz w, (ExecAVX.writeMasked m Pa 4 p v n).accessible addr sz w = m.accessible addr sz w := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro addr sz w
    unfold ExecAVX.writeMasked
    split
    · rw [accessible_writeLE]; exact ih addr sz w
    · exact ih addr sz w

private theorem ct_writeMasked_readLE_disjoint (m : Memory) (Pa : Nat) (p : Nat → Bool) (v : Nat) :
    ∀ n SP sz, (SP + sz ≤ Pa ∨ Pa + 4 * n ≤ SP) →
      (ExecAVX.writeMasked m Pa 4 p v n).readLE SP sz = m.readLE SP sz := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro SP sz hdisj
    unfold ExecAVX.writeMasked
    split
    · rw [readLE_writeLE_of_disjoint (m := ExecAVX.writeMasked m Pa 4 p v k) _ (by omega)]
      exact ih SP sz (by omega)
    · exact ih SP sz (by omega)

private theorem ct_ea_shoup_hi32 (s : State) :
    eaNat s (BitVec.ofNat 64 (base + (50 + 11)))
      { base := none, index := none, scale := 0, disp := 18446744073709532723, rip := true, fs := false } = 0x2004f0 := by
  simp only [eaNat, ea, eaOff, base, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem ct_ea_shoup_negQ (s : State) :
    eaNat s (BitVec.ofNat 64 (base + (67 + 10)))
      { base := none, index := none, scale := 0, disp := 18446744073709531887, rip := true, fs := false } = 0x2001bc := by
  simp only [eaNat, ea, eaOff, base, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem ct_ea_inv_hi32 (s : State) :
    eaNat s (BitVec.ofNat 64 (baseInv + (62 + 11)))
      { base := none, index := none, scale := 0, disp := 18446744073709536631, rip := true, fs := false } = 0x2004f0 := by
  simp only [eaNat, ea, eaOff, baseInv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem ct_ea_inv_negQ (s : State) :
    eaNat s (BitVec.ofNat 64 (baseInv + (73 + 10)))
      { base := none, index := none, scale := 0, disp := 18446744073709535801, rip := true, fs := false } = 0x2001bc := by
  simp only [eaNat, ea, eaOff, baseInv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem ct_ea_red_half23 (s : State) :
    eaNat s (BitVec.ofNat 64 (baseRed + (6 + 10)))
      { base := none, index := none, scale := 0, disp := 18446744073709531960, rip := true, fs := false } = 0x200188 := by
  simp only [eaNat, ea, eaOff, baseRed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem ct_ea_red_negQ (s : State) :
    eaNat s (BitVec.ofNat 64 (baseRed + (23 + 10)))
      { base := none, index := none, scale := 0, disp := 18446744073709531995, rip := true, fs := false } = 0x2001bc := by
  simp only [eaNat, ea, eaOff, baseRed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem ct_ea_can_posQ (s : State) :
    eaNat s (BitVec.ofNat 64 (baseCan + (16 + 10)))
      { base := none, index := none, scale := 0, disp := 18446744073709535926, rip := true, fs := false } = 0x2001d0 := by
  simp only [eaNat, ea, eaOff, baseCan, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

/-! ## 1. Live `execTrace` CT theorem & two-run non-interference for `mldsa_shoup_butterfly_avx512` -/

/-- **Live constant-time trace theorem for `mldsa_shoup_butterfly_avx512`:**
    coupled directly with `Janus.Amd64.exec` via `execTrace` and `Janus.Amd64.eaNat`, the full
    18-step PC + memory-address observation trace equals `shoupButterflyExpectedTrace Pa Pb SP`
    for completely arbitrary secret polynomial coefficients and twiddle factors. -/
theorem mldsa_shoup_butterfly_avx512_ct_trace (s0 : State) (Pa Pb SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa) (hPb : s0.regs 6 = BitVec.ofNat 64 Pb)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hPb_hi : Pb + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r : s0.mem.accessible Pa 64 false = true) (hPa_w : s0.mem.accessible Pa 64 true = true)
    (hPb_r : s0.mem.accessible Pb 64 false = true) (hPb_w : s0.mem.accessible Pb 64 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hRoHi_r : s0.mem.accessible 0x2004f0 8 false = true)
    (hRoNegQ_r : s0.mem.accessible 0x2001bc 4 false = true)
    (hSP_disj_a : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hSP_disj_b : SP + 8 ≤ Pb ∨ Pb + 64 ≤ SP)
    (hra_hi : s0.mem.readLE SP 8 < 2 ^ 47) :
    ∃ sF, execTrace 18 s0 = some (sF, shoupButterflyExpectedTrace Pa Pb SP) := by
  obtain ⟨s1,  ht0,  hrip1,  hm1,  hr1⟩  := ct_step_load64 (by decide) (show s0.rip = BitVec.ofNat 64 (base + 0) from hrip) (ct_fetch_window 0) decode_0 (ct_eaNat_reg0 s0 _ 7 Pa hPa (by omega)) hPa_hi hPa_r
  obtain ⟨s2,  ht1,  hrip2,  hm2,  hr2⟩  := ct_step_load64 (by decide) hrip1 (ct_fetch_window 6) decode_1 (ct_eaNat_reg0 s1 _ 6 Pb (by rw [hr1, hPb]) (by omega)) hPb_hi (by rw [hm1]; exact hPb_r)
  obtain ⟨s3,  ht2,  hrip3,  hm3,  hr3⟩  := ct_step_bcastG (by decide) hrip2 (ct_fetch_window 12) decode_2
  obtain ⟨s4,  ht3,  hrip4,  hm4,  hr4⟩  := ct_step_bcastG (by decide) hrip3 (ct_fetch_window 18) decode_3
  obtain ⟨s5,  ht4,  hrip5,  hm5,  hr5⟩  := ct_step_op_rr (by decide) hrip4 (ct_fetch_window 24) decode_4
  obtain ⟨s6,  ht5,  hrip6,  hm6,  hr6⟩  := ct_step_uop_r (by decide) hrip5 (ct_fetch_window 30) decode_5
  obtain ⟨s7,  ht6,  hrip7,  hm7,  hr7⟩  := ct_step_op_rr (by decide) hrip6 (ct_fetch_window 37) decode_6
  obtain ⟨s8,  ht7,  hrip8,  hm8,  hr8⟩  := ct_step_uop_r (by decide) hrip7 (ct_fetch_window 43) decode_7
  have hs8_mem : s8.mem = s0.mem := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hs8_regs : s8.regs = s0.regs := by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
  obtain ⟨s9,  ht8,  hrip9,  hm9,  hr9⟩  := ct_step_op_bcast (by decide) (by decide) rfl hrip8 (ct_fetch_window 50) decode_8 (ct_ea_shoup_hi32 s8) (by decide) (by rw [hs8_mem]; exact hRoHi_r)
  obtain ⟨s10, ht9,  hrip10, hm10, hr10⟩ := ct_step_op_rr (by decide) hrip9 (ct_fetch_window 61) decode_9
  obtain ⟨s11, ht10, hrip11, hm11, hr11⟩ := ct_step_op_bcast (by decide) (by decide) rfl hrip10 (ct_fetch_window 67) decode_10 (ct_ea_shoup_negQ s10) (by decide) (by rw [hm10, hm9, hs8_mem]; exact hRoNegQ_r)
  obtain ⟨s12, ht11, hrip12, hm12, hr12⟩ := ct_step_op_rr (by decide) hrip11 (ct_fetch_window 77) decode_11
  obtain ⟨s13, ht12, hrip13, hm13, hr13⟩ := ct_step_op_rr (by decide) hrip12 (ct_fetch_window 83) decode_12
  obtain ⟨s14, ht13, hrip14, hm14, hr14⟩ := ct_step_op_rr (by decide) hrip13 (ct_fetch_window 89) decode_13
  have hs14_mem : s14.mem = s0.mem := by rw [hm14, hm13, hm12, hm11, hm10, hm9, hs8_mem]
  have hs14_regs : s14.regs = s0.regs := by rw [hr14, hr13, hr12, hr11, hr10, hr9, hs8_regs]
  obtain ⟨s15, ht14, hrip15, hm15, hr15⟩ := ct_step_store64 (by decide) hrip14 (ct_fetch_window 95) decode_14
    (ct_eaNat_reg0 s14 _ 7 Pa (by rw [hs14_regs, hPa]) (by omega)) hPa_hi
    (by rw [hs14_mem]; exact hPa_r) (by rw [hs14_mem]; exact hPa_w)
  obtain ⟨s16, ht15, hrip16, hm16, hr16⟩ := ct_step_store64 (by decide) hrip15 (ct_fetch_window 101) decode_15
    (ct_eaNat_reg0 s15 _ 6 Pb (by rw [hr15, hs14_regs, hPb]) (by omega)) hPb_hi
    (by rw [hm15, accessible_writeLE, hs14_mem]; exact hPb_r)
    (by rw [hm15, accessible_writeLE, hs14_mem]; exact hPb_w)
  obtain ⟨s17, ht16, hrip17, hm17, hr17⟩ := ct_step_vzeroupper (by decide) hrip16 (ct_fetch_window 107) decode_16
  obtain ⟨s18, ht17⟩ := ct_step_ret0 (by decide) hrip17 (ct_fetch_window 110) decode_17
    (by rw [hr17, hr16, hr15, hs14_regs, hSP]) hSP_hi
    (by rw [hm17, hm16, accessible_writeLE, hm15, accessible_writeLE, hs14_mem]; exact hSP_r)
    (by rw [hm17, hm16, readLE_writeLE_of_disjoint _ _ hSP_disj_b, hm15,
            readLE_writeLE_of_disjoint _ _ hSP_disj_a, hs14_mem]; exact hra_hi)
  have hAll : TraceTo 18 s0 s18 (shoupButterflyExpectedTrace Pa Pb SP) := by
    have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
      |>.trans ht8 |>.trans ht9 |>.trans ht10 |>.trans ht11 |>.trans ht12 |>.trans ht13
      |>.trans ht14 |>.trans ht15 |>.trans ht16 |>.trans ht17
    simpa only [shoupButterflyExpectedTrace, List.cons_append, List.nil_append] using h
  exact ⟨s18, hAll.finish⟩

/-- **Two-run constant-time non-interference for `mldsa_shoup_butterfly_avx512`:**
    any two live executions from states `s1`, `s2` with identical public pointers `(Pa, Pb, SP)`
    and arbitrary secret data emit identical 18-step `execTrace` observation sequences. -/
theorem mldsa_shoup_butterfly_avx512_ct_noninterference (s1 s2 : State) (Pa Pb SP : Nat)
    (hrip1 : s1.rip = BitVec.ofNat 64 base) (hrip2 : s2.rip = BitVec.ofNat 64 base)
    (hPa1 : s1.regs 7 = BitVec.ofNat 64 Pa) (hPa2 : s2.regs 7 = BitVec.ofNat 64 Pa)
    (hPb1 : s1.regs 6 = BitVec.ofNat 64 Pb) (hPb2 : s2.regs 6 = BitVec.ofNat 64 Pb)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hPb_hi : Pb + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r1 : s1.mem.accessible Pa 64 false = true) (hPa_w1 : s1.mem.accessible Pa 64 true = true)
    (hPb_r1 : s1.mem.accessible Pb 64 false = true) (hPb_w1 : s1.mem.accessible Pb 64 true = true)
    (hSP_r1 : s1.mem.accessible SP 8 false = true)
    (hRoHi_r1 : s1.mem.accessible 0x2004f0 8 false = true)
    (hRoNegQ_r1 : s1.mem.accessible 0x2001bc 4 false = true)
    (hPa_r2 : s2.mem.accessible Pa 64 false = true) (hPa_w2 : s2.mem.accessible Pa 64 true = true)
    (hPb_r2 : s2.mem.accessible Pb 64 false = true) (hPb_w2 : s2.mem.accessible Pb 64 true = true)
    (hSP_r2 : s2.mem.accessible SP 8 false = true)
    (hRoHi_r2 : s2.mem.accessible 0x2004f0 8 false = true)
    (hRoNegQ_r2 : s2.mem.accessible 0x2001bc 4 false = true)
    (hSP_disj_a : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hSP_disj_b : SP + 8 ≤ Pb ∨ Pb + 64 ≤ SP)
    (hra1 : s1.mem.readLE SP 8 < 2 ^ 47) (hra2 : s2.mem.readLE SP 8 < 2 ^ 47) :
    (execTrace 18 s1).map Prod.snd = (execTrace 18 s2).map Prod.snd := by
  obtain ⟨_, h1⟩ := mldsa_shoup_butterfly_avx512_ct_trace s1 Pa Pb SP hrip1 hPa1 hPb1 hSP1
    hPa_hi hPb_hi hSP_hi hPa_r1 hPa_w1 hPb_r1 hPb_w1 hSP_r1 hRoHi_r1 hRoNegQ_r1 hSP_disj_a hSP_disj_b hra1
  obtain ⟨_, h2⟩ := mldsa_shoup_butterfly_avx512_ct_trace s2 Pa Pb SP hrip2 hPa2 hPb2 hSP2
    hPa_hi hPb_hi hSP_hi hPa_r2 hPa_w2 hPb_r2 hPb_w2 hSP_r2 hRoHi_r2 hRoNegQ_r2 hSP_disj_a hSP_disj_b hra2
  rw [h1, h2]; rfl

/-! ## 2. Live `execTrace` CT theorem & two-run non-interference for `mldsa_inv_butterfly_avx512` -/

/-- **Live constant-time trace theorem for `mldsa_inv_butterfly_avx512`:**
    coupled directly with `Janus.Amd64.exec` via `execTrace` and `Janus.Amd64.eaNat`, the full
    18-step PC + memory-address observation trace equals `invButterflyExpectedTrace Pa Pb SP`
    for completely arbitrary secret polynomial coefficients and twiddle factors. -/
theorem mldsa_inv_butterfly_avx512_ct_trace (s0 : State) (Pa Pb SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 baseInv)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa) (hPb : s0.regs 6 = BitVec.ofNat 64 Pb)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hPb_hi : Pb + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r : s0.mem.accessible Pa 64 false = true) (hPa_w : s0.mem.accessible Pa 64 true = true)
    (hPb_r : s0.mem.accessible Pb 64 false = true) (hPb_w : s0.mem.accessible Pb 64 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hRoHi_r : s0.mem.accessible 0x2004f0 8 false = true)
    (hRoNegQ_r : s0.mem.accessible 0x2001bc 4 false = true)
    (hSP_disj_a : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hSP_disj_b : SP + 8 ≤ Pb ∨ Pb + 64 ≤ SP)
    (hra_hi : s0.mem.readLE SP 8 < 2 ^ 47) :
    ∃ sF, execTrace 18 s0 = some (sF, invButterflyExpectedTrace Pa Pb SP) := by
  obtain ⟨s1,  ht0,  hrip1,  hm1,  hr1⟩  := ct_step_load64 (by decide) (show s0.rip = BitVec.ofNat 64 (baseInv + 0) from hrip) (ct_fetch_windowInv 0) decodeInv_0 (ct_eaNat_reg0 s0 _ 7 Pa hPa (by omega)) hPa_hi hPa_r
  obtain ⟨s2,  ht1,  hrip2,  hm2,  hr2⟩  := ct_step_load64 (by decide) hrip1 (ct_fetch_windowInv 6) decodeInv_1 (ct_eaNat_reg0 s1 _ 6 Pb (by rw [hr1, hPb]) (by omega)) hPb_hi (by rw [hm1]; exact hPb_r)
  obtain ⟨s3,  ht2,  hrip3,  hm3,  hr3⟩  := ct_step_op_rr (by decide) hrip2 (ct_fetch_windowInv 12) decodeInv_2
  obtain ⟨s4,  ht3,  hrip4,  hm4,  hr4⟩  := ct_step_op_rr (by decide) hrip3 (ct_fetch_windowInv 18) decodeInv_3
  obtain ⟨s5,  ht4,  hrip5,  hm5,  hr5⟩  := ct_step_bcastG (by decide) hrip4 (ct_fetch_windowInv 24) decodeInv_4
  obtain ⟨s6,  ht5,  hrip6,  hm6,  hr6⟩  := ct_step_bcastG (by decide) hrip5 (ct_fetch_windowInv 30) decodeInv_5
  obtain ⟨s7,  ht6,  hrip7,  hm7,  hr7⟩  := ct_step_op_rr (by decide) hrip6 (ct_fetch_windowInv 36) decodeInv_6
  obtain ⟨s8,  ht7,  hrip8,  hm8,  hr8⟩  := ct_step_uop_r (by decide) hrip7 (ct_fetch_windowInv 42) decodeInv_7
  obtain ⟨s9,  ht8,  hrip9,  hm9,  hr9⟩  := ct_step_op_rr (by decide) hrip8 (ct_fetch_windowInv 49) decodeInv_8
  obtain ⟨s10, ht9,  hrip10, hm10, hr10⟩ := ct_step_uop_r (by decide) hrip9 (ct_fetch_windowInv 55) decodeInv_9
  have hs10_mem : s10.mem = s0.mem := by rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hs10_regs : s10.regs = s0.regs := by rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
  obtain ⟨s11, ht10, hrip11, hm11, hr11⟩ := ct_step_op_bcast (by decide) (by decide) rfl hrip10 (ct_fetch_windowInv 62) decodeInv_10 (ct_ea_inv_hi32 s10) (by decide) (by rw [hs10_mem]; exact hRoHi_r)
  obtain ⟨s12, ht11, hrip12, hm12, hr12⟩ := ct_step_op_bcast (by decide) (by decide) rfl hrip11 (ct_fetch_windowInv 73) decodeInv_11 (ct_ea_inv_negQ s11) (by decide) (by rw [hm11, hs10_mem]; exact hRoNegQ_r)
  obtain ⟨s13, ht12, hrip13, hm13, hr13⟩ := ct_step_op_rr (by decide) hrip12 (ct_fetch_windowInv 83) decodeInv_12
  obtain ⟨s14, ht13, hrip14, hm14, hr14⟩ := ct_step_op_rr (by decide) hrip13 (ct_fetch_windowInv 89) decodeInv_13
  have hs14_mem : s14.mem = s0.mem := by rw [hm14, hm13, hm12, hm11, hs10_mem]
  have hs14_regs : s14.regs = s0.regs := by rw [hr14, hr13, hr12, hr11, hs10_regs]
  obtain ⟨s15, ht14, hrip15, hm15, hr15⟩ := ct_step_store64 (by decide) hrip14 (ct_fetch_windowInv 95) decodeInv_14
    (ct_eaNat_reg0 s14 _ 7 Pa (by rw [hs14_regs, hPa]) (by omega)) hPa_hi
    (by rw [hs14_mem]; exact hPa_r) (by rw [hs14_mem]; exact hPa_w)
  obtain ⟨s16, ht15, hrip16, hm16, hr16⟩ := ct_step_store64 (by decide) hrip15 (ct_fetch_windowInv 101) decodeInv_15
    (ct_eaNat_reg0 s15 _ 6 Pb (by rw [hr15, hs14_regs, hPb]) (by omega)) hPb_hi
    (by rw [hm15, accessible_writeLE, hs14_mem]; exact hPb_r)
    (by rw [hm15, accessible_writeLE, hs14_mem]; exact hPb_w)
  obtain ⟨s17, ht16, hrip17, hm17, hr17⟩ := ct_step_vzeroupper (by decide) hrip16 (ct_fetch_windowInv 107) decodeInv_16
  obtain ⟨s18, ht17⟩ := ct_step_ret0 (by decide) hrip17 (ct_fetch_windowInv 110) decodeInv_17
    (by rw [hr17, hr16, hr15, hs14_regs, hSP]) hSP_hi
    (by rw [hm17, hm16, accessible_writeLE, hm15, accessible_writeLE, hs14_mem]; exact hSP_r)
    (by rw [hm17, hm16, readLE_writeLE_of_disjoint _ _ hSP_disj_b, hm15,
            readLE_writeLE_of_disjoint _ _ hSP_disj_a, hs14_mem]; exact hra_hi)
  have hAll : TraceTo 18 s0 s18 (invButterflyExpectedTrace Pa Pb SP) := by
    have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
      |>.trans ht8 |>.trans ht9 |>.trans ht10 |>.trans ht11 |>.trans ht12 |>.trans ht13
      |>.trans ht14 |>.trans ht15 |>.trans ht16 |>.trans ht17
    simpa only [invButterflyExpectedTrace, List.cons_append, List.nil_append] using h
  exact ⟨s18, hAll.finish⟩

/-- **Two-run constant-time non-interference for `mldsa_inv_butterfly_avx512`:**
    any two live executions from states `s1`, `s2` with identical public pointers `(Pa, Pb, SP)`
    and arbitrary secret data emit identical 18-step `execTrace` observation sequences. -/
theorem mldsa_inv_butterfly_avx512_ct_noninterference (s1 s2 : State) (Pa Pb SP : Nat)
    (hrip1 : s1.rip = BitVec.ofNat 64 baseInv) (hrip2 : s2.rip = BitVec.ofNat 64 baseInv)
    (hPa1 : s1.regs 7 = BitVec.ofNat 64 Pa) (hPa2 : s2.regs 7 = BitVec.ofNat 64 Pa)
    (hPb1 : s1.regs 6 = BitVec.ofNat 64 Pb) (hPb2 : s2.regs 6 = BitVec.ofNat 64 Pb)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hPb_hi : Pb + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r1 : s1.mem.accessible Pa 64 false = true) (hPa_w1 : s1.mem.accessible Pa 64 true = true)
    (hPb_r1 : s1.mem.accessible Pb 64 false = true) (hPb_w1 : s1.mem.accessible Pb 64 true = true)
    (hSP_r1 : s1.mem.accessible SP 8 false = true)
    (hRoHi_r1 : s1.mem.accessible 0x2004f0 8 false = true)
    (hRoNegQ_r1 : s1.mem.accessible 0x2001bc 4 false = true)
    (hPa_r2 : s2.mem.accessible Pa 64 false = true) (hPa_w2 : s2.mem.accessible Pa 64 true = true)
    (hPb_r2 : s2.mem.accessible Pb 64 false = true) (hPb_w2 : s2.mem.accessible Pb 64 true = true)
    (hSP_r2 : s2.mem.accessible SP 8 false = true)
    (hRoHi_r2 : s2.mem.accessible 0x2004f0 8 false = true)
    (hRoNegQ_r2 : s2.mem.accessible 0x2001bc 4 false = true)
    (hSP_disj_a : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hSP_disj_b : SP + 8 ≤ Pb ∨ Pb + 64 ≤ SP)
    (hra1 : s1.mem.readLE SP 8 < 2 ^ 47) (hra2 : s2.mem.readLE SP 8 < 2 ^ 47) :
    (execTrace 18 s1).map Prod.snd = (execTrace 18 s2).map Prod.snd := by
  obtain ⟨_, h1⟩ := mldsa_inv_butterfly_avx512_ct_trace s1 Pa Pb SP hrip1 hPa1 hPb1 hSP1
    hPa_hi hPb_hi hSP_hi hPa_r1 hPa_w1 hPb_r1 hPb_w1 hSP_r1 hRoHi_r1 hRoNegQ_r1 hSP_disj_a hSP_disj_b hra1
  obtain ⟨_, h2⟩ := mldsa_inv_butterfly_avx512_ct_trace s2 Pa Pb SP hrip2 hPa2 hPb2 hSP2
    hPa_hi hPb_hi hSP_hi hPa_r2 hPa_w2 hPb_r2 hPb_w2 hSP_r2 hRoHi_r2 hRoNegQ_r2 hSP_disj_a hSP_disj_b hra2
  rw [h1, h2]; rfl

/-! ## 3. Live `execTrace` CT theorem & two-run non-interference for `mldsa_reduce_avx512` -/

/-- **Live constant-time trace theorem for `mldsa_reduce_avx512`:**
    coupled directly with `Janus.Amd64.exec` via `execTrace` and `Janus.Amd64.eaNat`, the full
    8-step PC + memory-address observation trace equals `reduceExpectedTrace Pa SP` for
    completely arbitrary secret input lanes. -/
theorem mldsa_reduce_avx512_ct_trace (s0 : State) (Pa SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 baseRed)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r : s0.mem.accessible Pa 64 false = true) (hPa_w : s0.mem.accessible Pa 64 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hRoHalf_r : s0.mem.accessible 0x200188 4 false = true)
    (hRoNegQ_r : s0.mem.accessible 0x2001bc 4 false = true)
    (hSP_disj : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hra_hi : s0.mem.readLE SP 8 < 2 ^ 47) :
    ∃ sF, execTrace 8 s0 = some (sF, reduceExpectedTrace Pa SP) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1⟩ := ct_step_load64 (by decide) (show s0.rip = BitVec.ofNat 64 (baseRed + 0) from hrip) (ct_fetch_windowRed 0) decodeRed_0 (ct_eaNat_reg0 s0 _ 7 Pa hPa (by omega)) hPa_hi hPa_r
  obtain ⟨s2, ht1, hrip2, hm2, hr2⟩ := ct_step_op_bcast (by decide) (by decide) rfl hrip1 (ct_fetch_windowRed 6) decodeRed_1 (ct_ea_red_half23 s1) (by decide) (by rw [hm1]; exact hRoHalf_r)
  obtain ⟨s3, ht2, hrip3, hm3, hr3⟩ := ct_step_uop_r (by decide) hrip2 (ct_fetch_windowRed 16) decodeRed_2
  obtain ⟨s4, ht3, hrip4, hm4, hr4⟩ := ct_step_op_bcast (by decide) (by decide) rfl hrip3 (ct_fetch_windowRed 23) decodeRed_3 (ct_ea_red_negQ s3) (by decide) (by rw [hm3, hm2, hm1]; exact hRoNegQ_r)
  obtain ⟨s5, ht4, hrip5, hm5, hr5⟩ := ct_step_op_rr (by decide) hrip4 (ct_fetch_windowRed 33) decodeRed_4
  have hs5_mem : s5.mem = s0.mem := by rw [hm5, hm4, hm3, hm2, hm1]
  have hs5_regs : s5.regs = s0.regs := by rw [hr5, hr4, hr3, hr2, hr1]
  obtain ⟨s6, ht5, hrip6, hm6, hr6⟩ := ct_step_store64 (by decide) hrip5 (ct_fetch_windowRed 39) decodeRed_5
    (ct_eaNat_reg0 s5 _ 7 Pa (by rw [hs5_regs, hPa]) (by omega)) hPa_hi
    (by rw [hs5_mem]; exact hPa_r) (by rw [hs5_mem]; exact hPa_w)
  obtain ⟨s7, ht6, hrip7, hm7, hr7⟩ := ct_step_vzeroupper (by decide) hrip6 (ct_fetch_windowRed 45) decodeRed_6
  obtain ⟨s8, ht7⟩ := ct_step_ret0 (by decide) hrip7 (ct_fetch_windowRed 48) decodeRed_7
    (by rw [hr7, hr6, hs5_regs, hSP]) hSP_hi
    (by rw [hm7, hm6, accessible_writeLE, hs5_mem]; exact hSP_r)
    (by rw [hm7, hm6, readLE_writeLE_of_disjoint _ _ hSP_disj, hs5_mem]; exact hra_hi)
  have hAll : TraceTo 8 s0 s8 (reduceExpectedTrace Pa SP) := by
    have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
    simpa only [reduceExpectedTrace, List.cons_append, List.nil_append] using h
  exact ⟨s8, hAll.finish⟩

/-- **Two-run constant-time non-interference for `mldsa_reduce_avx512`:**
    any two live executions from states `s1`, `s2` with identical public pointers `(Pa, SP)`
    and arbitrary secret data emit identical 8-step `execTrace` observation sequences. -/
theorem mldsa_reduce_avx512_ct_noninterference (s1 s2 : State) (Pa SP : Nat)
    (hrip1 : s1.rip = BitVec.ofNat 64 baseRed) (hrip2 : s2.rip = BitVec.ofNat 64 baseRed)
    (hPa1 : s1.regs 7 = BitVec.ofNat 64 Pa) (hPa2 : s2.regs 7 = BitVec.ofNat 64 Pa)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r1 : s1.mem.accessible Pa 64 false = true) (hPa_w1 : s1.mem.accessible Pa 64 true = true)
    (hSP_r1 : s1.mem.accessible SP 8 false = true)
    (hRoHalf_r1 : s1.mem.accessible 0x200188 4 false = true)
    (hRoNegQ_r1 : s1.mem.accessible 0x2001bc 4 false = true)
    (hPa_r2 : s2.mem.accessible Pa 64 false = true) (hPa_w2 : s2.mem.accessible Pa 64 true = true)
    (hSP_r2 : s2.mem.accessible SP 8 false = true)
    (hRoHalf_r2 : s2.mem.accessible 0x200188 4 false = true)
    (hRoNegQ_r2 : s2.mem.accessible 0x2001bc 4 false = true)
    (hSP_disj : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hra1 : s1.mem.readLE SP 8 < 2 ^ 47) (hra2 : s2.mem.readLE SP 8 < 2 ^ 47) :
    (execTrace 8 s1).map Prod.snd = (execTrace 8 s2).map Prod.snd := by
  obtain ⟨_, h1⟩ := mldsa_reduce_avx512_ct_trace s1 Pa SP hrip1 hPa1 hSP1
    hPa_hi hSP_hi hPa_r1 hPa_w1 hSP_r1 hRoHalf_r1 hRoNegQ_r1 hSP_disj hra1
  obtain ⟨_, h2⟩ := mldsa_reduce_avx512_ct_trace s2 Pa SP hrip2 hPa2 hSP2
    hPa_hi hSP_hi hPa_r2 hPa_w2 hSP_r2 hRoHalf_r2 hRoNegQ_r2 hSP_disj hra2
  rw [h1, h2]; rfl

/-! ## 4. Live `execTrace` theorem & two-run trace equality for `mldsa_canonical_centered_avx512` -/

/-- **Live PC + base-address trace theorem for `mldsa_canonical_centered_avx512`:**
    coupled directly with `Janus.Amd64.exec` via `execTrace` and `Janus.Amd64.eaNat`, the 7-step
    PC and base-address observation sequence equals `canonicalCenteredExpectedTrace Pa SP` with
    zero data-dependent branches and constant 64-byte base address `Pa`.

    **Honesty / scope caveat (write-mask `k1` is data-dependent):**
    Step 2 (`vpcmpgtd %zmm0, %zmm1, %k1`) computes the per-lane opmask `k1` from the sign of each
    secret input lane, and step 4 (`vmovdqu32 %zmm0, (%rdi){%k1}`, recorded as `.maskedWrite Pa 64`)
    uses that data-dependent write-mask `k1` to suppress writes on non-negative lanes.
    Therefore, this theorem proves **only** that the PC sequence and base-address `eaNat` trace are
    data-independent — it does **not** claim mask-independence of `k1` or rule out
    microarchitectural leakage from masked stores with data-dependent opmasks. -/
theorem mldsa_canonical_centered_avx512_ct_trace (s0 : State) (Pa SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 baseCan)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r : s0.mem.accessible Pa 64 false = true) (hPa_w : s0.mem.accessible Pa 64 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hRoPosQ_r : s0.mem.accessible 0x2001d0 4 false = true)
    (hSP_disj : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hra_hi : s0.mem.readLE SP 8 < 2 ^ 47) :
    ∃ sF, execTrace 7 s0 = some (sF, canonicalCenteredExpectedTrace Pa SP) := by
  -- Step 0: vmovdqu64 (%rdi), %zmm0
  obtain ⟨s1, ht0, hrip1, hm1, hr1⟩ := ct_step_load64 (by decide)
    (show s0.rip = BitVec.ofNat 64 (baseCan + 0) from hrip) (ct_fetch_windowCan 0) decodeCan_0
    (ct_eaNat_reg0 s0 _ 7 Pa hPa (by omega)) hPa_hi hPa_r
  -- Step 1: vpxor %xmm1, %xmm1, %xmm1
  let s2 : State := (s1.setV 128 1 0).setRip (BitVec.ofNat 64 (baseCan + (6 + 4)))
  have ht1 : TraceTo 1 s1 s2 [{ rip := baseCan + 6, mem := [] }] := by
    have hripN : s1.rip.toNat = baseCan + 6 := by rw [hrip1]; exact ct_rip_toNat (by decide)
    have hnext : BitVec.ofNat 64 ((s1.rip.toNat + 4) % 2 ^ 64) = BitVec.ofNat 64 (baseCan + (6 + 4)) := by
      rw [hrip1]; exact ct_next_rip (by decide)
    have hex : exec (.vop .xor 128 1 1 (.xmm 1)) 4 s1 = .ok s2 := by
      simp only [exec, hnext, readV, vecBin, Nat.xor_self, s2]
    have ht := TraceTo.single (by rw [hripN]; exact ct_fetch_windowCan 6) decodeCan_1 hex
    simpa only [instrObs, hripN] using ht
  have hs2_rip : s2.rip = BitVec.ofNat 64 (baseCan + 10) := rfl
  have hs2_mem : s2.mem = s0.mem := hm1
  have hs2_regs : s2.regs = s0.regs := hr1
  -- Step 2: vpcmpgtd %zmm0, %zmm1, %k1
  let pNeg : Nat → Bool := fun i => ExecEVEX.icmp true 6 32 (Janus.Arm64.elem (s2.zmm 1) 32 i) (Janus.Arm64.elem (s2.zmm 0) 32 i)
  let s3 : State := { ExecEVEX.setK s2 1 (ExecSSE.maskN 16 pNeg) with rip := BitVec.ofNat 64 (baseCan + (10 + 6)) }
  have ht2 : TraceTo 1 s2 s3 [{ rip := baseCan + 10, mem := [] }] := by
    have hripN : s2.rip.toNat = baseCan + 10 := by rw [hs2_rip]; exact ct_rip_toNat (by decide)
    have hnext : BitVec.ofNat 64 ((s2.rip.toNat + 6) % 2 ^ 64) = BitVec.ofNat 64 (baseCan + (10 + 6)) := by
      rw [hs2_rip]; exact ct_next_rip (by decide)
    have hex : exec (.evex (.cmp (.int true 6) 32 512 1 1 (.xmm 0) 0 0)) 6 s2 = .ok s3 := by
      simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ,
        ExecEVEX.selected, beq_self_eq_true, Bool.true_or, Bool.true_and, ↓reduceIte, s3, pNeg]
    have ht := TraceTo.single (by rw [hripN]; exact ct_fetch_windowCan 10) decodeCan_2 hex
    simpa only [instrObs, hripN] using ht
  have hs3_rip : s3.rip = BitVec.ofNat 64 (baseCan + 16) := rfl
  have hs3_mem : s3.mem = s0.mem := hs2_mem
  have hs3_regs : s3.regs = s0.regs := hs2_regs
  -- Step 3: vpaddd 0x2001d0(%rip){1to16}, %zmm0, %zmm0
  obtain ⟨s4, ht3, hrip4, hm4, hr4⟩ := ct_step_op_bcast (by decide) (by decide) rfl hs3_rip
    (ct_fetch_windowCan 16) decodeCan_3 (ct_ea_can_posQ s3) (by decide) (by rw [hs3_mem]; exact hRoPosQ_r)
  have hs4_mem : s4.mem = s0.mem := by rw [hm4, hs3_mem]
  have hs4_regs : s4.regs = s0.regs := by rw [hr4, hs3_regs]
  -- Step 4: vmovdqu32 %zmm0, (%rdi){%k1} (masked store with data-dependent k1)
  let mem1 : Memory := ExecAVX.writeMasked s0.mem Pa 4 (fun i => ExecEVEX.kb s4 1 i) (s4.zmm 0) 16
  let s5 : State := { s4 with mem := mem1, rip := BitVec.ofNat 64 (baseCan + (26 + 6)) }
  have ht4 : TraceTo 1 s4 s5 [{ rip := baseCan + 26, mem := [.maskedWrite Pa 64] }] := by
    have hripN : s4.rip.toNat = baseCan + 26 := by rw [hrip4]; exact ct_rip_toNat (by decide)
    have hnext : BitVec.ofNat 64 ((s4.rip.toNat + 6) % 2 ^ 64) = BitVec.ofNat 64 (baseCan + (26 + 6)) := by
      rw [hrip4]; exact ct_next_rip (by decide)
    have hea4 : eaNat s4 (BitVec.ofNat 64 (baseCan + (26 + 6)))
        { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false } = Pa :=
      ct_eaNat_reg0 s4 _ 7 Pa (by rw [hs4_regs, hPa]) (by omega)
    have hall_r : ExecSSE.allN 16 (fun i => !ExecEVEX.kb s4 1 i || s0.mem.accessible (Pa + i * 4) 4 false) = true :=
      ct_allN_true_of 16 _ fun i hi => by rw [ct_accessible_lane4 s0.mem Pa false hPa_r hi, Bool.or_true]
    have hall_w : ExecSSE.allN 16 (fun i => !ExecEVEX.kb s4 1 i || s0.mem.accessible (Pa + i * 4) 4 true) = true :=
      ct_allN_true_of 16 _ fun i hi => by rw [ct_accessible_lane4 s0.mem Pa true hPa_w hi, Bool.or_true]
    have hex : exec (.evex (.mov 32 512 false (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 0) 1 false)) 6 s4 = .ok s5 := by
      simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.stMasked, ExecEVEX.getZ, hea4, hs4_mem,
        show ¬(Pa + 64 > 2 ^ 47) by omega, hall_r, hall_w, Bool.false_eq_true, false_and, ↓reduceIte,
        show 512 / 8 = 64 from rfl, show 32 / 8 = 4 from rfl, show 512 / 32 = 16 from rfl, s5, mem1]
      rfl
    have ht := TraceTo.single (by rw [hripN]; exact ct_fetch_windowCan 26) decodeCan_4 hex
    simpa only [instrObs, hripN, Nat.mod_eq_of_lt (show baseCan + 26 + 6 < 2 ^ 64 by decide),
      Nat.add_assoc, hea4, show 512 / 8 = 64 from rfl, show ¬(1 = 0) by decide, ↓reduceIte] using ht
  -- Step 5: vzeroupper
  obtain ⟨s6, ht5, hrip6, hm6, hr6⟩ := ct_step_vzeroupper (by decide)
    (show s5.rip = BitVec.ofNat 64 (baseCan + 32) from rfl) (ct_fetch_windowCan 32) decodeCan_5
  -- Step 6: ret 0
  obtain ⟨s7, ht6⟩ := ct_step_ret0 (by decide) hrip6 (ct_fetch_windowCan 35) decodeCan_6
    (by rw [hr6]; change s4.regs 4 = _; rw [hs4_regs, hSP]) hSP_hi
    (by rw [hm6]; exact (ct_writeMasked_accessible s0.mem Pa _ _ 16 SP 8 false).trans hSP_r)
    (by rw [hm6]; exact (ct_writeMasked_readLE_disjoint s0.mem Pa _ _ 16 SP 8 (by omega)).symm ▸ hra_hi)
  have hAll : TraceTo 7 s0 s7 (canonicalCenteredExpectedTrace Pa SP) := by
    have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6
    simpa only [canonicalCenteredExpectedTrace, List.cons_append, List.nil_append] using h
  exact ⟨s7, hAll.finish⟩

/-- **Two-run PC + base-address trace equality for `mldsa_canonical_centered_avx512`:**
    any two live executions from states `s1`, `s2` with identical public pointers `(Pa, SP)`
    and arbitrary secret inputs emit identical 7-step `execTrace` PC + base-address sequences.

    **Honesty / scope caveat:** As documented on `mldsa_canonical_centered_avx512_ct_trace`,
    step 4 (`vmovdqu32 %zmm0, (%rdi){%k1}`, recorded as `.maskedWrite Pa 64`) uses a
    data-dependent opmask `k1` determined by the sign of each lane; this theorem proves
    PC + base-address `eaNat` trace equality only, NOT mask-independence of `k1`. -/
theorem mldsa_canonical_centered_avx512_ct_noninterference (s1 s2 : State) (Pa SP : Nat)
    (hrip1 : s1.rip = BitVec.ofNat 64 baseCan) (hrip2 : s2.rip = BitVec.ofNat 64 baseCan)
    (hPa1 : s1.regs 7 = BitVec.ofNat 64 Pa) (hPa2 : s2.regs 7 = BitVec.ofNat 64 Pa)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r1 : s1.mem.accessible Pa 64 false = true) (hPa_w1 : s1.mem.accessible Pa 64 true = true)
    (hSP_r1 : s1.mem.accessible SP 8 false = true)
    (hRoPosQ_r1 : s1.mem.accessible 0x2001d0 4 false = true)
    (hPa_r2 : s2.mem.accessible Pa 64 false = true) (hPa_w2 : s2.mem.accessible Pa 64 true = true)
    (hSP_r2 : s2.mem.accessible SP 8 false = true)
    (hRoPosQ_r2 : s2.mem.accessible 0x2001d0 4 false = true)
    (hSP_disj : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hra1 : s1.mem.readLE SP 8 < 2 ^ 47) (hra2 : s2.mem.readLE SP 8 < 2 ^ 47) :
    (execTrace 7 s1).map Prod.snd = (execTrace 7 s2).map Prod.snd := by
  obtain ⟨_, h1⟩ := mldsa_canonical_centered_avx512_ct_trace s1 Pa SP hrip1 hPa1 hSP1
    hPa_hi hSP_hi hPa_r1 hPa_w1 hSP_r1 hRoPosQ_r1 hSP_disj hra1
  obtain ⟨_, h2⟩ := mldsa_canonical_centered_avx512_ct_trace s2 Pa SP hrip2 hPa2 hSP2
    hPa_hi hSP_hi hPa_r2 hPa_w2 hSP_r2 hRoPosQ_r2 hSP_disj hra2
  rw [h1, h2]; rfl

/-! ## 5. Negative control: secret-divisor distinguishability -/

/-- **Negative control: secret-divisor distinguishability.**
    Two states differing only in a secret divisor (d₁ = 3, d₂ = 7 in RCX)
    produce distinct `instrObs` events for `div rcx`, demonstrating that the
    trace model records variable-time division operands and would reject any
    kernel that uses data-dependent division (KyberSlash-class). -/
theorem div_secret_divisor_not_ct (s1 s2 : State) (next : W64)
    (hrip : s1.rip = s2.rip)
    (h0 : s1.regs 0 = s2.regs 0)
    (h2 : s1.regs 2 = s2.regs 2)
    (hd1 : s1.regs 1 = BitVec.ofNat 64 3)
    (hd2 : s2.regs 1 = BitVec.ofNat 64 7) :
    instrObs s1 next (.div false 64 (.reg 1)) ≠
    instrObs s2 next (.div false 64 (.reg 1)) := by
  simp only [instrObs, hrip, h0, h2, hd1, hd2]
  intro heq
  have := congrArg StepObs.divOperands heq
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨_, _, h3⟩ := this
  simp at h3

end MldsaAvx512X86
