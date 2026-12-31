/-
Binary-level correctness proofs of mldsa_high_bits_44 (10 instructions, 35 bytes) and
mldsa_high_bits_6587 (9 instructions, 25 bytes) under Janus x86-64 semantics.
-/
import MldsaX86.Helpers

namespace MldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Headline binary correctness theorem for mldsa_high_bits_44. -/
theorem mldsa_high_bits_44_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_highBits44)
    (hx : (s0.regs 7).truncate 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 11 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = highBits44Spec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_highBits44 + 0) := by simpa using hrip
  let v0 : BitVec 32 := x + BitVec.ofNat 32 127
  let a1 : BitVec 32 := v0 >>> 7
  let p1 : BitVec 32 := a1 * BitVec.ofNat 32 11275
  let c : BitVec 32 := p1 + BitVec.ofNat 32 0x800000
  let r1 : BitVec 32 := c >>> 24
  let res : BitVec 32 := if c.toNat < 0x2c000000 then r1 else 0#32
  -- 0: add $0x7f, %edi
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_flags (n := 10)
    (b := base_highBits44) (off := 0) (len := 3) (dst := 7) (val := v0.setWidth 64)
    (f := (addFlags x (BitVec.ofNat 32 127) false).2)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip0 (by
      rw [step_of_decode decode_hb44_0]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip0,
        rip_toNat_gen (show base_highBits44 + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (0 + 3) < 2 ^ 64 by decide),
        BitVec.truncate_eq_setWidth] at hx ⊢
      rw [hx, addFlags_false_fst])
  -- 1: shr $0x7, %edi
  obtain ⟨s2, hr1, hrip2, hmem2, _, hreg2⟩ := run_step_reg_flags (n := 9)
    (b := base_highBits44) (off := 3) (len := 3) (dst := 7) (val := a1.setWidth 64)
    (f := { cf := some (v0.getLsbD 6), pf := some (parity a1.toNat), af := none,
            zf := some (decide (a1 = 0)), sf := some a1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip1 (by
      rw [step_of_decode decode_hb44_1]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip1, hreg1,
        rip_toNat_gen (show base_highBits44 + 3 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (3 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 2: imul $0x2c0b, %edi, %ecx
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_flags (n := 8)
    (b := base_highBits44) (off := 6) (len := 6) (dst := 1) (val := p1.setWidth 64)
    (f := { cf := some (decide (p1.toInt ≠ a1.toInt * (BitVec.ofNat 32 11275).toInt)),
            ovf := some (decide (p1.toInt ≠ a1.toInt * (BitVec.ofNat 32 11275).toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip2 (by
      rw [step_of_decode decode_hb44_2]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip2, hreg2,
        rip_toNat_gen (show base_highBits44 + 6 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (6 + 6) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]
      rfl)
  -- 3: add $0x800000, %ecx
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_flags (n := 7)
    (b := base_highBits44) (off := 12) (len := 6) (dst := 1) (val := c.setWidth 64)
    (f := (addFlags p1 (BitVec.ofNat 32 0x800000) false).2)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip3 (by
      rw [step_of_decode decode_hb44_3]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip3, hreg3,
        rip_toNat_gen (show base_highBits44 + 12 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (12 + 6) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      rfl)
  -- 4: mov %ecx, %edx
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_noflags (n := 6)
    (b := base_highBits44) (off := 18) (len := 2) (dst := 2) (val := c.setWidth 64)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip4 (by
      rw [step_of_decode decode_hb44_4]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip4, hreg4,
        rip_toNat_gen (show base_highBits44 + 18 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (18 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 5: shr $0x18, %edx
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 5)
    (b := base_highBits44) (off := 20) (len := 3) (dst := 2) (val := r1.setWidth 64)
    (f := { cf := some (c.getLsbD 23), pf := some (parity r1.toNat), af := none,
            zf := some (decide (r1 = 0)), sf := some r1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip5 (by
      rw [step_of_decode decode_hb44_5]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip5, hreg5,
        rip_toNat_gen (show base_highBits44 + 20 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (20 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 6: xor %eax, %eax
  obtain ⟨s7, hr6, hrip7, hmem7, _, hreg7⟩ := run_step_reg_flags (n := 4)
    (b := base_highBits44) (off := 23) (len := 2) (dst := 0) (val := (0#32).setWidth 64)
    (f := logicFlags (0#32))
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip6 (by
      rw [step_of_decode decode_hb44_6]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip6,
        rip_toNat_gen (show base_highBits44 + 23 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (23 + 2) < 2 ^ 64 by decide),
        bv32_xor_self])
  -- 7: cmp $0x2c000000, %ecx
  obtain ⟨s8, hr7, hrip8, hmem8, hfl8, hreg8⟩ := run_step_flags_only (n := 3)
    (b := base_highBits44) (off := 25) (len := 6)
    (f := (subFlags c (BitVec.ofNat 32 0x2c000000) false).2)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip7 (by
      rw [step_of_decode decode_hb44_7]
      have hcx7 : s7.regs 1 = c.setWidth 64 := by
        simp only [hreg7, hreg6, hreg5, hreg4, ite_true, ite_false,
          show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide]
      simp only [exec, execAlu, readLoc, readSrc, State.getReg, hrip7, hcx7,
        rip_toNat_gen (show base_highBits44 + 25 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (25 + 6) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64])
  -- 8: cmovb %edx, %eax
  obtain ⟨s9, hr8, hrip9, hmem9, _, hreg9⟩ := run_step_reg_noflags (n := 2)
    (b := base_highBits44) (off := 31) (len := 3) (dst := 0) (val := res.setWidth 64)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip8 (by
      rw [step_of_decode decode_hb44_8]
      have hdx8 : s8.regs 2 = r1.setWidth 64 := by
        simp only [hreg8, hreg7, hreg6, ite_true, ite_false, show (2 : Nat) ≠ 0 by decide]
      have hax8 : s8.regs 0 = (0#32).setWidth 64 := by
        simp only [hreg8, hreg7, ite_true]
      simp only [exec, readLoc, condition, subFlags, State.getReg, putReg_32, hrip8, hfl8, hdx8, hax8,
        rip_toNat_gen (show base_highBits44 + 31 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (31 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat]
      by_cases hlt : c.toNat < 0x2c000000 <;> simp [hlt, res])
  -- 9: ret
  have hmem9_eq : s9.mem = s0.mem := by
    rw [hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hSP9 : s9.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, ite_false,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 7 by decide, hSP]
  have hr9 := run_ret_exit (b := base_highBits44) (off := 34) (SP := SP)
    (by decide) (by decide) (fetch_highBits44 (by decide)) decode_hb44_9
    hrip9 hSP9 hSPbound (by rw [hmem9_eq]; exact hSPacc) (by rw [hmem9_eq]; exact hra)
  dsimp only at hr9
  let s10 := (s9.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hrun : program.run 11 s0 = .ok (.returned s10) := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
  refine ⟨s10, hrun, ?_, ?_, ?_, ?_⟩
  · simp only [s10, State.setRip, State.setReg, hreg9, ite_true, ite_false,
      show (0 : Nat) ≠ 4 by decide, BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64]
    rfl
  · simp [s10, State.setRip, State.setReg]
  · exact hmem9_eq
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s10, State.setRip, State.setReg, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

/-- Headline binary correctness theorem for mldsa_high_bits_6587. -/
theorem mldsa_high_bits_6587_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_highBits6587)
    (hx : (s0.regs 7).truncate 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 10 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = highBits6587Spec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_highBits6587 + 0) := by simpa using hrip
  let v0 : BitVec 32 := x + BitVec.ofNat 32 127
  let a1 : BitVec 32 := v0 >>> 7
  let sh : BitVec 32 := a1 <<< 10
  let p1 : BitVec 32 := a1 + sh
  let c : BitVec 32 := p1 + BitVec.ofNat 32 0x200000
  let r1 : BitVec 32 := c >>> 22
  let res : BitVec 32 := r1 &&& BitVec.ofNat 32 15
  -- 0: add $0x7f, %edi
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_flags (n := 9)
    (b := base_highBits6587) (off := 0) (len := 3) (dst := 7) (val := v0.setWidth 64)
    (f := (addFlags x (BitVec.ofNat 32 127) false).2)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip0 (by
      rw [step_of_decode decode_hb6587_0]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip0,
        rip_toNat_gen (show base_highBits6587 + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (0 + 3) < 2 ^ 64 by decide),
        BitVec.truncate_eq_setWidth] at hx ⊢
      rw [hx, addFlags_false_fst])
  -- 1: shr $0x7, %edi
  obtain ⟨s2, hr1, hrip2, hmem2, _, hreg2⟩ := run_step_reg_flags (n := 8)
    (b := base_highBits6587) (off := 3) (len := 3) (dst := 7) (val := a1.setWidth 64)
    (f := { cf := some (v0.getLsbD 6), pf := some (parity a1.toNat), af := none,
            zf := some (decide (a1 = 0)), sf := some a1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip1 (by
      rw [step_of_decode decode_hb6587_1]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip1, hreg1,
        rip_toNat_gen (show base_highBits6587 + 3 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (3 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 2: mov %edi, %eax
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_noflags (n := 7)
    (b := base_highBits6587) (off := 6) (len := 2) (dst := 0) (val := a1.setWidth 64)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip2 (by
      rw [step_of_decode decode_hb6587_2]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip2, hreg2,
        rip_toNat_gen (show base_highBits6587 + 6 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (6 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 3: shl $0xa, %edi
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_flags (n := 6)
    (b := base_highBits6587) (off := 8) (len := 3) (dst := 7) (val := sh.setWidth 64)
    (f := { cf := some (a1.getLsbD 22), pf := some (parity sh.toNat), af := none,
            zf := some (decide (sh = 0)), sf := some sh.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip3 (by
      rw [step_of_decode decode_hb6587_3]
      have hdi3 : s3.regs 7 = a1.setWidth 64 := by
        simp only [hreg3, hreg2, ite_true, ite_false, show (7 : Nat) ≠ 0 by decide]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip3, hdi3,
        rip_toNat_gen (show base_highBits6587 + 8 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (8 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 4: add %edi, %eax
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_flags (n := 5)
    (b := base_highBits6587) (off := 11) (len := 2) (dst := 0) (val := p1.setWidth 64)
    (f := (addFlags a1 sh false).2)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip4 (by
      rw [step_of_decode decode_hb6587_4]
      have hax4 : s4.regs 0 = a1.setWidth 64 := by
        simp only [hreg4, hreg3, ite_true, ite_false, show (0 : Nat) ≠ 7 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip4,
        hreg4, hax4, rip_toNat_gen (show base_highBits6587 + 11 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (11 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      rfl)
  -- 5: add $0x200000, %eax
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 4)
    (b := base_highBits6587) (off := 13) (len := 5) (dst := 0) (val := c.setWidth 64)
    (f := (addFlags p1 (BitVec.ofNat 32 0x200000) false).2)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip5 (by
      rw [step_of_decode decode_hb6587_5]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip5, hreg5,
        rip_toNat_gen (show base_highBits6587 + 13 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (13 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      rfl)
  -- 6: shr $0x16, %eax
  obtain ⟨s7, hr6, hrip7, hmem7, _, hreg7⟩ := run_step_reg_flags (n := 3)
    (b := base_highBits6587) (off := 18) (len := 3) (dst := 0) (val := r1.setWidth 64)
    (f := { cf := some (c.getLsbD 21), pf := some (parity r1.toNat), af := none,
            zf := some (decide (r1 = 0)), sf := some r1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip6 (by
      rw [step_of_decode decode_hb6587_6]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip6, hreg6,
        rip_toNat_gen (show base_highBits6587 + 18 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (18 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 7: and $0xf, %eax
  obtain ⟨s8, hr7, hrip8, hmem8, _, hreg8⟩ := run_step_reg_flags (n := 2)
    (b := base_highBits6587) (off := 21) (len := 3) (dst := 0) (val := res.setWidth 64)
    (f := logicFlags res)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip7 (by
      rw [step_of_decode decode_hb6587_7]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip7, hreg7,
        rip_toNat_gen (show base_highBits6587 + 21 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (21 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]
      rfl)
  -- 8: ret
  have hmem8_eq : s8.mem = s0.mem := by
    rw [hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hSP8 : s8.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, ite_false,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 7 by decide, hSP]
  have hr8 := run_ret_exit (b := base_highBits6587) (off := 24) (SP := SP)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) decode_hb6587_8
    hrip8 hSP8 hSPbound (by rw [hmem8_eq]; exact hSPacc) (by rw [hmem8_eq]; exact hra)
  dsimp only at hr8
  let s9 := (s8.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hrun : program.run 10 s0 = .ok (.returned s9) := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  refine ⟨s9, hrun, ?_, ?_, ?_, ?_⟩
  · simp only [s9, State.setRip, State.setReg, hreg8, ite_true, ite_false,
      show (0 : Nat) ≠ 4 by decide, BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64]
    show res = highBits6587Spec x
    unfold highBits6587Spec
    dsimp only [res, r1, c, p1, sh, a1, v0]
    rw [mul_1025_eq_add_shl10]
  · simp [s9, State.setRip, State.setReg]
  · exact hmem8_eq
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s9, State.setRip, State.setReg, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

end MldsaX86
