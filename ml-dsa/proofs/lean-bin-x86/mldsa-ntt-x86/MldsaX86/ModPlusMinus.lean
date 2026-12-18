/-
Binary-level correctness proof of mldsa_mod_plus_minus (18 instructions, 69 bytes)
under Janus x86-64 semantics.
-/
import MldsaX86.Helpers

namespace MldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Headline binary correctness theorem for mldsa_mod_plus_minus (centered reduction mod+- 2^13).
Uses the two System V x86-64 red-zone bytes [SP - 2, SP) for ctutils barriers. -/
theorem mldsa_mod_plus_minus_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_modPlusMinus)
    (hx : (s0.regs 7).truncate 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 2 ≤ SP)
    (hRZacc : s0.mem.accessible (SP - 2) 2 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 19 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = modPlusMinusSpec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 2 ≤ a ∧ a < SP) → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hRZ1_w : s0.mem.accessible (SP - 1) 1 true = true :=
    accessible_sub s0.mem hRZacc (Or.inr rfl) (by omega) (by omega)
  have hRZ1_r : s0.mem.accessible (SP - 1) 1 false = true :=
    accessible_sub s0.mem hRZacc (Or.inl rfl) (by omega) (by omega)
  have hRZ2_w : s0.mem.accessible (SP - 2) 1 true = true :=
    accessible_sub s0.mem hRZacc (Or.inr rfl) (by omega) (by omega)
  have hRZ2_r : s0.mem.accessible (SP - 2) 1 false = true :=
    accessible_sub s0.mem hRZacc (Or.inl rfl) (by omega) (by omega)
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_modPlusMinus + 0) := by simpa using hrip
  let raw : BitVec 32 := x &&& BitVec.ofNat 32 8191
  let alt : BitVec 32 := raw + BitVec.ofNat 32 (q - 8192)
  let cond : Bool := decide (raw.toNat < 4097)
  let cbyte : BitVec 8 := if cond then 1#8 else 0#8
  let res : BitVec 32 := if raw.toNat < 4097 then raw else alt
  -- 0: and $0x1fff, %edi
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_flags (n := 18)
    (b := base_modPlusMinus) (off := 0) (len := 6) (dst := 7) (val := raw.setWidth 64)
    (f := logicFlags raw)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip0 (by
      rw [step_of_decode decode_mpm_0]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip0,
        rip_toNat_gen (show base_modPlusMinus + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (0 + 6) < 2 ^ 64 by decide),
        BitVec.truncate_eq_setWidth] at hx ⊢
      rw [hx])
  -- 1: movb $1, -1(%rsp)
  let m1 : Memory := s0.mem.writeLE (SP - 1) 1 1
  let s2 : State := ({ s1 with mem := m1 }).setRip (BitVec.ofNat 64 (base_modPlusMinus + 11))
  have hSP1 : s1.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg1, ite_false, show (4 : Nat) ≠ 7 by decide, hSP]
  have hs1 : Janus.Amd64.step (window_modPlusMinus 6) s1 = .ok s2 := by
    rw [step_of_decode decode_mpm_1]
    simp only [exec, readSrc, writeLoc, store, ea, eaOff, hrip1, hSP1, hmem1,
      rip_toNat_gen (show base_modPlusMinus + 6 < 2 ^ 64 by decide), Nat.add_assoc,
      Nat.mod_eq_of_lt (show base_modPlusMinus + (6 + 5) < 2 ^ 64 by decide),
      Bool.false_eq_true, ite_false]
    have haddr : (BitVec.ofNat 64 SP + 0 + BitVec.ofNat 64 0xffffffffffffffff).toNat = SP - 1 := by
      change (BitVec.ofNat 64 SP + 0#64 + BitVec.ofNat 64 0xffffffffffffffff).toNat = SP - 1
      rw [BitVec.add_zero]; exact sp_add_neg1 hSPge (by omega)
    have h1 : (8 : Nat) / 8 = 1 := rfl
    simp only [haddr, h1, hRZ1_r, hRZ1_w, ite_true, show (1#8).toNat = 1 from rfl]
    rfl
  have hr1 : program.run 18 s1 = program.run 17 s2 :=
    Program.run_succ_step (by rw [hrip1]; exact rip_ne_exit_gen (by decide) (by decide))
      (stub_none _) (by rw [hrip1, rip_toNat_gen (by decide)]; exact fetch_modPlusMinus (by decide)) hs1
  have hrip2 : s2.rip = BitVec.ofNat 64 (base_modPlusMinus + 11) := rfl
  -- 2: lea -1(%rsp), %rax
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_noflags (n := 16)
    (b := base_modPlusMinus) (off := 11) (len := 5) (dst := 0)
    (val := BitVec.ofNat 64 SP + 0 + BitVec.ofNat 64 0xffffffffffffffff)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip2 (by
      rw [step_of_decode decode_mpm_2]
      have hSP2 : s2.regs 4 = BitVec.ofNat 64 SP := hSP1
      simp only [exec, ea, eaOff, putReg_64, hrip2, hSP2,
        rip_toNat_gen (show base_modPlusMinus + 11 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (11 + 5) < 2 ^ 64 by decide),
        Bool.false_eq_true, ite_false, BitVec.setWidth_eq])
  -- 3: movzbl -1(%rsp), %eax
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_noflags (n := 15)
    (b := base_modPlusMinus) (off := 16) (len := 5) (dst := 0) (val := (1#32).setWidth 64)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip3 (by
      rw [step_of_decode decode_mpm_3]
      have hSP3 : s3.regs 4 = BitVec.ofNat 64 SP := by
        simp only [hreg3, s2, State.setRip, ite_false, show (4 : Nat) ≠ 0 by decide, hSP1]
      have hmem3_eq : s3.mem = m1 := hmem3
      have hacc : m1.accessible (SP - 1) 1 false = true := by
        unfold m1; rw [accessible_writeLE]; exact hRZ1_r
      have hread : m1.readLE (SP - 1) 1 = 1 := by
        unfold m1; rw [readLE_writeLE_self]
      have haddr : (BitVec.ofNat 64 SP + 0 + BitVec.ofNat 64 0xffffffffffffffff).toNat = SP - 1 := by
        change (BitVec.ofNat 64 SP + 0#64 + BitVec.ofNat 64 0xffffffffffffffff).toNat = SP - 1
        rw [BitVec.add_zero]; exact sp_add_neg1 hSPge (by omega)
      simp only [exec, readLoc, load, ea, eaOff, putReg_32, hrip3, hSP3, hmem3_eq,
        rip_toNat_gen (show base_modPlusMinus + 16 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (16 + 5) < 2 ^ 64 by decide),
        Bool.false_eq_true, ite_false, haddr, show (8 : Nat) / 8 = 1 from rfl, hacc, hread, ite_true]
      rfl)
  -- 4: mov $0x7fe001, %ecx
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_noflags (n := 14)
    (b := base_modPlusMinus) (off := 21) (len := 5) (dst := 1) (val := (BitVec.ofNat 32 q).setWidth 64)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip4 (by
      rw [step_of_decode decode_mpm_4]
      simp only [exec, readSrc, writeLoc, putReg_32, hrip4,
        rip_toNat_gen (show base_modPlusMinus + 21 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (21 + 5) < 2 ^ 64 by decide)]
      rfl)
  -- 5: xor %edx, %edx
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 13)
    (b := base_modPlusMinus) (off := 26) (len := 2) (dst := 2) (val := (0#32).setWidth 64)
    (f := logicFlags (0#32))
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip5 (by
      rw [step_of_decode decode_mpm_5]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip5,
        rip_toNat_gen (show base_modPlusMinus + 26 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (26 + 2) < 2 ^ 64 by decide),
        bv32_xor_self])
  -- 6: test %al, %al
  obtain ⟨s7, hr6, hrip7, hmem7, hfl7, hreg7⟩ := run_step_flags_only (n := 12)
    (b := base_modPlusMinus) (off := 28) (len := 2)
    (f := logicFlags (1#8))
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip6 (by
      rw [step_of_decode decode_mpm_6]
      have hax6 : s6.regs 0 = (1#32).setWidth 64 := by
        simp only [hreg6, hreg5, hreg4, ite_true, ite_false,
          show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide]
      simp only [exec, readLoc, readSrc, State.getReg, hrip6, hax6,
        rip_toNat_gen (show base_modPlusMinus + 28 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (28 + 2) < 2 ^ 64 by decide)]
      rfl)
  -- 7: cmovne %edx, %ecx  (ZF = false since 1#8 ≠ 0#8, so ecx := 0)
  obtain ⟨s8, hr7, hrip8, hmem8, _, hreg8⟩ := run_step_reg_noflags (n := 11)
    (b := base_modPlusMinus) (off := 30) (len := 3) (dst := 1) (val := (0#32).setWidth 64)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip7 (by
      rw [step_of_decode decode_mpm_7]
      have hdx7 : s7.regs 2 = (0#32).setWidth 64 := by
        simp only [hreg7, hreg6, ite_true]
      simp only [exec, readLoc, condition, logicFlags, State.getReg, putReg_32, hrip7, hfl7, hdx7,
        rip_toNat_gen (show base_modPlusMinus + 30 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (30 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64]
      rfl)
  -- 8: mov %edi, %eax
  obtain ⟨s9, hr8, hrip9, hmem9, _, hreg9⟩ := run_step_reg_noflags (n := 10)
    (b := base_modPlusMinus) (off := 33) (len := 2) (dst := 0) (val := raw.setWidth 64)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip8 (by
      rw [step_of_decode decode_mpm_8]
      have hdi8 : s8.regs 7 = raw.setWidth 64 := by
        simp only [hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, s2, State.setRip, hreg1, ite_true, ite_false,
          show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip8, hdi8,
        rip_toNat_gen (show base_modPlusMinus + 33 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (33 + 2) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64])
  -- 9: sub %ecx, %eax  (raw - 0 = raw)
  obtain ⟨s10, hr9, hrip10, hmem10, _, hreg10⟩ := run_step_reg_flags (n := 9)
    (b := base_modPlusMinus) (off := 35) (len := 2) (dst := 0) (val := raw.setWidth 64)
    (f := (subFlags raw (0#32) false).2)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip9 (by
      rw [step_of_decode decode_mpm_9]
      have hcx9 : s9.regs 1 = (0#32).setWidth 64 := by
        simp only [hreg9, hreg8, ite_true, ite_false, show (1 : Nat) ≠ 0 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip9,
        hreg9, hcx9, rip_toNat_gen (show base_modPlusMinus + 35 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (35 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, subFlags_false_fst, BitVec.sub_zero])
  -- 10: add $0x7fc001, %eax
  obtain ⟨s11, hr10, hrip11, hmem11, _, hreg11⟩ := run_step_reg_flags (n := 8)
    (b := base_modPlusMinus) (off := 37) (len := 5) (dst := 0) (val := alt.setWidth 64)
    (f := (addFlags raw (BitVec.ofNat 32 8372225) false).2)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip10 (by
      rw [step_of_decode decode_mpm_10]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip10, hreg10,
        rip_toNat_gen (show base_modPlusMinus + 37 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (37 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      rfl)
  -- 11: cmp $0x1001, %edi
  obtain ⟨s12, hr11, hrip12, hmem12, hfl12, hreg12⟩ := run_step_flags_only (n := 7)
    (b := base_modPlusMinus) (off := 42) (len := 6)
    (f := (subFlags raw (BitVec.ofNat 32 4097) false).2)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip11 (by
      rw [step_of_decode decode_mpm_11]
      have hdi11 : s11.regs 7 = raw.setWidth 64 := by
        simp only [hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, s2, State.setRip, hreg1,
          ite_true, ite_false, show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide,
          show (7 : Nat) ≠ 2 by decide]
      simp only [exec, execAlu, readLoc, readSrc, State.getReg, hrip11, hdi11,
        rip_toNat_gen (show base_modPlusMinus + 42 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (42 + 6) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64])
  -- 12: setb -2(%rsp)
  let m2 : Memory := m1.writeLE (SP - 2) 1 cbyte.toNat
  let s13 : State := ({ s12 with mem := m2 }).setRip (BitVec.ofNat 64 (base_modPlusMinus + 53))
  have hmem12_eq : s12.mem = m1 := by
    rw [hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3]; rfl
  have hSP12 : s12.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, s2, State.setRip,
      ite_false, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 2 by decide, hSP1]
  have hs12 : Janus.Amd64.step (window_modPlusMinus 48) s12 = .ok s13 := by
    rw [step_of_decode decode_mpm_12]
    have hacc2_w : m1.accessible (SP - 2) 1 true = true := by
      unfold m1; rw [accessible_writeLE]; exact hRZ2_w
    have hacc2_r : m1.accessible (SP - 2) 1 false = true := by
      unfold m1; rw [accessible_writeLE]; exact hRZ2_r
    have haddr : (BitVec.ofNat 64 SP + 0 + BitVec.ofNat 64 0xfffffffffffffffe).toNat = SP - 2 := by
      change (BitVec.ofNat 64 SP + 0#64 + BitVec.ofNat 64 0xfffffffffffffffe).toNat = SP - 2
      rw [BitVec.add_zero]; exact sp_add_neg2 hSPge (by omega)
    have hcond : condition 2 s12.flags = some cond := by
      rw [hfl12]; simp only [condition, subFlags, Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat]; rfl
    simp only [exec, hcond, writeLoc, store, ea, eaOff, hrip12, hSP12, hmem12_eq,
      rip_toNat_gen (show base_modPlusMinus + 48 < 2 ^ 64 by decide), Nat.add_assoc,
      Nat.mod_eq_of_lt (show base_modPlusMinus + (48 + 5) < 2 ^ 64 by decide),
      Bool.false_eq_true, ite_false, haddr, show (8 : Nat) / 8 = 1 from rfl, hacc2_r, hacc2_w, ite_true]
    rfl
  have hr12 : program.run 7 s12 = program.run 6 s13 :=
    Program.run_succ_step (by rw [hrip12]; exact rip_ne_exit_gen (by decide) (by decide))
      (stub_none _) (by rw [hrip12, rip_toNat_gen (by decide)]; exact fetch_modPlusMinus (by decide)) hs12
  have hrip13 : s13.rip = BitVec.ofNat 64 (base_modPlusMinus + 53) := rfl
  -- 13: lea -2(%rsp), %rcx
  obtain ⟨s14, hr13, hrip14, hmem14, _, hreg14⟩ := run_step_reg_noflags (n := 5)
    (b := base_modPlusMinus) (off := 53) (len := 5) (dst := 1)
    (val := BitVec.ofNat 64 SP + 0 + BitVec.ofNat 64 0xfffffffffffffffe)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip13 (by
      rw [step_of_decode decode_mpm_13]
      have hSP13 : s13.regs 4 = BitVec.ofNat 64 SP := hSP12
      simp only [exec, ea, eaOff, putReg_64, hrip13, hSP13,
        rip_toNat_gen (show base_modPlusMinus + 53 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (53 + 5) < 2 ^ 64 by decide),
        Bool.false_eq_true, ite_false, BitVec.setWidth_eq])
  -- 14: movzbl -2(%rsp), %ecx
  obtain ⟨s15, hr14, hrip15, hmem15, _, hreg15⟩ := run_step_reg_noflags (n := 4)
    (b := base_modPlusMinus) (off := 58) (len := 5) (dst := 1) (val := (cbyte.setWidth 32).setWidth 64)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip14 (by
      rw [step_of_decode decode_mpm_14]
      have hSP14 : s14.regs 4 = BitVec.ofNat 64 SP := by
        simp only [hreg14, s13, State.setRip, ite_false, show (4 : Nat) ≠ 1 by decide, hSP12]
      have hmem14_eq : s14.mem = m2 := hmem14
      have hacc : m2.accessible (SP - 2) 1 false = true := by
        unfold m2 m1; rw [accessible_writeLE, accessible_writeLE]; exact hRZ2_r
      have hread : m2.readLE (SP - 2) 1 = cbyte.toNat := by
        unfold m2; rw [readLE_writeLE_self]; exact Nat.mod_eq_of_lt cbyte.isLt
      have haddr : (BitVec.ofNat 64 SP + 0 + BitVec.ofNat 64 0xfffffffffffffffe).toNat = SP - 2 := by
        change (BitVec.ofNat 64 SP + 0#64 + BitVec.ofNat 64 0xfffffffffffffffe).toNat = SP - 2
        rw [BitVec.add_zero]; exact sp_add_neg2 hSPge (by omega)
      simp only [exec, readLoc, load, ea, eaOff, putReg_32, hrip14, hSP14, hmem14_eq,
        rip_toNat_gen (show base_modPlusMinus + 58 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (58 + 5) < 2 ^ 64 by decide),
        Bool.false_eq_true, ite_false, haddr, show (8 : Nat) / 8 = 1 from rfl, hacc, hread, ite_true,
        BitVec.ofNat_toNat, BitVec.setWidth_eq])
  -- 15: test %cl, %cl
  obtain ⟨s16, hr15, hrip16, hmem16, hfl16, hreg16⟩ := run_step_flags_only (n := 3)
    (b := base_modPlusMinus) (off := 63) (len := 2)
    (f := logicFlags cbyte)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip15 (by
      rw [step_of_decode decode_mpm_15]
      have hcl : ((cbyte.setWidth 32).setWidth 64).setWidth 8 = cbyte := by
        ext i hi; simp
      simp only [exec, readLoc, readSrc, State.getReg, hrip15, hreg15, ite_true, hcl, BitVec.and_self,
        rip_toNat_gen (show base_modPlusMinus + 63 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (63 + 2) < 2 ^ 64 by decide)])
  -- 16: cmovne %edi, %eax
  obtain ⟨s17, hr16, hrip17, hmem17, _, hreg17⟩ := run_step_reg_noflags (n := 2)
    (b := base_modPlusMinus) (off := 65) (len := 3) (dst := 0) (val := res.setWidth 64)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) hrip16 (by
      rw [step_of_decode decode_mpm_16]
      have hdi16 : s16.regs 7 = raw.setWidth 64 := by
        simp only [hreg16, hreg15, hreg14, s13, State.setRip, hreg12, hreg11, hreg10, hreg9, hreg8,
          hreg7, hreg6, hreg5, hreg4, hreg3, s2, hreg1, ite_true, ite_false,
          show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 2 by decide]
      have hax16 : s16.regs 0 = alt.setWidth 64 := by
        simp only [hreg16, hreg15, hreg14, s13, State.setRip, hreg12, hreg11, ite_true, ite_false,
          show (0 : Nat) ≠ 1 by decide]
      simp only [exec, readLoc, condition, logicFlags, State.getReg, putReg_32, hrip16, hfl16,
        hdi16, hax16, rip_toNat_gen (show base_modPlusMinus + 65 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_modPlusMinus + (65 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64]
      by_cases hlt : raw.toNat < 4097 <;> simp [hlt, cbyte, cond, res])
  -- 17: ret
  have hmem17_eq : s17.mem = m2 := by
    rw [hmem17, hmem16, hmem15, hmem14]; rfl
  have hSP17 : s17.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg17, hreg16, hreg15, hreg14, s13, State.setRip, ite_false,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, hSP12]
  have hSPacc2 : m2.accessible SP 8 false = true := by
    unfold m2 m1; rw [accessible_writeLE, accessible_writeLE]; exact hSPacc
  have hreadSP : m2.readLE SP 8 = 0 := by
    unfold m2 m1
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  have hr17 := run_ret_exit (b := base_modPlusMinus) (off := 68) (SP := SP)
    (by decide) (by decide) (fetch_modPlusMinus (by decide)) decode_mpm_17
    hrip17 hSP17 hSPbound (by rw [hmem17_eq]; exact hSPacc2) (by rw [hmem17_eq]; exact hreadSP)
  dsimp only at hr17
  let s18 := (s17.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hrun : program.run 19 s0 = .ok (.returned s18) := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15, hr16, hr17]
  refine ⟨s18, hrun, ?_, ?_, ?_, ?_⟩
  · simp only [s18, State.setRip, State.setReg, hreg17, ite_true, ite_false,
      show (0 : Nat) ≠ 4 by decide, BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64]
    rfl
  · simp [s18, State.setRip, State.setReg]
  · intro a ha
    have : s18.mem = m2 := hmem17_eq
    rw [this]; unfold m2 m1
    rw [bytes_writeLE_outside _ (by omega), bytes_writeLE_outside _ (by omega)]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s18, State.setRip, State.setReg, hreg17, hreg16, hreg15, hreg14, s13,
        hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, s2, hreg1]

end MldsaX86
