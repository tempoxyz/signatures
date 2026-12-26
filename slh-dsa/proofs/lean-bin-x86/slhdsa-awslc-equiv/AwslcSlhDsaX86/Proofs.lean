/-
Binary-level Janus x86-64 proofs of all 4 SLH-DSA ADRS ELF kernels:
  1. awslc_slhdsa_adrs_wots (AWS-LC PR #3878 C ELF, 13 insns, 45 bytes)
  2. rc_slhdsa_adrs_wots    (RustCrypto slh-dsa ELF, 13 insns, 45 bytes)
  3. awslc_slhdsa_adrs_fors (AWS-LC PR #3878 C ELF, 11 insns, 39 bytes)
  4. rc_slhdsa_adrs_fors    (RustCrypto slh-dsa ELF, 11 insns, 39 bytes)
-/
import AwslcSlhDsaX86.Helpers

namespace AwslcSlhDsaX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem step_bswap32 {w : List Nat} {s : State} {b off len reg : Nat} (v : BitVec 32)
    (hdec : decode w = some (.bswap 32 reg, len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hb : b + off < 2 ^ 64) (hb2 : b + (off + len) < 2 ^ 64)
    (hreg : (s.regs reg).setWidth 32 = v) :
    Janus.Amd64.step w s =
      .ok ((s.setReg reg ((bswap32 v).setWidth 64)).setRip (BitVec.ofNat 64 (b + (off + len)))) := by
  rw [step_of_decode hdec]
  simp only [exec, State.getReg, putReg_32, hrip, rip_toNat_gen hb, Nat.add_assoc,
    Nat.mod_eq_of_lt hb2, hreg, bswap32, show (32 : Nat) / 8 = 4 from rfl]

private theorem step_bswap64 {w : List Nat} {s : State} {b off len reg : Nat} (v : BitVec 64)
    (hdec : decode w = some (.bswap 64 reg, len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hb : b + off < 2 ^ 64) (hb2 : b + (off + len) < 2 ^ 64)
    (hreg : s.regs reg = v) :
    Janus.Amd64.step w s =
      .ok ((s.setReg reg (bswap64 v)).setRip (BitVec.ofNat 64 (b + (off + len)))) := by
  rw [step_of_decode hdec]
  simp only [exec, State.getReg, putReg_64, hrip, rip_toNat_gen hb, Nat.add_assoc,
    Nat.mod_eq_of_lt hb2, hreg, BitVec.setWidth_eq, bswap64, show (64 : Nat) / 8 = 8 from rfl]

private theorem step_store32_reg {w : List Nat} {s : State} {b off len disp reg : Nat} (P : Nat) (v : BitVec 32)
    (hdec : decode w = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := disp, rip := false, fs := false }) (.loc (.reg reg)), len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hb : b + off < 2 ^ 64) (hb2 : b + (off + len) < 2 ^ 64)
    (hP : s.regs 7 = BitVec.ofNat 64 P)
    (hreg : (s.regs reg).setWidth 32 = v)
    (hPd : P + disp < 2 ^ 64)
    (hacc_r : s.mem.accessible (P + disp) 4 false = true)
    (hacc_w : s.mem.accessible (P + disp) 4 true = true) :
    Janus.Amd64.step w s =
      .ok ({ s with mem := s.mem.writeLE (P + disp) 4 v.toNat }.setRip (BitVec.ofNat 64 (b + (off + len)))) := by
  rw [step_of_decode hdec]
  have haddr : (BitVec.ofNat 64 P + 0 + BitVec.ofNat 64 disp).toNat = P + disp := addr_add_disp hPd
  simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, readSrc, readLoc, writeLoc, store,
    State.getReg, hrip, hP, hreg, rip_toNat_gen hb, Nat.add_assoc, Nat.mod_eq_of_lt hb2,
    haddr, show (32 : Nat) / 8 = 4 from rfl, hacc_r, hacc_w, ite_true]

private theorem step_store32_imm {w : List Nat} {s : State} {b off len disp imm : Nat} (P : Nat)
    (hdec : decode w = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := disp, rip := false, fs := false }) (.imm imm), len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hb : b + off < 2 ^ 64) (hb2 : b + (off + len) < 2 ^ 64)
    (hP : s.regs 7 = BitVec.ofNat 64 P)
    (hPd : P + disp < 2 ^ 64)
    (himm : imm < 2 ^ 32)
    (hacc_r : s.mem.accessible (P + disp) 4 false = true)
    (hacc_w : s.mem.accessible (P + disp) 4 true = true) :
    Janus.Amd64.step w s =
      .ok ({ s with mem := s.mem.writeLE (P + disp) 4 imm }.setRip (BitVec.ofNat 64 (b + (off + len)))) := by
  rw [step_of_decode hdec]
  have haddr : (BitVec.ofNat 64 P + 0 + BitVec.ofNat 64 disp).toNat = P + disp := addr_add_disp hPd
  have hv : (BitVec.ofNat 32 imm).toNat = imm := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt himm
  simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, readSrc, writeLoc, store,
    State.getReg, hrip, hP, rip_toNat_gen hb, Nat.add_assoc, Nat.mod_eq_of_lt hb2,
    haddr, hv, show (32 : Nat) / 8 = 4 from rfl, hacc_r, hacc_w, ite_true]

private theorem step_store64_reg {w : List Nat} {s : State} {b off len disp reg : Nat} (P : Nat) (v : BitVec 64)
    (hdec : decode w = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := disp, rip := false, fs := false }) (.loc (.reg reg)), len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hb : b + off < 2 ^ 64) (hb2 : b + (off + len) < 2 ^ 64)
    (hP : s.regs 7 = BitVec.ofNat 64 P)
    (hreg : s.regs reg = v)
    (hPd : P + disp < 2 ^ 64)
    (hacc_r : s.mem.accessible (P + disp) 8 false = true)
    (hacc_w : s.mem.accessible (P + disp) 8 true = true) :
    Janus.Amd64.step w s =
      .ok ({ s with mem := s.mem.writeLE (P + disp) 8 v.toNat }.setRip (BitVec.ofNat 64 (b + (off + len)))) := by
  rw [step_of_decode hdec]
  have haddr : (BitVec.ofNat 64 P + 0 + BitVec.ofNat 64 disp).toNat = P + disp := addr_add_disp hPd
  simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, readSrc, readLoc, writeLoc, store,
    State.getReg, hrip, hP, hreg, BitVec.setWidth_eq, rip_toNat_gen hb, Nat.add_assoc, Nat.mod_eq_of_lt hb2,
    haddr, show (64 : Nat) / 8 = 8 from rfl, hacc_r, hacc_w, ite_true]

private theorem step_store64_zero {w : List Nat} {s : State} {b off len disp : Nat} (P : Nat)
    (hdec : decode w = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := disp, rip := false, fs := false }) (.imm 0), len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hb : b + off < 2 ^ 64) (hb2 : b + (off + len) < 2 ^ 64)
    (hP : s.regs 7 = BitVec.ofNat 64 P)
    (hPd : P + disp < 2 ^ 64)
    (hacc_r : s.mem.accessible (P + disp) 8 false = true)
    (hacc_w : s.mem.accessible (P + disp) 8 true = true) :
    Janus.Amd64.step w s =
      .ok ({ s with mem := s.mem.writeLE (P + disp) 8 0 }.setRip (BitVec.ofNat 64 (b + (off + len)))) := by
  rw [step_of_decode hdec]
  have haddr : (BitVec.ofNat 64 P + 0 + BitVec.ofNat 64 disp).toNat = P + disp := addr_add_disp hPd
  simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, readSrc, writeLoc, store,
    State.getReg, hrip, hP, rip_toNat_gen hb, Nat.add_assoc, Nat.mod_eq_of_lt hb2,
    haddr, show (BitVec.ofNat 64 0).toNat = 0 from rfl, show (64 : Nat) / 8 = 8 from rfl,
    hacc_r, hacc_w, ite_true]

/-- 1. AWS-LC PR #3878 `awslc_slhdsa_adrs_wots` correctness. -/
theorem aws_adrs_wots_correct (s0 : State) (P SP : Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp chain hash : BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 base_aws_wots)
    (hP : s0.regs 7 = BitVec.ofNat 64 P)
    (hlayer : (s0.regs 6).truncate 32 = layer)
    (htree : s0.regs 2 = tree)
    (hkp : (s0.regs 1).truncate 32 = kp)
    (hchain : (s0.regs 8).truncate 32 = chain)
    (hhash : (s0.regs 9).truncate 32 = hash)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPacc : s0.mem.accessible P 32 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, awsProgram.run 14 s0 = .ok (.returned s1) ∧
      s1.mem = adrsWotsMem s0.mem P layer tree kp chain hash ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) := by
  have hPbound : P + 32 ≤ 2 ^ 48 := accessible_bound _ hPacc
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_aws_wots + 0) := by simpa using hrip
  obtain ⟨s1, hr0, hrip1, hmem1, hreg1⟩ := run_step_reg (n := 13) (b := base_aws_wots) (off := 0) (len := 2) (dst := 6) (val := (bswap32 layer).setWidth 64)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip0
    (step_bswap32 layer dec_aw_0 hrip0 (by decide) (by decide) (by simpa [BitVec.truncate_eq_setWidth] using hlayer))
  obtain ⟨s2, hr1, hrip2, hmem2, hreg2⟩ := run_step_reg (n := 12) (b := base_aws_wots) (off := 2) (len := 3) (dst := 2) (val := bswap64 tree)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip1
    (step_bswap64 tree dec_aw_1 hrip1 (by decide) (by decide) (by simp [hreg1, htree]))
  obtain ⟨s3, hr2, hrip3, hmem3, hreg3⟩ := run_step_reg (n := 11) (b := base_aws_wots) (off := 5) (len := 2) (dst := 1) (val := (bswap32 kp).setWidth 64)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip2
    (step_bswap32 kp dec_aw_2 hrip2 (by decide) (by decide) (by simp [hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hkp))
  obtain ⟨s4, hr3, hrip4, hmem4, hreg4⟩ := run_step_reg (n := 10) (b := base_aws_wots) (off := 7) (len := 3) (dst := 8) (val := (bswap32 chain).setWidth 64)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip3
    (step_bswap32 chain dec_aw_3 hrip3 (by decide) (by decide) (by simp [hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hchain))
  obtain ⟨s5, hr4, hrip5, hmem5, hreg5⟩ := run_step_reg (n := 9) (b := base_aws_wots) (off := 10) (len := 3) (dst := 9) (val := (bswap32 hash).setWidth 64)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip4
    (step_bswap32 hash dec_aw_4 hrip4 (by decide) (by decide) (by simp [hreg4, hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hhash))
  have hm5 : s5.mem = s0.mem := by rw [hmem5, hmem4, hmem3, hmem2, hmem1]
  have hP5 : s5.regs 7 = BitVec.ofNat 64 P := by simp [hreg5, hreg4, hreg3, hreg2, hreg1, hP]
  obtain ⟨s6, hr5, hrip6, hmem6, hreg6⟩ := run_step_store (n := 8) (b := base_aws_wots) (off := 13) (len := 2)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip5
    (step_store32_reg P (bswap32 layer) dec_aw_5 hrip5 (by decide) (by decide) hP5 (by simp [hreg5, hreg4, hreg3, hreg2, hreg1, setWidth_32_setWidth_64]) (by omega)
      (by rw [hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s7, hr6, hrip7, hmem7, hreg7⟩ := run_step_store (n := 7) (b := base_aws_wots) (off := 15) (len := 7)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip6
    (step_store32_imm P dec_aw_6 hrip6 (by decide) (by decide) (by rw [hreg6]; exact hP5) (by omega) (by decide)
      (by rw [hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s8, hr7, hrip8, hmem8, hreg8⟩ := run_step_store (n := 6) (b := base_aws_wots) (off := 22) (len := 4)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip7
    (step_store64_reg P (bswap64 tree) dec_aw_7 hrip7 (by decide) (by decide) (by rw [hreg7, hreg6]; exact hP5) (by rw [hreg7, hreg6]; simp [hreg5, hreg4, hreg3, hreg2]) (by omega)
      (by rw [hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s9, hr8, hrip9, hmem9, hreg9⟩ := run_step_store (n := 5) (b := base_aws_wots) (off := 26) (len := 7)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip8
    (step_store32_imm P dec_aw_8 hrip8 (by decide) (by decide) (by rw [hreg8, hreg7, hreg6]; exact hP5) (by omega) (by decide)
      (by rw [hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s10, hr9, hrip10, hmem10, hreg10⟩ := run_step_store (n := 4) (b := base_aws_wots) (off := 33) (len := 3)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip9
    (step_store32_reg P (bswap32 kp) dec_aw_9 hrip9 (by decide) (by decide) (by rw [hreg9, hreg8, hreg7, hreg6]; exact hP5) (by rw [hreg9, hreg8, hreg7, hreg6]; simp [hreg5, hreg4, hreg3, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s11, hr10, hrip11, hmem11, hreg11⟩ := run_step_store (n := 3) (b := base_aws_wots) (off := 36) (len := 4)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip10
    (step_store32_reg P (bswap32 chain) dec_aw_10 hrip10 (by decide) (by decide) (by rw [hreg10, hreg9, hreg8, hreg7, hreg6]; exact hP5) (by rw [hreg10, hreg9, hreg8, hreg7, hreg6]; simp [hreg5, hreg4, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem10, accessible_writeLE, hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem10, accessible_writeLE, hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s12, hr11, hrip12, hmem12, hreg12⟩ := run_step_store (n := 2) (b := base_aws_wots) (off := 40) (len := 4)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_wots (by decide)) hrip11
    (step_store32_reg P (bswap32 hash) dec_aw_11 hrip11 (by decide) (by decide) (by rw [hreg11, hreg10, hreg9, hreg8, hreg7, hreg6]; exact hP5) (by rw [hreg11, hreg10, hreg9, hreg8, hreg7, hreg6]; simp [hreg5, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem11, accessible_writeLE, hmem10, accessible_writeLE, hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem11, accessible_writeLE, hmem10, accessible_writeLE, hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  have hmem_fin : s12.mem = adrsWotsMem s0.mem P layer tree kp chain hash := by
    rw [hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hm5]; rfl
  have hrsp12 : s12.regs 4 = BitVec.ofNat 64 SP := by
    rw [hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6]
    simp [hreg5, hreg4, hreg3, hreg2, hreg1, hSP]
  have hSPacc_fin : s12.mem.accessible SP 8 false = true := by
    rw [hmem_fin]; unfold adrsWotsMem
    simp only [accessible_writeLE]; exact hSPacc
  have hra_fin : s12.mem.readLE SP 8 = 0 := by
    rw [hmem_fin]; unfold adrsWotsMem
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), hra]
  have hret := run_ret_exit aws_stub_none rfl (by decide) (by decide)
    (fetch_aws_wots (by decide)) hrip12 dec_aw_12 hrsp12 hSPbound hSPacc_fin hra_fin
  refine ⟨(s12.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0), ?_, ?_, ?_⟩
  · rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hret]
  · exact hmem_fin
  · simp [State.setRip, State.setReg]

/-- 2. RustCrypto `rc_slhdsa_adrs_wots` correctness. -/
theorem rc_adrs_wots_correct (s0 : State) (P SP : Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp chain hash : BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 base_rc_wots)
    (hP : s0.regs 7 = BitVec.ofNat 64 P)
    (hlayer : (s0.regs 6).truncate 32 = layer)
    (htree : s0.regs 2 = tree)
    (hkp : (s0.regs 1).truncate 32 = kp)
    (hchain : (s0.regs 8).truncate 32 = chain)
    (hhash : (s0.regs 9).truncate 32 = hash)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPacc : s0.mem.accessible P 32 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, rcProgram.run 14 s0 = .ok (.returned s1) ∧
      s1.mem = adrsWotsMem s0.mem P layer tree kp chain hash ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) := by
  have hPbound : P + 32 ≤ 2 ^ 48 := accessible_bound _ hPacc
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_rc_wots + 0) := by simpa using hrip
  obtain ⟨s1, hr0, hrip1, hmem1, hreg1⟩ := run_step_reg (n := 13) (b := base_rc_wots) (off := 0) (len := 2) (dst := 6) (val := (bswap32 layer).setWidth 64)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip0
    (step_bswap32 layer dec_rw_0 hrip0 (by decide) (by decide) (by simpa [BitVec.truncate_eq_setWidth] using hlayer))
  obtain ⟨s2, hr1, hrip2, hmem2, hreg2⟩ := run_step_store (n := 12) (b := base_rc_wots) (off := 2) (len := 2)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip1
    (step_store32_reg P (bswap32 layer) dec_rw_1 hrip1 (by decide) (by decide) (by simp [hreg1, hP]) (by simp [hreg1, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem1]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem1]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s3, hr2, hrip3, hmem3, hreg3⟩ := run_step_store (n := 11) (b := base_rc_wots) (off := 4) (len := 7)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip2
    (step_store32_imm P dec_rw_2 hrip2 (by decide) (by decide) (by rw [hreg2]; simp [hreg1, hP]) (by omega) (by decide)
      (by rw [hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s4, hr3, hrip4, hmem4, hreg4⟩ := run_step_reg (n := 10) (b := base_rc_wots) (off := 11) (len := 3) (dst := 2) (val := bswap64 tree)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip3
    (step_bswap64 tree dec_rw_3 hrip3 (by decide) (by decide) (by rw [hreg3, hreg2]; simp [hreg1, htree]))
  obtain ⟨s5, hr4, hrip5, hmem5, hreg5⟩ := run_step_store (n := 9) (b := base_rc_wots) (off := 14) (len := 4)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip4
    (step_store64_reg P (bswap64 tree) dec_rw_4 hrip4 (by decide) (by decide) (by simp [hreg4, hreg3, hreg2, hreg1, hP]) (by simp [hreg4]) (by omega)
      (by rw [hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s6, hr5, hrip6, hmem6, hreg6⟩ := run_step_store (n := 8) (b := base_rc_wots) (off := 18) (len := 7)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip5
    (step_store32_imm P dec_rw_5 hrip5 (by decide) (by decide) (by rw [hreg5]; simp [hreg4, hreg3, hreg2, hreg1, hP]) (by omega) (by decide)
      (by rw [hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s7, hr6, hrip7, hmem7, hreg7⟩ := run_step_reg (n := 7) (b := base_rc_wots) (off := 25) (len := 2) (dst := 1) (val := (bswap32 kp).setWidth 64)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip6
    (step_bswap32 kp dec_rw_6 hrip6 (by decide) (by decide) (by rw [hreg6, hreg5]; simp [hreg4, hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hkp))
  obtain ⟨s8, hr7, hrip8, hmem8, hreg8⟩ := run_step_store (n := 6) (b := base_rc_wots) (off := 27) (len := 3)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip7
    (step_store32_reg P (bswap32 kp) dec_rw_7 hrip7 (by decide) (by decide) (by simp [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, hP]) (by simp [hreg7, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem7, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem7, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s9, hr8, hrip9, hmem9, hreg9⟩ := run_step_reg (n := 5) (b := base_rc_wots) (off := 30) (len := 3) (dst := 8) (val := (bswap32 chain).setWidth 64)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip8
    (step_bswap32 chain dec_rw_8 hrip8 (by decide) (by decide) (by rw [hreg8]; simp [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hchain))
  obtain ⟨s10, hr9, hrip10, hmem10, hreg10⟩ := run_step_store (n := 4) (b := base_rc_wots) (off := 33) (len := 4)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip9
    (step_store32_reg P (bswap32 chain) dec_rw_9 hrip9 (by decide) (by decide) (by simp [hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, hP]) (by simp [hreg9, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem9, hmem8, accessible_writeLE, hmem7, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem9, hmem8, accessible_writeLE, hmem7, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s11, hr10, hrip11, hmem11, hreg11⟩ := run_step_reg (n := 3) (b := base_rc_wots) (off := 37) (len := 3) (dst := 9) (val := (bswap32 hash).setWidth 64)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip10
    (step_bswap32 hash dec_rw_10 hrip10 (by decide) (by decide) (by rw [hreg10]; simp [hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hhash))
  obtain ⟨s12, hr11, hrip12, hmem12, hreg12⟩ := run_step_store (n := 2) (b := base_rc_wots) (off := 40) (len := 4)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_wots (by decide)) hrip11
    (step_store32_reg P (bswap32 hash) dec_rw_11 hrip11 (by decide) (by decide) (by simp [hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, hP]) (by simp [hreg11, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem11, hmem10, accessible_writeLE, hmem9, hmem8, accessible_writeLE, hmem7, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem11, hmem10, accessible_writeLE, hmem9, hmem8, accessible_writeLE, hmem7, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hmem4, hmem3, accessible_writeLE, hmem2, accessible_writeLE, hmem1]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  have hmem_fin : s12.mem = adrsWotsMem s0.mem P layer tree kp chain hash := by
    rw [hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]; rfl
  have hrsp12 : s12.regs 4 = BitVec.ofNat 64 SP := by
    simp [hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, hSP]
  have hSPacc_fin : s12.mem.accessible SP 8 false = true := by
    rw [hmem_fin]; unfold adrsWotsMem
    simp only [accessible_writeLE]; exact hSPacc
  have hra_fin : s12.mem.readLE SP 8 = 0 := by
    rw [hmem_fin]; unfold adrsWotsMem
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), hra]
  have hret := run_ret_exit rc_stub_none rfl (by decide) (by decide)
    (fetch_rc_wots (by decide)) hrip12 dec_rw_12 hrsp12 hSPbound hSPacc_fin hra_fin
  refine ⟨(s12.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0), ?_, ?_, ?_⟩
  · rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hret]
  · exact hmem_fin
  · simp [State.setRip, State.setReg]

/-- 3. AWS-LC PR #3878 `awslc_slhdsa_adrs_fors` correctness. -/
theorem aws_adrs_fors_correct (s0 : State) (P SP : Nat)
    (tree : BitVec 64) (kp height idx : BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 base_aws_fors)
    (hP : s0.regs 7 = BitVec.ofNat 64 P)
    (htree : s0.regs 6 = tree)
    (hkp : (s0.regs 2).truncate 32 = kp)
    (hheight : (s0.regs 1).truncate 32 = height)
    (hidx : (s0.regs 8).truncate 32 = idx)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPacc : s0.mem.accessible P 32 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, awsProgram.run 12 s0 = .ok (.returned s1) ∧
      s1.mem = adrsForsMem s0.mem P tree kp height idx ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) := by
  have hPbound : P + 32 ≤ 2 ^ 48 := accessible_bound _ hPacc
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_aws_fors + 0) := by simpa using hrip
  obtain ⟨s1, hr0, hrip1, hmem1, hreg1⟩ := run_step_reg (n := 11) (b := base_aws_fors) (off := 0) (len := 3) (dst := 6) (val := bswap64 tree)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip0
    (step_bswap64 tree dec_af_0 hrip0 (by decide) (by decide) htree)
  obtain ⟨s2, hr1, hrip2, hmem2, hreg2⟩ := run_step_reg (n := 10) (b := base_aws_fors) (off := 3) (len := 2) (dst := 2) (val := (bswap32 kp).setWidth 64)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip1
    (step_bswap32 kp dec_af_1 hrip1 (by decide) (by decide) (by simp [hreg1]; simpa [BitVec.truncate_eq_setWidth] using hkp))
  obtain ⟨s3, hr2, hrip3, hmem3, hreg3⟩ := run_step_reg (n := 9) (b := base_aws_fors) (off := 5) (len := 2) (dst := 1) (val := (bswap32 height).setWidth 64)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip2
    (step_bswap32 height dec_af_2 hrip2 (by decide) (by decide) (by simp [hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hheight))
  obtain ⟨s4, hr3, hrip4, hmem4, hreg4⟩ := run_step_reg (n := 8) (b := base_aws_fors) (off := 7) (len := 3) (dst := 8) (val := (bswap32 idx).setWidth 64)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip3
    (step_bswap32 idx dec_af_3 hrip3 (by decide) (by decide) (by simp [hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hidx))
  have hm4 : s4.mem = s0.mem := by rw [hmem4, hmem3, hmem2, hmem1]
  have hP4 : s4.regs 7 = BitVec.ofNat 64 P := by simp [hreg4, hreg3, hreg2, hreg1, hP]
  obtain ⟨s5, hr4, hrip5, hmem5, hreg5⟩ := run_step_store (n := 7) (b := base_aws_fors) (off := 10) (len := 7)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip4
    (step_store64_zero P dec_af_4 hrip4 (by decide) (by decide) hP4 (by omega)
      (by rw [hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s6, hr5, hrip6, hmem6, hreg6⟩ := run_step_store (n := 6) (b := base_aws_fors) (off := 17) (len := 4)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip5
    (step_store64_reg P (bswap64 tree) dec_af_5 hrip5 (by decide) (by decide) (by rw [hreg5]; exact hP4) (by rw [hreg5]; simp [hreg4, hreg3, hreg2, hreg1]) (by omega)
      (by rw [hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s7, hr6, hrip7, hmem7, hreg7⟩ := run_step_store (n := 5) (b := base_aws_fors) (off := 21) (len := 7)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip6
    (step_store32_imm P dec_af_6 hrip6 (by decide) (by decide) (by rw [hreg6, hreg5]; exact hP4) (by omega) (by decide)
      (by rw [hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s8, hr7, hrip8, hmem8, hreg8⟩ := run_step_store (n := 4) (b := base_aws_fors) (off := 28) (len := 3)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip7
    (step_store32_reg P (bswap32 kp) dec_af_7 hrip7 (by decide) (by decide) (by rw [hreg7, hreg6, hreg5]; exact hP4) (by rw [hreg7, hreg6, hreg5]; simp [hreg4, hreg3, hreg2, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem7, accessible_writeLE, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem7, accessible_writeLE, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s9, hr8, hrip9, hmem9, hreg9⟩ := run_step_store (n := 3) (b := base_aws_fors) (off := 31) (len := 3)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip8
    (step_store32_reg P (bswap32 height) dec_af_8 hrip8 (by decide) (by decide) (by rw [hreg8, hreg7, hreg6, hreg5]; exact hP4) (by rw [hreg8, hreg7, hreg6, hreg5]; simp [hreg4, hreg3, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s10, hr9, hrip10, hmem10, hreg10⟩ := run_step_store (n := 2) (b := base_aws_fors) (off := 34) (len := 4)
    aws_stub_none rfl (by decide) (by decide) (fetch_aws_fors (by decide)) hrip9
    (step_store32_reg P (bswap32 idx) dec_af_9 hrip9 (by decide) (by decide) (by rw [hreg9, hreg8, hreg7, hreg6, hreg5]; exact hP4) (by rw [hreg9, hreg8, hreg7, hreg6, hreg5]; simp [hreg4, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem9, accessible_writeLE, hmem8, accessible_writeLE, hmem7, accessible_writeLE, hmem6, accessible_writeLE, hmem5, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  have hmem_fin : s10.mem = adrsForsMem s0.mem P tree kp height idx := by
    rw [hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hm4]; rfl
  have hrsp10 : s10.regs 4 = BitVec.ofNat 64 SP := by
    rw [hreg10, hreg9, hreg8, hreg7, hreg6, hreg5]
    simp [hreg4, hreg3, hreg2, hreg1, hSP]
  have hSPacc_fin : s10.mem.accessible SP 8 false = true := by
    rw [hmem_fin]; unfold adrsForsMem
    simp only [accessible_writeLE]; exact hSPacc
  have hra_fin : s10.mem.readLE SP 8 = 0 := by
    rw [hmem_fin]; unfold adrsForsMem
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  have hret := run_ret_exit aws_stub_none rfl (by decide) (by decide)
    (fetch_aws_fors (by decide)) hrip10 dec_af_10 hrsp10 hSPbound hSPacc_fin hra_fin
  refine ⟨(s10.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0), ?_, ?_, ?_⟩
  · rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hret]
  · exact hmem_fin
  · simp [State.setRip, State.setReg]

/-- 4. RustCrypto `rc_slhdsa_adrs_fors` correctness. -/
theorem rc_adrs_fors_correct (s0 : State) (P SP : Nat)
    (tree : BitVec 64) (kp height idx : BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 base_rc_fors)
    (hP : s0.regs 7 = BitVec.ofNat 64 P)
    (htree : s0.regs 6 = tree)
    (hkp : (s0.regs 2).truncate 32 = kp)
    (hheight : (s0.regs 1).truncate 32 = height)
    (hidx : (s0.regs 8).truncate 32 = idx)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPacc : s0.mem.accessible P 32 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, rcProgram.run 12 s0 = .ok (.returned s1) ∧
      s1.mem = adrsForsMem s0.mem P tree kp height idx ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) := by
  have hPbound : P + 32 ≤ 2 ^ 48 := accessible_bound _ hPacc
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_rc_fors + 0) := by simpa using hrip
  obtain ⟨s1, hr0, hrip1, hmem1, hreg1⟩ := run_step_store (n := 11) (b := base_rc_fors) (off := 0) (len := 7)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip0
    (step_store64_zero P dec_rf_0 hrip0 (by decide) (by decide) hP (by omega)
      (accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s2, hr1, hrip2, hmem2, hreg2⟩ := run_step_reg (n := 10) (b := base_rc_fors) (off := 7) (len := 3) (dst := 6) (val := bswap64 tree)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip1
    (step_bswap64 tree dec_rf_1 hrip1 (by decide) (by decide) (by rw [hreg1]; exact htree))
  obtain ⟨s3, hr2, hrip3, hmem3, hreg3⟩ := run_step_store (n := 9) (b := base_rc_fors) (off := 10) (len := 4)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip2
    (step_store64_reg P (bswap64 tree) dec_rf_2 hrip2 (by decide) (by decide) (by simp [hreg2, hreg1, hP]) (by simp [hreg2]) (by omega)
      (by rw [hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s4, hr3, hrip4, hmem4, hreg4⟩ := run_step_store (n := 8) (b := base_rc_fors) (off := 14) (len := 7)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip3
    (step_store32_imm P dec_rf_3 hrip3 (by decide) (by decide) (by rw [hreg3]; simp [hreg2, hreg1, hP]) (by omega) (by decide)
      (by rw [hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s5, hr4, hrip5, hmem5, hreg5⟩ := run_step_reg (n := 7) (b := base_rc_fors) (off := 21) (len := 2) (dst := 2) (val := (bswap32 kp).setWidth 64)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip4
    (step_bswap32 kp dec_rf_4 hrip4 (by decide) (by decide) (by rw [hreg4, hreg3]; simp [hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hkp))
  obtain ⟨s6, hr5, hrip6, hmem6, hreg6⟩ := run_step_store (n := 6) (b := base_rc_fors) (off := 23) (len := 3)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip5
    (step_store32_reg P (bswap32 kp) dec_rf_5 hrip5 (by decide) (by decide) (by simp [hreg5, hreg4, hreg3, hreg2, hreg1, hP]) (by simp [hreg5, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem5, hmem4, accessible_writeLE, hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem5, hmem4, accessible_writeLE, hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s7, hr6, hrip7, hmem7, hreg7⟩ := run_step_reg (n := 5) (b := base_rc_fors) (off := 26) (len := 2) (dst := 1) (val := (bswap32 height).setWidth 64)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip6
    (step_bswap32 height dec_rf_6 hrip6 (by decide) (by decide) (by rw [hreg6]; simp [hreg5, hreg4, hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hheight))
  obtain ⟨s8, hr7, hrip8, hmem8, hreg8⟩ := run_step_store (n := 4) (b := base_rc_fors) (off := 28) (len := 3)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip7
    (step_store32_reg P (bswap32 height) dec_rf_7 hrip7 (by decide) (by decide) (by simp [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, hP]) (by simp [hreg7, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem7, hmem6, accessible_writeLE, hmem5, hmem4, accessible_writeLE, hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem7, hmem6, accessible_writeLE, hmem5, hmem4, accessible_writeLE, hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  obtain ⟨s9, hr8, hrip9, hmem9, hreg9⟩ := run_step_reg (n := 3) (b := base_rc_fors) (off := 31) (len := 3) (dst := 8) (val := (bswap32 idx).setWidth 64)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip8
    (step_bswap32 idx dec_rf_8 hrip8 (by decide) (by decide) (by rw [hreg8]; simp [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]; simpa [BitVec.truncate_eq_setWidth] using hidx))
  obtain ⟨s10, hr9, hrip10, hmem10, hreg10⟩ := run_step_store (n := 2) (b := base_rc_fors) (off := 34) (len := 4)
    rc_stub_none rfl (by decide) (by decide) (fetch_rc_fors (by decide)) hrip9
    (step_store32_reg P (bswap32 idx) dec_rf_9 hrip9 (by decide) (by decide) (by simp [hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, hP]) (by simp [hreg9, setWidth_32_setWidth_64]) (by omega)
      (by rw [hmem9, hmem8, accessible_writeLE, hmem7, hmem6, accessible_writeLE, hmem5, hmem4, accessible_writeLE, hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
      (by rw [hmem9, hmem8, accessible_writeLE, hmem7, hmem6, accessible_writeLE, hmem5, hmem4, accessible_writeLE, hmem3, accessible_writeLE, hmem2, hmem1, accessible_writeLE]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)))
  have hmem_fin : s10.mem = adrsForsMem s0.mem P tree kp height idx := by
    rw [hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]; rfl
  have hrsp10 : s10.regs 4 = BitVec.ofNat 64 SP := by
    simp [hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, hSP]
  have hSPacc_fin : s10.mem.accessible SP 8 false = true := by
    rw [hmem_fin]; unfold adrsForsMem
    simp only [accessible_writeLE]; exact hSPacc
  have hra_fin : s10.mem.readLE SP 8 = 0 := by
    rw [hmem_fin]; unfold adrsForsMem
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
      readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  have hret := run_ret_exit rc_stub_none rfl (by decide) (by decide)
    (fetch_rc_fors (by decide)) hrip10 dec_rf_10 hrsp10 hSPbound hSPacc_fin hra_fin
  refine ⟨(s10.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0), ?_, ?_, ?_⟩
  · rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hret]
  · exact hmem_fin
  · simp [State.setRip, State.setReg]

end AwslcSlhDsaX86
