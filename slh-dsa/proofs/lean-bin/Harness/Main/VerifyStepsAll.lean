/-
Machine code and dispatch steps of the harness verify path for the SHAKE parameter sets other
than 128f (sets 6, 8, 9, 10, 11), and the shared verify output block.
-/
import Harness.Main.VerifySteps
import Harness.Main.CodeAll
open Arm64 ProofLib ProofLib.ProgramReflection ProofLib.GenDecodes KeccakBin.Round

namespace Harness.Main

gen_concrete_fetches hmainV2 Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0xd1c, 0xd58), (0xdbc, 0xdf8), (0xb3c, 0xb78), (0xd6c, 0xda8), (0xa9c, 0xad8), (0x12e4, 0x1300), (0x1324, 0x133c), (0x1228, 0x1240), (0x1304, 0x1320), (0x11e8, 0x1204)]

def vchk6Words : List (BitVec 32) := [0x7100091f#32, 0x540011e1#32, 0xf100853f#32, 0x540017a9#32, 0x9283da28#32, 0x9283d5ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54001d02#32, 0xb40022e8#32, 0xf0008188#32, 0x9283da4a#32, 0x39544905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54002c62#32]

theorem vchk6_hasCode : Harness.Text.mainProg.hasCode 0x213afc#64 vchk6Words :=
  Harness.Text.mainProg_hasWords 839 16 _ rfl (by decide +kernel)

def vchk8Words : List (BitVec 32) := [0x7100091f#32, 0x54000de1#32, 0xf100c53f#32, 0x540013a9#32, 0x9287f228#32, 0x9287ebea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54001902#32, 0xb4001ee8#32, 0xb00081a8#32, 0x9287f24a#32, 0x39574905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54002962#32]

theorem vchk8_hasCode : Harness.Text.mainProg.hasCode 0x213b9c#64 vchk8Words :=
  Harness.Text.mainProg_hasWords 879 16 _ rfl (by decide +kernel)

def vchk9Words : List (BitVec 32) := [0x7100091f#32, 0x54001de1#32, 0xf100c53f#32, 0x540023a9#32, 0x92917028#32, 0x929169ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002902#32, 0xb4002ee8#32, 0xd00081c8#32, 0x9291704a#32, 0x39470905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54003582#32]

theorem vchk9_hasCode : Harness.Text.mainProg.hasCode 0x21391c#64 vchk9Words :=
  Harness.Text.mainProg_hasWords 719 16 _ rfl (by decide +kernel)

def vchk10Words : List (BitVec 32) := [0x7100091f#32, 0x54000fe1#32, 0xf101053f#32, 0x540015a9#32, 0x928e9428#32, 0x928e8bea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54001b02#32, 0xb40020e8#32, 0x900081c8#32, 0x928e944a#32, 0x396b8905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54002ae2#32]

theorem vchk10_hasCode : Harness.Text.mainProg.hasCode 0x213b4c#64 vchk10Words :=
  Harness.Text.mainProg_hasWords 859 16 _ rfl (by decide +kernel)

def vchk11Words : List (BitVec 32) := [0x7100091f#32, 0x540021e1#32, 0xf101053f#32, 0x540027a9#32, 0x92986028#32, 0x929857ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002d02#32, 0xb40032e8#32, 0xb00081e8#32, 0x9298604a#32, 0x39650905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54003882#32]

theorem vchk11_hasCode : Harness.Text.mainProg.hasCode 0x21387c#64 vchk11Words :=
  Harness.Text.mainProg_hasWords 679 16 _ rfl (by decide +kernel)

def vcall6Words : List (BitVec 32) := [0xd0008184#32, 0x91144c84#32, 0xd503201f#32, 0x10f62b80#32, 0x8b050081#32, 0x5283d603#32, 0x94007a3d#32, 0x14000010#32]

theorem vcall6_hasCode : Harness.Text.mainProg.hasCode 0x2140c4#64 vcall6Words :=
  Harness.Text.mainProg_hasWords 1209 8 _ rfl (by decide +kernel)

def vcall8Words : List (BitVec 32) := [0x900081a4#32, 0x91174c84#32, 0xd503201f#32, 0x10f62c00#32, 0x8b050081#32, 0x5287ec03#32, 0x94007b07#32]

theorem vcall8_hasCode : Harness.Text.mainProg.hasCode 0x214104#64 vcall8Words :=
  Harness.Text.mainProg_hasWords 1225 7 _ rfl (by decide +kernel)

def vcall9Words : List (BitVec 32) := [0xb00081c4#32, 0x91070c84#32, 0xd503201f#32, 0x10f632a0#32, 0x8b050081#32, 0x52916a03#32, 0x1400003f#32]

theorem vcall9_hasCode : Harness.Text.mainProg.hasCode 0x214008#64 vcall9Words :=
  Harness.Text.mainProg_hasWords 1162 7 _ rfl (by decide +kernel)

def vcall10Words : List (BitVec 32) := [0xf00081a4#32, 0x912b8c84#32, 0xd503201f#32, 0x10f62f80#32, 0x8b050081#32, 0x528e8c03#32, 0x94007bff#32, 0x14000008#32]

theorem vcall10_hasCode : Harness.Text.mainProg.hasCode 0x2140e4#64 vcall10Words :=
  Harness.Text.mainProg_hasWords 1217 8 _ rfl (by decide +kernel)

def vcall11Words : List (BitVec 32) := [0xb00081e4#32, 0x91250c84#32, 0xd503201f#32, 0x10f63720#32, 0x8b050081#32, 0x52985803#32, 0x94007c46#32, 0x1400004f#32]

theorem vcall11_hasCode : Harness.Text.mainProg.hasCode 0x213fc8#64 vcall11Words :=
  Harness.Text.mainProg_hasWords 1146 8 _ rfl (by decide +kernel)

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- Set 6's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdisp6_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 7891 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x2329d0#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200640#64 →
      s1.readReg64 (.gpr 1#5) = 0x1246513#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 7891#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 7856#64 → s1.readReg64 (.gpr 4#5) = 0x1246513#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x2140e0#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 6#8) ∗ (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗
          (0x1246512#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 6#8) ∗ (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗
        (0x1246512#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp6_hasCode
  have hk := kgcall6_hasCode
  have hv := vchk6_hasCode
  have hc := vcall6_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 33#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709543760#64).ule (L - 7890#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 7890#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 7891#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 8's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdisp8_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 16275 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x232d38#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200690#64 →
      s1.readReg64 (.gpr 1#5) = 0x12485d3#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 16275#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 16224#64 → s1.readReg64 (.gpr 4#5) = 0x12485d3#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x214120#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 8#8) ∗ (0x2001b0#64 ↦₃₂ᵣ 0x444#32) ∗
          (0x12485d2#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 8#8) ∗ (0x2001b0#64 ↦₃₂ᵣ 0x444#32) ∗
        (0x12485d2#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp8_hasCode
  have hk := kgcall8_hasCode
  have hv := vchk8_hasCode
  have hc := vcall8_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 49#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709535392#64).ule (L - 16274#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 16274#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 16275#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 9's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdisp9_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 35715 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x232d38#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200668#64 →
      s1.readReg64 (.gpr 1#5) = 0x124d1c3#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 35715#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 35664#64 → s1.readReg64 (.gpr 4#5) = 0x124d1c3#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x214120#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 9#8) ∗ (0x2001b4#64 ↦₃₂ᵣ 0x144#32) ∗
          (0x124d1c2#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 9#8) ∗ (0x2001b4#64 ↦₃₂ᵣ 0x144#32) ∗
        (0x124d1c2#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp9_hasCode
  have hk := kgcall9_hasCode
  have hv := vchk9_hasCode
  have hc := vcall9_hasCode
  have hc' := vcall8_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 49#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709515952#64).ule (L - 35714#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 35714#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 35715#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  wp_sym_step
  wp_sym_steps 1
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 10's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdisp10_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 29859 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x2330f8#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x2006e0#64 →
      s1.readReg64 (.gpr 1#5) = 0x124bae3#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 29859#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 29792#64 → s1.readReg64 (.gpr 4#5) = 0x124bae3#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x214100#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 10#8) ∗ (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗
          (0x124bae2#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 10#8) ∗ (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗
        (0x124bae2#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp10_hasCode
  have hk := kgcall10_hasCode
  have hv := vchk10_hasCode
  have hc := vcall10_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 65#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709521824#64).ule (L - 29858#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 29858#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 29859#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 11's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdisp11_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 49923 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x2330f8#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x2006b8#64 →
      s1.readReg64 (.gpr 1#5) = 0x1250943#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 49923#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 49856#64 → s1.readReg64 (.gpr 4#5) = 0x1250943#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x213fe4#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗ (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗
          (0x1250942#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗ (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗
        (0x1250942#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp11_hasCode
  have hk := kgcall11_hasCode
  have hv := vchk11_hasCode
  have hc := vcall11_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 65#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709501760#64).ule (L - 49922#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 49922#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 49923#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The verify output path from `0x214120`: store the result byte at `sp`, write it to stdout,
then set up `exit_group(0)` up to its `svc` at `0x214138`. -/
theorem voutB_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214120#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
/-- The verify output path from `0x2140e0`: store the result byte at `sp`, write it to stdout,
then set up `exit_group(0)` up to its `svc` at `0x214138`. -/
theorem vout6_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2140e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcall6_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
/-- The verify output path from `0x214100`: store the result byte at `sp`, write it to stdout,
then set up `exit_group(0)` up to its `svc` at `0x214138`. -/
theorem vout10_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214100#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcall10_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
/-- The verify output path from `0x213fe4`: store the result byte at `sp`, write it to stdout,
then set up `exit_group(0)` up to its `svc` at `0x214138`. -/
theorem vout11_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x213fe4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcall11_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

end Harness.Main
