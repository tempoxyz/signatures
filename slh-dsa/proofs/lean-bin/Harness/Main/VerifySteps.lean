import Harness.Main.Entry
import Harness.Main.Steps
open Arm64 ProofLib ProofLib.ProgramReflection ProofLib.GenDecodes KeccakBin.Round

namespace Harness.Main

gen_concrete_fetches hmainV Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0xc2c, 0xc68), (0x1284, 0x12a0), (0x1340, 0x135c)]

def vchkWords : List (BitVec 32) := [0x7100091f#32, 0x540017e1#32, 0xf100853f#32, 0x54001da9#32, 0x92885c28#32, 0x928857ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002302#32, 0xb40028e8#32, 0xb00081a8#32, 0x92885c4a#32, 0x39648905#32, 0x8b0a0128#32, 0xeb050102#32, 0x540030e2#32]

theorem vchk_hasCode : Harness.Text.mainProg.hasCode 0x213a0c#64 vchkWords :=
  Harness.Text.mainProg_hasWords 779 16 _ rfl (by decide +kernel)

def vcall7Words : List (BitVec 32) := [0x900081a4#32, 0x91248c84#32, 0xd503201f#32, 0x10f62d40#32, 0x8b050081#32, 0x52885803#32, 0x94007a55#32, 0x14000028#32]

theorem vcall7_hasCode : Harness.Text.mainProg.hasCode 0x214064#64 vcall7Words :=
  Harness.Text.mainProg_hasWords 1185 8 _ rfl (by decide +kernel)

def voutWords : List (BitVec 32) := [0x390003e0#32, 0x910003e0#32, 0x52800021#32, 0x94000005#32, 0xaa1f03e0#32, 0x52800bc8#32, 0xd4000001#32, 0xd4200020#32]

theorem vout_hasCode : Harness.Text.mainProg.hasCode 0x214120#64 voutWords :=
  Harness.Text.mainProg_hasWords 1232 8 _ rfl (by decide +kernel)

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem vdisp7_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 17123 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x2329d0#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200618#64 →
      s1.readReg64 (.gpr 1#5) = 0x1248923#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 17123#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 17088#64 → s1.readReg64 (.gpr 4#5) = 0x1248923#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x214080#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗
          (0x1248922#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗
        (0x1248922#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp_hasCode
  have hk := kgcall_hasCode
  have hv := vchk_hasCode
  have hc := vcall7_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 33#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709534528#64).ule (L - 17122#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 17122#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 17123#64) = true := by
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
/-- `write_all(buf, 1)`: one 1-byte write to stdout. -/
theorem wall1_wp (s : State) (buf : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = 1)
    (hva : buf.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214140#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = buf) (hx1 : s.readReg64 (.gpr 1#5) = 1#64)
    (hnext : ∀ s1 : State, s1.pc = s.readReg64 .lr → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout bs →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 16#64) ↦₆₄ s.readReg64 .lr) ∗ (buf ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.mainProg target s (memRegion (s.sp - 16#64) 8 ∗ (buf ↦ₛ bs) ∗ F) post := by
  rw [memRegion_eight]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun v => ?_
  have hcode := wall_hasCode
  wp_sym_steps 6
  rw [sepConj_left_comm]
  apply SepWP.step_svc_write_stdio true (pc := 0x214158#64) (buf := buf) (count := 1#64)
    (hmax := by simp [Arm64.MAX_RW_COUNT]) (hva := hva)
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · exact Program.fetch_of_hasCode_decodeAt 6 hcode (by rfl) (by rfl)
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  · exact hlen
  · rw [Program.evalInst_svc0]
    show evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_write _ (by simp [wp_norm, arm64_norm])
  simp only [ite_true, BitVec.reduceAdd]
  rw [sepConj_left_comm]
  wp_sym_steps 9
  refine hnext _ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, State.appendTrace]

theorem memRegion_one_eq' (p : BitVec 64) :
    memRegion p 1 = ∃∗ b : BitVec 8, p ↦₈ b := by
  rw [memRegion_eq_exists_bytes p 1 (by decide)]
  apply Entails.antisymm
  · refine Entails.sepExists_elim fun bs => Entails.pure_left fun hlen => ?_
    match bs, hlen with
    | [b], _ =>
      rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      exact Entails.sepExists_intro b
  · refine Entails.sepExists_elim fun b => ?_
    refine Entails.trans ?_ (Entails.sepExists_intro [b])
    refine Entails.pure_right rfl ?_
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
    exact Entails.refl _

set_option maxHeartbeats 16000000 in
/-- The verify output block (`0x214080`): store the result byte at `sp`, write it to stdout,
then set up `exit_group(0)` up to its `svc` at `0x214138`. -/
theorem vout_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214080#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcall7_hasCode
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
