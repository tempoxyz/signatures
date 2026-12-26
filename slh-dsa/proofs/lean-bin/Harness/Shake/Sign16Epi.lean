/-
\`slh_sign_internal_with::<Shake, 16>\` epilogue (\`0x22a59c\` to \`ret\`): the signature \`Vec<u8>\`
built at \`sp + 0x290\` as \`R ‖ SIG_FORS ‖ SIG_HT\` by three \`do_reserve\`s and \`memcpy\`s, moved to the
caller's return slot \`[sp + 0x28]\`, the frame closed and the twelve registers restored.
-/
import Harness.Shake.Sign16Vec
import Harness.Shake.Sign16Code
import Harness.Shake.Sign16FPush
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- What the epilogue keeps until the restore. -/
abbrev KE : List (BitVec 5) := [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 80000000 in
theorem epiA (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (R : List (BitVec 8)) (hR : R.length = 16)
    (z0 z1 z2 : BitVec 64) (off0 : Nat) (hoff : off0 + 64 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a59c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22a5ec#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = newPtr1 off0 →
      s'.readReg64 (.gpr 20#5) = 16#64 → s'.readReg64 (.gpr 21#5) = 16#64 →
      s'.readReg64 (.gpr 8#5) = 0#64 → KeepRegs KE s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄ 16#64) ∗ ((s.sp + 664#64) ↦₆₄ newPtr1 off0) ∗
         ((s.sp + 672#64) ↦₆₄ 16#64) ∗ (newPtr1 off0 ↦ₛ R) ∗ ((s.sp + 208#64) ↦ₛ R) ∗
         HeapAt (off0 + 16) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ z0) ∗ ((s.sp + 664#64) ↦₆₄ z1) ∗ ((s.sp + 672#64) ↦₆₄ z2) ∗
       ((s.sp + 208#64) ↦ₛ R) ∗ HeapAt off0 ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 10
  refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 656#64) 1#64 0 0 16 off0 [] rfl
    (by omega) (by omega) (by omega) (by rw [show rnc1 0 16 0 = 16 from rfl]; omega)
    (((s.sp + 672#64) ↦₆₄ 0#64) ∗ ((s.sp + 208#64) ↦ₛ R) ∗ F)
    0x22a5c4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, HeapAt, pointsToBytes_nil, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  simp only [show rnc1 0 16 0 = 16 from rfl, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.sub_zero,
    Nat.sub_self, memRegion_zero, pointsToBytes_nil, emp_sepConj, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (newPtr1 off0) (sf.sp + 208#64) R (by omega)
    (((sf.sp + 656#64) ↦₆₄ 16#64) ∗ ((sf.sp + 664#64) ↦₆₄ newPtr1 off0) ∗ HeapAt (off0 + 16) ∗
     ((sf.sp + 672#64) ↦₆₄ 0#64) ∗ stackFrameAt sf.sp 112 ∗ F)
    0x22a5dc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hR, hspf]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  · simp [wp_norm, hR]
  intro sf2 hpc2 hrun2 hal2 hsp2 hcs2 _
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  rw [← hsp2]
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun2])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal2) (by simp [wp_norm, hsp2, hspf])
    (by simp [wp_norm, d19]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, hsp2, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KE, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c22, c23, c24, c25, c26, c27, c28, d22, d23, d24, d25, d26, d27, d28]
    · simp [wp_norm, cfp, dfp]
    · simp [wp_norm, cv, dv]

theorem rnc1_f (fl : Nat) (h : 16 ≤ fl) : rnc1 16 fl 16 = 16 + fl := by
  unfold rnc1; split <;> split <;> omega

set_option maxHeartbeats 80000000 in
/-- \`0x22a5ec\` to \`0x22a608\`: room for the FORS signature, then \`memcpy\` it in. -/
theorem epiB (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (R fs : List (BitVec 8)) (hR : R.length = 16)
    (hfs : 16 ≤ fs.length) (hfs' : fs.length < 2 ^ 24) (fp : BitVec 64) (off0 : Nat)
    (hoff : off0 + 32 + fs.length ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a5ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = newPtr1 off0) (hx20 : s.readReg64 (.gpr 20#5) = 16#64)
    (hx21 : s.readReg64 (.gpr 21#5) = 16#64) (hx8 : s.readReg64 (.gpr 8#5) = 0#64)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs.length) (hx24 : s.readReg64 (.gpr 24#5) = fp)
    (hnext : ∀ s' : State, s'.pc = 0x22a608#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = newPtr1 (off0 + 16) →
      s'.readReg64 (.gpr 20#5) = 16#64 →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (16 + fs.length) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs.length → KeepRegs KE s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄ BitVec.ofNat 64 (16 + fs.length)) ∗
         ((s.sp + 664#64) ↦₆₄ newPtr1 (off0 + 16)) ∗ ((s.sp + 672#64) ↦₆₄ 16#64) ∗
         (newPtr1 (off0 + 16) ↦ₛ (R ++ fs)) ∗
         memRegion (newPtr1 (off0 + 16) + BitVec.ofNat 64 (16 + fs.length)) 0 ∗
         (newPtr1 off0 ↦ₛ R) ∗ HeapAt (off0 + 32 + fs.length) ∗ (fp ↦ₛ fs) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ 16#64) ∗ ((s.sp + 664#64) ↦₆₄ newPtr1 off0) ∗
       ((s.sp + 672#64) ↦₆₄ 16#64) ∗ (newPtr1 off0 ↦ₛ R) ∗ HeapAt (off0 + 16) ∗
       (fp ↦ₛ fs) ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  have hb : (0#64).ult (BitVec.ofNat 64 fs.length) = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; simp; omega
  wp_sym_steps 2
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 656#64) (newPtr1 off0) 16 16 fs.length
    (off0 + 16) R hR (by omega) (by omega) (by omega) (by rw [rnc1_f _ hfs]; omega)
    (((s.sp + 672#64) ↦₆₄ 16#64) ∗ (fp ↦ₛ fs) ∗ F)
    0x22aed4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx20]
  · simp [wp_norm, hx22]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  simp only [rnc1_f _ hfs, Nat.sub_self, memRegion_zero, emp_sepConj,
    show 16 + fs.length - 16 = fs.length by omega, show BitVec.ofNat 64 16 = 16#64 from rfl]
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (newPtr1 (off0 + 16) + 16#64) fp fs (by omega)
    (((sf.sp + 656#64) ↦₆₄ BitVec.ofNat 64 (16 + fs.length)) ∗
     ((sf.sp + 664#64) ↦₆₄ newPtr1 (off0 + 16)) ∗ (newPtr1 (off0 + 16) ↦ₛ R) ∗
     (newPtr1 off0 ↦ₛ R) ∗ HeapAt (off0 + 16 + (16 + fs.length)) ∗
     stackFrameAt sf.sp 112 ∗ ((sf.sp + 672#64) ↦₆₄ 16#64) ∗ F)
    0x22a608#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx24, c24]
  · simp [wp_norm]
  intro sf2 hpc2 hrun2 hal2 hsp2 hcs2 _
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  have eA : ((newPtr1 (off0 + 16) ↦ₛ R) ∗ ((newPtr1 (off0 + 16) + 16#64) ↦ₛ fs)) =
      (newPtr1 (off0 + 16) ↦ₛ (R ++ fs)) := by
    rw [pointsToBytes_append, hR]
  refine sepWP_of_pre_eq ?_ (hnext sf2 hpc2 hrun2 hal2 (by rw [hsp2, hspf])
    (by simp [wp_norm, d19]) (by simp [wp_norm, d20]) (by simp [wp_norm, d21])
    (by simp [wp_norm, d22, c22, hx22]) ?_)
  · rw [← eA, show off0 + 32 + fs.length = off0 + 16 + (16 + fs.length) by omega, memRegion_zero]
    simp only [hsp2, hspf, emp_sepConj]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KE, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c22, c23, c24, c25, c26, c27, c28, d22, d23, d24, d25, d26, d27, d28]
    · simp [wp_norm, cfp, dfp]
    · simp [wp_norm, cv, dv]

theorem rnc1_h (c h : Nat) : c + h ≤ rnc1 c h c ∧ rnc1 c h c ≤ 2 * c + h + 8 := by
  unfold rnc1; split <;> split <;> omega

set_option maxHeartbeats 80000000 in
/-- \`0x22a608\` to \`0x22a634\`: room for the hypertree signature, then \`memcpy\` it in. -/
theorem epiC (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (D hs : List (BitVec 8)) (hD : D.length < 2 ^ 24)
    (hhs : 0 < hs.length) (hhs' : hs.length < 2 ^ 24) (P2 hp : BitVec 64) (off : Nat)
    (hoff : off + 2 * D.length + hs.length + 8 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a608#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = P2) (hx20 : s.readReg64 (.gpr 20#5) = 16#64)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 D.length)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (D.length - 16)) (hD16 : 16 ≤ D.length)
    (hx25 : s.readReg64 (.gpr 25#5) = hp) (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 hs.length) (outp : BitVec 64)
    (hnext : ∀ s' : State, s'.pc = 0x22a634#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = newPtr1 off →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 D.length →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 hs.length → s'.readReg64 (.gpr 21#5) = outp →
      KeepRegs KE s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄ BitVec.ofNat 64 (rnc1 D.length hs.length D.length)) ∗
         ((s.sp + 664#64) ↦₆₄ newPtr1 off) ∗ ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 D.length) ∗
         (newPtr1 off ↦ₛ (D ++ hs)) ∗
         memRegion (newPtr1 off + BitVec.ofNat 64 (D.length + hs.length))
           (rnc1 D.length hs.length D.length - (D.length + hs.length)) ∗
         (P2 ↦ₛ D) ∗ HeapAt (off + rnc1 D.length hs.length D.length) ∗ (hp ↦ₛ hs) ∗
         ((s.sp + 40#64) ↦₆₄ outp) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ BitVec.ofNat 64 D.length) ∗
       ((s.sp + 664#64) ↦₆₄ P2) ∗ ((s.sp + 672#64) ↦₆₄ 16#64) ∗
       (P2 ↦ₛ D) ∗ memRegion (P2 + BitVec.ofNat 64 D.length) 0 ∗ HeapAt off ∗ (hp ↦ₛ hs) ∗
       ((s.sp + 40#64) ↦₆₄ outp) ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  have hc3 := rnc1_h D.length hs.length
  have e1 : (16#64 : BitVec 64) + BitVec.ofNat 64 (D.length - 16) = BitVec.ofNat 64 D.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hb : (0#64).ult (BitVec.ofNat 64 hs.length) = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; simp; omega
  rw [memRegion_zero, emp_sepConj]
  wp_sym_steps 2
  simp only [e1, BitVec.sub_self]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 656#64) P2 D.length D.length hs.length
    off D rfl (by omega) (by omega) (by omega) (by omega)
    (((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 D.length) ∗ (hp ↦ₛ hs) ∗ ((s.sp + 40#64) ↦₆₄ outp) ∗ F)
    0x22aefc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx26]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
  wp_sym_steps 8
  have hsplit : memRegion (newPtr1 off + BitVec.ofNat 64 D.length)
      (rnc1 D.length hs.length D.length - D.length) =
      (memRegion (newPtr1 off + BitVec.ofNat 64 D.length) hs.length ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (D.length + hs.length))
         (rnc1 D.length hs.length D.length - (D.length + hs.length))) :=
    memRegion_split' (by omega) (by simp only [newPtr1, BitVec.ofNat_add, BitVec.add_assoc]) (by omega)
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (newPtr1 off + BitVec.ofNat 64 D.length) hp hs
    (by omega)
    (((sf.sp + 656#64) ↦₆₄ BitVec.ofNat 64 (rnc1 D.length hs.length D.length)) ∗
     ((sf.sp + 664#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ D) ∗
     memRegion (newPtr1 off + BitVec.ofNat 64 (D.length + hs.length))
       (rnc1 D.length hs.length D.length - (D.length + hs.length)) ∗
     (P2 ↦ₛ D) ∗ HeapAt (off + rnc1 D.length hs.length D.length) ∗
     stackFrameAt sf.sp 112 ∗ ((sf.sp + 672#64) ↦₆₄ BitVec.ofNat 64 D.length) ∗
     ((sf.sp + 40#64) ↦₆₄ outp) ∗ F)
    0x22a634#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hsplit]; simp only [wp_norm, hspf]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx25, c25]
  · simp [wp_norm, hx26, c26]
  intro sf2 hpc2 hrun2 hal2 hsp2 hcs2 _
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  have eA : ((newPtr1 off ↦ₛ D) ∗ ((newPtr1 off + BitVec.ofNat 64 D.length) ↦ₛ hs)) =
      (newPtr1 off ↦ₛ (D ++ hs)) := by
    rw [pointsToBytes_append]
  refine sepWP_of_pre_eq ?_ (hnext sf2 hpc2 hrun2 hal2 (by rw [hsp2, hspf])
    (by simp [wp_norm, d19]) (by simp [wp_norm, d20]) (by simp [wp_norm, d26, c26, hx26])
    (by simp [wp_norm, d21]) ?_)
  · rw [← eA]
    simp only [hsp2, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KE, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c22, c23, c24, c25, c26, c27, c28, d22, d23, d24, d25, d26, d27, d28]
    · simp [wp_norm, cfp, dfp]
    · simp [wp_norm, cv, dv]

theorem saved960 (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 864#64) ↦₆₄ x29) ∗ ((s.sp + 872#64) ↦₆₄ x30) ∗ ((s.sp + 880#64) ↦₆₄ x28) ∗ ((s.sp + 888#64) ↦₆₄ x27) ∗ ((s.sp + 896#64) ↦₆₄ x26) ∗ ((s.sp + 904#64) ↦₆₄ x25) ∗ ((s.sp + 912#64) ↦₆₄ x24) ∗ ((s.sp + 920#64) ↦₆₄ x23) ∗ ((s.sp + 928#64) ↦₆₄ x22) ∗ ((s.sp + 936#64) ↦₆₄ x21) ∗ ((s.sp + 944#64) ↦₆₄ x20) ∗ ((s.sp + 952#64) ↦₆₄ x19)) := by
  simp only [Xmss16.Saved, sepConj_assoc]
  rw [show s.sp + 960#64 - 96#64 = s.sp + 864#64 from by bv_omega,
      show s.sp + 960#64 - 88#64 = s.sp + 872#64 from by bv_omega,
      show s.sp + 960#64 - 80#64 = s.sp + 880#64 from by bv_omega,
      show s.sp + 960#64 - 72#64 = s.sp + 888#64 from by bv_omega,
      show s.sp + 960#64 - 64#64 = s.sp + 896#64 from by bv_omega,
      show s.sp + 960#64 - 56#64 = s.sp + 904#64 from by bv_omega,
      show s.sp + 960#64 - 48#64 = s.sp + 912#64 from by bv_omega,
      show s.sp + 960#64 - 40#64 = s.sp + 920#64 from by bv_omega,
      show s.sp + 960#64 - 32#64 = s.sp + 928#64 from by bv_omega,
      show s.sp + 960#64 - 24#64 = s.sp + 936#64 from by bv_omega,
      show s.sp + 960#64 - 16#64 = s.sp + 944#64 from by bv_omega,
      show s.sp + 960#64 - 8#64 = s.sp + 952#64 from by bv_omega]

set_option maxHeartbeats 80000000 in
/-- \`0x22a634\` to \`ret\`: the \`Vec\` moved to \`[sp + 0x28]\`, the frame closed, the registers
restored. -/
theorem epiD (s : State) (outp c ptr o0 o1 o2 : BitVec 64) (dl hl : Nat)
    (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a634#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 dl)
    (hx21 : s.readReg64 (.gpr 21#5) = outp)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 hl)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 656#64) ↦₆₄ c) ∗ ((s.sp + 664#64) ↦₆₄ ptr) ∗
        (outp ↦₆₄ c) ∗ ((outp + 8#64) ↦₆₄ ptr) ∗ ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 (dl + hl)) ∗
        F)) :
    SepWP Harness.Text.textProg x30 s
      (Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 656#64) ↦₆₄ c) ∗ ((s.sp + 664#64) ↦₆₄ ptr) ∗
        (outp ↦₆₄ o0) ∗ ((outp + 8#64) ↦₆₄ o1) ∗ ((outp + 16#64) ↦₆₄ o2) ∗ F) post := by
  have hcode := sign16_hasCode
  rw [saved960]
  simp only [sepConj_assoc]
  wp_sym_steps 13
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved960, BitVec.ofNat_add]; simp only [wp_norm, sepConj_assoc]
  all_goals simp [wp_norm, hrun]

end Harness.Shake.Sign16
