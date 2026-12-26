/-
`fgU8_ok`: specialized `RawVecInner::finish_grow` (`0x2141ac`, size=1, align=1) takes `nc` bytes
from the bump arena at `off` and, when `oc ≠ 0`, copies the old `oc` bytes with `memcpy`.
-/
import Harness.Alloc.FinishGrowU8Code
import Harness.Alloc.FinishGrow1
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Alloc

arm64_proof_prelude

theorem fgU8_facts (off nc : Nat) (hnc : nc < 2 ^ 32) (hoff : off < 2 ^ 32)
    (hfit : off + nc ≤ 0x1000000) :
    (BitVec.ofNat 64 nc).getLsbD 63 = false ∧
    (16777216#64).ult (BitVec.ofNat 64 off + BitVec.ofNat 64 nc) = false ∧
    (BitVec.ofNat 64 off + 2377272#64 == 0#64) = false ∧
    BitVec.ofNat 64 off + 2377272#64 = newPtr1 off ∧
    BitVec.ofNat 64 off + BitVec.ofNat 64 nc = BitVec.ofNat 64 (off + nc) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.div_eq_of_lt (by omega)]; decide
  · unfold BitVec.ult
    simp only [decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [newPtr1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

def finishGrowU8Spec : Spec (BitVec 64 × BitVec 64 × Nat × Nat × Nat × List (BitVec 8)) where
  pre := fun (res, op, oc, nc, off, data) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = res ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 oc ∧
      s0.readReg64 (.gpr 2#5) = op ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nc ∧
      data.length = oc ∧ 0 < nc ∧ oc < 2 ^ 32 ∧ nc < 2 ^ 32 ∧ off < 2 ^ 32 ∧
      off + nc ≤ 0x1000000⌝ ∗
    memRegion res 24 ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
    memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗ stackFrameAt s0.sp 48
  post := fun (res, op, _, nc, off, data) s0 _ =>
    (res ↦₆₄ 0#64) ∗ ((res + 8#64) ↦₆₄ newPtr1 off) ∗
    ((res + 16#64) ↦₆₄ BitVec.ofNat 64 nc) ∗
    (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + nc)) ∗ (newPtr1 off ↦ₛ data) ∗ (op ↦ₛ data) ∗
    stackFrameAt s0.sp 48

set_option maxHeartbeats 16000000 in
theorem fgU8_ok (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x2141ac#64 finishGrowU8Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨res, op, oc, nc, off, data⟩ R s0 hpc hrun hpre hal
  simp only [finishGrowU8Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hd, hnc0, hocb, hnc, hoff, hfit⟩, hm⟩ := hpre
  rw [vec_cells, show stackFrameAt s0.sp 48 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 6]
    at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, r0, r1, r2, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 6⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 6)) ↦₆₄* ws) ∗ (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗
      ((res + 16#64) ↦₆₄ r2) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨w0, w1, w2, w3, w4, w5, rfl⟩ : ∃ a b c d e f, ws = [a, b, c, d, e, f] := by
    match ws, hws with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  rw [show s0.sp - BitVec.ofNat 64 (8 * 6) = s0.sp - 48#64 from rfl, sv_words] at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((Sv s0.sp w0 w1 w2 w3 w4 w5 ∗
    (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗ ((res + 16#64) ↦₆₄ r2) ∗
    (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗ memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data)) ∗
    R))) hm, ?_⟩
  clear hm
  have hcode := finishGrowU8_hasCode
  obtain ⟨hb63, hult, hz19, hnp, hoffnc⟩ := fgU8_facts off nc hnc hoff hfit
  have hult' : (16777216#64).ult (BitVec.ofNat 64 (off + nc)) = false := by
    rw [← hoffnc]; exact hult
  have hnp0 : (newPtr1 off == 0#64) = false := by rw [← hnp]; exact hz19
  by_cases hoc : oc = 0
  · subst hoc
    have hd0 : data = [] := List.eq_nil_of_length_eq_zero (by rw [hd])
    subst hd0
    simp only [Sv, List.length_nil, memRegion_zero, pointsToBytes_nil, sepConj_emp]
    wp_sym_steps 13
    try simp only [hoffnc, hult, hult', Bool.false_eq_true, ite_false]
    wp_sym_steps 4
    try simp only [hnp, hnp0, hz19, Bool.false_eq_true, ite_false]
    wp_sym_steps 10
    refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ⟨fun hmf => ?_, ?_, ?_⟩
    · refine Satisfies.mono (sepConj_mono_left ?_) hmf
      simp only [finishGrowU8Spec, pointsToBytes_nil, sepConj_emp]
      sep_frame_apply entails_frame_left (sv_frame s0.sp (s0.readReg64 (.gpr 29#5))
        (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 21#5)) w3
        (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
      sep_entail
    · simp [wp_norm]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  · have hc0 : (BitVec.ofNat 64 oc == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
    have hlen : BitVec.ofNat 64 oc = BitVec.ofNat 64 data.length := by rw [hd]
    simp only [Sv]
    wp_sym_steps 13
    try simp only [hoffnc, hult, hult', Bool.false_eq_true, ite_false]
    wp_sym_steps 4
    try simp only [hnp, hnp0, hz19, Bool.false_eq_true, ite_false]
    wp_sym_steps 7
    refine sepWP_of_pre_eq (P' := memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗
      (((s0.sp - 48#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s0.sp - 40#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       ((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 24#64) ↦₆₄ w3) ∗
       ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
       (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗ ((res + 16#64) ↦₆₄ r2) ∗
       (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + nc))))
      (by ac_rfl) ?_
    refine call_memcpy hmc _ (newPtr1 off) op data (by omega) _ 0x21420c#64 _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hlen]
    intro sf hpcf hrunf half hspf hcs _
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    wp_sym_steps 3
    try simp only [c19, hnp, hnp0, hz19, Bool.false_eq_true, ite_false]
    wp_sym_steps 10
    refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrunf]) ⟨fun hmf => ?_, ?_, ?_⟩
    · refine Satisfies.mono (sepConj_mono_left ?_) hmf
      simp only [finishGrowU8Spec]
      sep_frame_apply entails_frame_left (sv_frame s0.sp (s0.readReg64 (.gpr 29#5))
        (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 21#5)) w3
        (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
      sep_entail
    · simp [wp_norm]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [wp_norm, c22, c23, c24, c25, c26, c27, c28, cv]

theorem call_fgU8 (h : subroutine_ok Harness.Text.textProg 0x2141ac#64 finishGrowU8Spec) (s : State)
    (res op : BitVec 64) (oc nc off : Nat) (data : List (BitVec 8)) (hd : data.length = oc)
    (hnc0 : 0 < nc) (hocb : oc < 2 ^ 32) (hnc : nc < 2 ^ 32) (hoff : off < 2 ^ 32)
    (hfit : off + nc ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2141ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = res)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 oc) (hx2 : s.readReg64 (.gpr 2#5) = op)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nc)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((res ↦₆₄ 0#64) ∗ ((res + 8#64) ↦₆₄ newPtr1 off) ∗
         ((res + 16#64) ↦₆₄ BitVec.ofNat 64 nc) ∗
         (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + nc)) ∗ (newPtr1 off ↦ₛ data) ∗
         (op ↦ₛ data) ∗ stackFrameAt s.sp 48 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion res 24 ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
        memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗ stackFrameAt s.sp 48 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (res, op, oc, nc, off, data)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [finishGrowU8Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hd, hnc0, hocb, hnc, hoff, hfit⟩,
      by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [finishGrowU8Spec, satisfies_pure_sepConj] at h; exact h.1
  · intro R' code sf _ h
    simp only [finishGrowU8Spec, satisfies_pure_sepConj] at h; exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [finishGrowU8Spec, sepConj_assoc]

end Harness.Alloc
