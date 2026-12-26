/-
`goU8_ok`: `RawVec<u8>::grow_one` (`0x2142b4`) moves a full `Vec<u8>` buffer of capacity `cap`
to a fresh `ncOf1 cap`-byte block of the bump arena, where `ncOf1 cap = max(2·cap, 8)`.
-/
import Harness.Alloc.FinishGrowU8
import Harness.Alloc.GrowOneU8Code
import Harness.Alloc.GrowOne
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Alloc

arm64_proof_prelude

abbrev ncOf1 (cap : Nat) : Nat := if 8 < 2 * cap then 2 * cap else 8

theorem ofNat_ncOf1 (cap : Nat) :
    BitVec.ofNat 64 (ncOf1 cap) = if 8 < 2 * cap then BitVec.ofNat 64 (2 * cap) else 8#64 := by
  unfold ncOf1; split <;> rfl

theorem cap1_eq (cap : Nat) (h : cap < 2 ^ 62) :
    (if (8#64).ult (BitVec.ofNat 64 cap <<< 1) = true then BitVec.ofNat 64 cap <<< 1 else 8#64) =
      BitVec.ofNat 64 (ncOf1 cap) := by
  have hs : BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (2 * cap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [hs]
  unfold ncOf1
  by_cases h4 : 8 < 2 * cap
  · have hu : (8#64).ult (BitVec.ofNat 64 (2 * cap)) = true := by
      unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    simp [hu, h4]
  · have hu : (8#64).ult (BitVec.ofNat 64 (2 * cap)) = false := by
      unfold BitVec.ult; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    simp [hu, h4]

def growOneU8Spec : Spec (BitVec 64 × BitVec 64 × Nat × Nat × List (BitVec 8)) where
  pre := fun (vp, ptr, cap, off, data) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = vp ∧ data.length = cap ∧ cap < 2 ^ 28 ∧ off < 2 ^ 32 ∧
      off + ncOf1 cap ≤ 0x1000000⌝ ∗
    (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ HeapAt off ∗
    stackFrameAt s0.sp 112
  post := fun (vp, ptr, cap, off, data) s0 _ =>
    (vp ↦₆₄ BitVec.ofNat 64 (ncOf1 cap)) ∗ ((vp + 8#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
    memRegion (newPtr1 off + BitVec.ofNat 64 cap) (ncOf1 cap - cap) ∗ (ptr ↦ₛ data) ∗
    HeapAt (off + ncOf1 cap) ∗ stackFrameAt s0.sp 112

set_option maxHeartbeats 32000000 in
theorem goU8_ok (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec := by
  have hfg := fgU8_ok hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨vp, ptr, cap, off, data⟩ R s0 hpc hrun hpre hal
  simp only [growOneU8Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hd, hcap, hoff, hfit⟩, hm⟩ := hpre
  have hcn : cap ≤ ncOf1 cap := by unfold ncOf1; split <;> omega
  have hnc0 : 0 < ncOf1 cap := by unfold ncOf1; split <;> omega
  have hncb : ncOf1 cap < 2 ^ 32 := by unfold ncOf1; split <;> omega
  simp only [HeapAt] at hm
  rw [heap_alloc1 off cap (ncOf1 cap) hcn hoff hfit,
    show off - off = 0 from Nat.sub_self off, memRegion_zero, emp_sepConj, frame112,
    show stackFrameAt s0.sp 32 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 4] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 4⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 4)) ↦₆₄* ws) ∗ (vp ↦₆₄ BitVec.ofNat 64 cap) ∗
      ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr1 off) cap ∗ memRegion (s0.sp - 56#64) 24 ∗
      stackFrameAt (s0.sp - 64#64) 48 ∗
      (memRegion (newPtr1 off + BitVec.ofNat 64 cap) (ncOf1 cap - cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 (off + ncOf1 cap))
          (0x1000000 - (off + ncOf1 cap)) ∗ memRegion (s0.sp - 64#64) 8) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ a b c d, ws = [a, b, c, d] := by
    match ws, hws with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [words4] at hm
  generalize hJ : memRegion (newPtr1 off + BitVec.ofNat 64 cap) (ncOf1 cap - cap) ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 (off + ncOf1 cap))
      (0x1000000 - (off + ncOf1 cap)) ∗ memRegion (s0.sp - 64#64) 8 = J at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((((s0.sp - 32#64) ↦₆₄ u0) ∗
    ((s0.sp - 24#64) ↦₆₄ u1) ∗ ((s0.sp - 16#64) ↦₆₄ u2) ∗ ((s0.sp - 8#64) ↦₆₄ u3) ∗
    (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗
    (memRegion (s0.sp - 56#64) 24 ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr1 off) cap ∗ (ptr ↦ₛ data) ∗ stackFrameAt (s0.sp - 64#64) 48 ∗ J)) ∗
    R))) hm, ?_⟩
  clear hm
  have hcode := growOneU8_hasCode
  have hceq := cap1_eq cap (by omega)
  wp_sym_steps 13
  refine sepWP_of_pre_eq ?_ (call_fgU8 hfg _ (s0.sp - 56#64) ptr cap (ncOf1 cap) off data hd hnc0
    (by omega) hncb hoff hfit
    (((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s0.sp - 24#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ J)
    0x2142e8#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hd]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hceq]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [show s0.sp - 56#64 + 8#64 = s0.sp - 48#64 from by bv_omega,
    show s0.sp - 56#64 + 16#64 = s0.sp - 40#64 from by bv_omega]
  wp_sym_steps 9
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun1]) ⟨fun hmf => ?_, ?_, ?_⟩
  · refine Satisfies.mono (sepConj_mono_left ?_) hmf
    subst hJ
    simp only [growOneU8Spec, HeapAt, frame112, ofNat_ncOf1]
    sep_frame_apply entails_frame_left (frame32 s0.sp (s0.readReg64 (.gpr 29#5))
      (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
    sep_frame_apply entails_frame_left (cells24 (s0.sp - 56#64) 0#64 (newPtr1 off)
      (BitVec.ofNat 64 (ncOf1 cap)))
    first | sep_entail | (simp only [wp_norm, hceq]; sep_entail)
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [wp_norm, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv]

theorem call_goU8 (h : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec) (s : State)
    (vp ptr : BitVec 64) (cap off : Nat) (data : List (BitVec 8)) (hd : data.length = cap)
    (hcap : cap < 2 ^ 28) (hoff : off < 2 ^ 32) (hfit : off + ncOf1 cap ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2142b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((vp ↦₆₄ BitVec.ofNat 64 (ncOf1 cap)) ∗ ((vp + 8#64) ↦₆₄ newPtr1 off) ∗
         (newPtr1 off ↦ₛ data) ∗
         memRegion (newPtr1 off + BitVec.ofNat 64 cap) (ncOf1 cap - cap) ∗
         (ptr ↦ₛ data) ∗ HeapAt (off + ncOf1 cap) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ HeapAt off ∗
        stackFrameAt s.sp 112 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (vp, ptr, cap, off, data)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [growOneU8Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hd, hcap, hoff, hfit⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [growOneU8Spec, satisfies_pure_sepConj] at h; exact h.1
  · intro R' code sf _ h
    simp only [growOneU8Spec, satisfies_pure_sepConj] at h; exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [growOneU8Spec, sepConj_assoc]

end Harness.Alloc
