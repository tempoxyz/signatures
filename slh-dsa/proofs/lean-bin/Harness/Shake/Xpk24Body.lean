/-
`xmss_pk_from_sig::<24>`'s outer loop body: chain `c`'s end copied to `sp + 568` and absorbed into
the public-key sponge at `sp + 96`, then the counter step (`0x22f068`, the absorb loop, `0x22ef44`).
-/
import Harness.Shake.Xpk24Wots
import Harness.Shake.Xpk24Load
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24

namespace Harness.Shake.Xpk24

arm64_proof_prelude

theorem m568 (x : BitVec 64) :
    memRegion (x + 568#64) 208 = memRegion (x + 568#64) 24 ∗ memRegion (x + 592#64) 184 := by
  rw [show memRegion (x + 568#64) 208 = memRegion (x + 568#64) (24 + 184) from rfl,
    memRegion_split _ 24 184 (by decide), BitVec.add_assoc]; rfl

/-- The registers the copy and absorb keep. -/
abbrev KO : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem ocopy (s : State) (siglen : BitVec 64) (v : List (BitVec 8)) (hv : v.length = 24)
    (A : Sponge.Lanes) (hA : A.length = 25) (k c : Nat) (hk : k < 136) (hc : c < 51)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f068#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 96#64) (h28 : s.readReg64 (.gpr 28#5) = s.sp + 568#64)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 51 then 0x22f240#64 else 0x22ef54#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (c + 1) → s'.readReg64 (.gpr 26#5) = siglen →
      KeepRegsV KO s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 96#64) ↦₆₄* (Sponge.absorbL (A, k) v).1) ∗
         ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k) v).2) ∗
         ((s.sp + 304#64) ↦ₛ v) ∗ memRegion (s.sp + 568#64) 208 ∗
         ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ 51#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 96#64) ↦₆₄* A) ∗ ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 304#64) ↦ₛ v) ∗ memRegion (s.sp + 568#64) 208 ∗
       ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ 51#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
      post := by
  obtain ⟨z0, z1, z2, hz, hzm⟩ := Xmss24.exists_unpack64_of_length_24 hv
  rw [m568]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 568#64) 24 ∗ (((s.sp + 96#64) ↦₆₄* A) ∗
      ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 k) ∗ ((s.sp + 304#64) ↦ₛ v) ∗
      memRegion (s.sp + 592#64) 184 ∗ ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ 51#64) ∗
      rc ∗ stackFrameAt s.sp 176 ∗ F))
    (by ac_rfl) ?_
  refine Xmss24.sepWP_mem24 fun d0 d1 d2 => ?_
  rw [hzm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcode := xpk24_hasCode
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (pkl_loop v hv 23 _ (s.sp + 96#64) (s.sp + 568#64) A k 0
    (((s.sp + 304#64) ↦ₛ v) ∗ memRegion (s.sp + 592#64) 184 ∗ ((s.sp + 24#64) ↦₆₄ siglen) ∗
      ((s.sp + 32#64) ↦₆₄ 51#64) ∗ F)
    target post hA hk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pkl, wp_norm]
    rw [hzm, hzm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h28]
  · simp [wp_norm, h27]
  intro sf hpcf hrunf half hspf hx8f hx28f hx27f hkf
  simp only [wp_norm] at hspf hx28f hx27f
  have e21 : sf.readReg64 (.gpr 21#5) = BitVec.ofNat 64 c := by
    rw [hkf.1 21#5 (by decide)]; simp [wp_norm, h21]
  have e26 : sf.readReg64 (.gpr 26#5) = siglen := by
    rw [hkf.1 26#5 (by decide)]; simp [wp_norm]
  simp only [Inv_pkl, List.drop_zero]
  rw [← hspf]
  wp_sym_steps 4
  rw [hspf]
  wp_reframe [(s.sp + 568#64) ↦ₛ v]
  refine Xmss16.atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp only [hspf, wp_norm]
    rw [hzm, m568]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp only [wp_norm, e21]
    rw [Xmss16.beq_succ c 51 hc (by decide)]
    by_cases h50 : c + 1 = 51 <;> simp [h50] <;> omega
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · simp only [wp_norm, e21]; exact Xmss16.succ_ofNat c (by omega)
  · simp only [wp_norm, e26]
  · simp only [KO, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm, hx28f, hx27f, h28, h27] <;>
      (rw [hkf.1 _ (by decide)]; simp [wp_norm])
  · simp only [wp_norm]; rw [hkf.2.2]; simp [wp_norm]

end Harness.Shake.Xpk24
