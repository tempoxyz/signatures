/-
`xmss_pk_from_sig::<32>`'s outer loop body: chain `c`'s end copied to `sp + 576` and absorbed into
the public-key sponge at `sp + 96`, then the counter step (`0x231714`, the absorb loop, `0x2315b0`).
-/
import Harness.Shake.Xpk32Wots
import Harness.Shake.Xpk32Load
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (atom_weaken beq_succ succ_ofNat)
open Harness.Shake.Wots32 (sepWP_mem32)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

theorem m576 (x : BitVec 64) :
    memRegion (x + 576#64) 208 = memRegion (x + 576#64) 32 ∗ memRegion (x + 608#64) 176 := by
  rw [show memRegion (x + 576#64) 208 = memRegion (x + 576#64) (32 + 176) from rfl,
    memRegion_split _ 32 176 (by decide), BitVec.add_assoc]; rfl

/-- The registers the copy and absorb keep. -/
abbrev KO : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem ocopy (s : State) (v : List (BitVec 8)) (hv : v.length = 32) (A : Sponge.Lanes)
    (hA : A.length = 25) (k c : Nat) (hk : k < 136) (hc : c < 67)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231714#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 304#64) (h28 : s.readReg64 (.gpr 28#5) = s.sp + 96#64)
    (h29 : s.readReg64 (.gpr 29#5) = s.sp + 576#64)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 67 then 0x2318cc#64 else 0x2315c0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c + 1) →
      s'.readReg64 (.gpr 29#5) = s.sp + 576#64 → KeepRegsV KO s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 96#64) ↦₆₄* (Sponge.absorbL (A, k) v).1) ∗
         ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k) v).2) ∗
         ((s.sp + 304#64) ↦ₛ v) ∗ memRegion (s.sp + 576#64) 208 ∗
         ((s.sp + 32#64) ↦₆₄ 67#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 96#64) ↦₆₄* A) ∗ ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 304#64) ↦ₛ v) ∗ memRegion (s.sp + 576#64) 208 ∗
       ((s.sp + 32#64) ↦₆₄ 67#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  obtain ⟨z0, z1, z2, z3, hz, hzm⟩ := exists_unpack64_of_length_32 hv
  rw [m576]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 576#64) 32 ∗ (((s.sp + 96#64) ↦₆₄* A) ∗
      ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 k) ∗ ((s.sp + 304#64) ↦ₛ v) ∗
      memRegion (s.sp + 608#64) 176 ∗ ((s.sp + 32#64) ↦₆₄ 67#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F))
    (by ac_rfl) ?_
  refine sepWP_mem32 fun d0 d1 d2 d3 => ?_
  rw [hzm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcode := xpk32_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (pkl_loop v hv 31 _ (s.sp + 96#64) (s.sp + 576#64) A k 0
    (((s.sp + 304#64) ↦ₛ v) ∗ memRegion (s.sp + 608#64) 176 ∗ ((s.sp + 32#64) ↦₆₄ 67#64) ∗ F)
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
  · simp [wp_norm, h29]
  · simp [wp_norm, h28]
  intro sf hpcf hrunf half hspf hx8f hx29f hx28f hkf
  simp only [wp_norm] at hspf hx29f hx28f
  have e24 : sf.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c := by
    rw [hkf.1 24#5 (by decide)]; simp [wp_norm, h24]
  simp only [Inv_pkl, List.drop_zero]
  rw [← hspf]
  wp_sym_steps 4
  rw [hspf]
  wp_reframe [(s.sp + 576#64) ↦ₛ v]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp only [hspf, wp_norm]
    rw [hzm, m576]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp only [wp_norm, e24]
    rw [beq_succ c 67 hc (by decide)]
    by_cases h66 : c + 1 = 67 <;> simp [h66] <;> omega
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · simp only [wp_norm, e24]; exact succ_ofNat c (by omega)
  · simp [wp_norm, hx29f]
  · simp only [KO, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm, hx28f, h28] <;>
      (rw [hkf.1 _ (by decide)]; simp [wp_norm])
  · simp only [wp_norm]; rw [hkf.2.2]; simp [wp_norm]

end Harness.Shake.Xpk32

