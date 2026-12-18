/-
`seed_ctx` (0x216568, `<Sha2 as Family<16>>::seed_ctx`): prologue to the `memset` return, and the
loads of `PK.seed` into `W_0 … W_3`.
-/
import Harness.Sha2.SeedCtx16Code
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SeedCtx16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

open Harness.Adrs in
theorem lo_cell (A B : BitVec 64) :
    BitVec.setWidth 64 (be32 ((A ++ B).extractLsb' 96 32) ++ be32 ((A ++ B).extractLsb' 64 32) ++
      be32 ((A ++ B).extractLsb' 32 32) ++ be32 ((A ++ B).extractLsb' 0 32)) =
    be32 (B.extractLsb' 32 32) ++ be32 (B.extractLsb' 0 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [be32, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  iterate 64 (rcases i with _ | i; · simp)
  omega

open Harness.Adrs in
theorem hi_cell (A B : BitVec 64) :
    (be32 ((A ++ B).extractLsb' 96 32) ++ be32 ((A ++ B).extractLsb' 64 32) ++
      be32 ((A ++ B).extractLsb' 32 32) ++ be32 ((A ++ B).extractLsb' 0 32)).extractLsb' 64 64 =
    be32 (A.extractLsb' 32 32) ++ be32 (A.extractLsb' 0 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [be32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  iterate 64 (rcases i with _ | i; · simp)
  omega

/-- The little-endian 64-bit value the code assembles from eight bytes. -/
abbrev le8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  BitVec.setWidth 64 b2 <<< 16 ||| BitVec.setWidth 64 b3 <<< 24 |||
    (BitVec.setWidth 64 b0 ||| BitVec.setWidth 64 b1 <<< 8) |||
  (BitVec.setWidth 64 (BitVec.setWidth 32 b6 <<< 16) |||
      BitVec.setWidth 64 (BitVec.setWidth 32 b7 <<< 24) |||
    (BitVec.setWidth 64 b4 ||| BitVec.setWidth 64 (BitVec.setWidth 32 b5 <<< 8))) <<< 32

open Harness.Adrs in
theorem bytes_cell (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    be32 ((le8 b0 b1 b2 b3 b4 b5 b6 b7).extractLsb' 32 32) ++
      be32 ((le8 b0 b1 b2 b3 b4 b5 b6 b7).extractLsb' 0 32) =
    (b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [le8, be32, BitVec.getLsbD_append, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  iterate 64 (rcases i with _ | i; · simp)
  omega

set_option maxHeartbeats 8000000 in
/-- Entry to the return from `memset`: registers saved, frame opened, `W[16..64]` zeroed. -/
theorem pro (hms : MemsetOk) (s : State) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216568#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x2165a4#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 368#64 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 20#5) = s.sp - 368#64 + 80#64 →
      KeepRegs [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 368#64 + 80#64) ↦ₛ List.replicate 192 0#8) ∗
         ((s.sp - 368#64 + 272#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 368#64 + 288#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 368#64 + 296#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
         ((s.sp - 368#64 + 304#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((s.sp - 368#64 + 312#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         ((s.sp - 368#64 + 320#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
         ((s.sp - 368#64 + 328#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 368#64 + 336#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 368#64 + 344#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 368#64 + 352#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 368#64 + 360#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 368#64 + 80#64) 192 ∗
       ((s.sp - 368#64 + 272#64) ↦₆₄ c0) ∗ ((s.sp - 368#64 + 288#64) ↦₆₄ c1) ∗
       ((s.sp - 368#64 + 296#64) ↦₆₄ c2) ∗ ((s.sp - 368#64 + 304#64) ↦₆₄ c3) ∗
       ((s.sp - 368#64 + 312#64) ↦₆₄ c4) ∗ ((s.sp - 368#64 + 320#64) ↦₆₄ c5) ∗
       ((s.sp - 368#64 + 328#64) ↦₆₄ c6) ∗ ((s.sp - 368#64 + 336#64) ↦₆₄ c7) ∗
       ((s.sp - 368#64 + 344#64) ↦₆₄ c8) ∗ ((s.sp - 368#64 + 352#64) ↦₆₄ c9) ∗
       ((s.sp - 368#64 + 360#64) ↦₆₄ c10) ∗ F) post := by
  have hcode := seedCtx_hasCode
  wp_sym_steps 15
  refine call_memset hms _ (s.sp - 368#64 + 80#64) 0#8 192 (by decide) _ 0x2165a4#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  have hk := KeepRegs.of_calleeSaved (rs := [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs
  obtain ⟨c19, c20, c21, _⟩ := hcs
  refine hnext sf hpcf hrunf half (by rw [hspf]; simp [wp_norm]) ?_ ?_ ?_ ?_
  · rw [c19]; simp [wp_norm]
  · rw [c21]; simp [wp_norm]
  · rw [c20]; simp [wp_norm]
  · obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have h := k1 r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h ⊢ <;> exact h
    · simp [wp_norm] at k2 ⊢; exact k2
    · simp [wp_norm] at k3 ⊢; exact k3

set_option maxHeartbeats 16000000 in
/-- The sixteen `PK.seed` bytes loaded as `W_0 … W_3` (big-endian) at `S + 16`, zeros through
`S + 80`; `S` and `S + 8` are left scratch. -/
theorem loads (s : State) (S pk : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2165a4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx21 : s.readReg64 (.gpr 21#5) = pk)
    (hnext : ∀ s' : State, s'.pc = 0x216658#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 8#5) = 48#64 → s'.readReg64 (.gpr 1#5) = pk →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      ∀ v0 v1 w2 w3 : BitVec 64,
      w2 = (b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3) →
      w3 = (b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11) →
      SepWP Harness.Text.textProg target s'
      ((pk ↦₈ b0) ∗ ((pk + 1#64) ↦₈ b1) ∗ ((pk + 2#64) ↦₈ b2) ∗ ((pk + 3#64) ↦₈ b3) ∗
       ((pk + 4#64) ↦₈ b4) ∗ ((pk + 5#64) ↦₈ b5) ∗ ((pk + 6#64) ↦₈ b6) ∗ ((pk + 7#64) ↦₈ b7) ∗
       ((pk + 8#64) ↦₈ b8) ∗ ((pk + 9#64) ↦₈ b9) ∗ ((pk + 10#64) ↦₈ b10) ∗ ((pk + 11#64) ↦₈ b11) ∗
       ((pk + 12#64) ↦₈ b12) ∗ ((pk + 13#64) ↦₈ b13) ∗ ((pk + 14#64) ↦₈ b14) ∗ ((pk + 15#64) ↦₈ b15) ∗
       (S ↦₆₄ v0) ∗ ((S + 8#64) ↦₆₄ v1) ∗
       ((S + 16#64) ↦₆₄ w2) ∗ ((S + 24#64) ↦₆₄ w3) ∗
       ((S + 32#64) ↦₆₄ 0#64) ∗ ((S + 40#64) ↦₆₄ 0#64) ∗ ((S + 48#64) ↦₆₄ 0#64) ∗ ((S + 56#64) ↦₆₄ 0#64) ∗
       ((S + 64#64) ↦₆₄ 0#64) ∗ ((S + 72#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pk ↦₈ b0) ∗ ((pk + 1#64) ↦₈ b1) ∗ ((pk + 2#64) ↦₈ b2) ∗ ((pk + 3#64) ↦₈ b3) ∗
       ((pk + 4#64) ↦₈ b4) ∗ ((pk + 5#64) ↦₈ b5) ∗ ((pk + 6#64) ↦₈ b6) ∗ ((pk + 7#64) ↦₈ b7) ∗
       ((pk + 8#64) ↦₈ b8) ∗ ((pk + 9#64) ↦₈ b9) ∗ ((pk + 10#64) ↦₈ b10) ∗ ((pk + 11#64) ↦₈ b11) ∗
       ((pk + 12#64) ↦₈ b12) ∗ ((pk + 13#64) ↦₈ b13) ∗ ((pk + 14#64) ↦₈ b14) ∗ ((pk + 15#64) ↦₈ b15) ∗
       (S ↦₆₄ c0) ∗ ((S + 8#64) ↦₆₄ c1) ∗ ((S + 16#64) ↦₆₄ c2) ∗ ((S + 24#64) ↦₆₄ c3) ∗
       ((S + 32#64) ↦₆₄ c4) ∗ ((S + 40#64) ↦₆₄ c5) ∗ ((S + 48#64) ↦₆₄ c6) ∗ ((S + 56#64) ↦₆₄ c7) ∗
       ((S + 64#64) ↦₆₄ c8) ∗ ((S + 72#64) ↦₆₄ c9) ∗ F) post := by
  have hcode := seedCtx_hasCode
  subst hsp
  wp_sym_steps 45
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_ _ _ _ _ ?_ ?_
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (lo_cell _ _).trans (bytes_cell b0 b1 b2 b3 b4 b5 b6 b7)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (hi_cell _ _).trans (bytes_cell b8 b9 b10 b11 b12 b13 b14 b15)

end Harness.Sha2.SeedCtx16
