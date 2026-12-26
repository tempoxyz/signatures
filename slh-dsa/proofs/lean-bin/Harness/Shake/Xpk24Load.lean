/-
`xmss_pk_from_sig::<24>`'s outer-loop head (`0x22ef54` to `0x22f064`): the bounds check, the
signature chunk's 24 bytes into `sp + 304`, and the digit into `x29`.
-/
import Harness.Shake.Xpk24Code
import Harness.Shake.Thash24Ok
import Harness.Shake.Xpk16Load
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round

namespace Harness.Shake.Xpk24

arm64_proof_prelude

theorem bytes24 (x : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 : BitVec 8) :
    (x ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) =
     ((x ↦₈ d0) ∗
      ((x + 1#64) ↦₈ d1) ∗
      ((x + 2#64) ↦₈ d2) ∗
      ((x + 3#64) ↦₈ d3) ∗
      ((x + 4#64) ↦₈ d4) ∗
      ((x + 5#64) ↦₈ d5) ∗
      ((x + 6#64) ↦₈ d6) ∗
      ((x + 7#64) ↦₈ d7) ∗
      ((x + 8#64) ↦₈ d8) ∗
      ((x + 9#64) ↦₈ d9) ∗
      ((x + 10#64) ↦₈ d10) ∗
      ((x + 11#64) ↦₈ d11) ∗
      ((x + 12#64) ↦₈ d12) ∗
      ((x + 13#64) ↦₈ d13) ∗
      ((x + 14#64) ↦₈ d14) ∗
      ((x + 15#64) ↦₈ d15) ∗
      ((x + 16#64) ↦₈ d16) ∗
      ((x + 17#64) ↦₈ d17) ∗
      ((x + 18#64) ↦₈ d18) ∗
      ((x + 19#64) ↦₈ d19) ∗
      ((x + 20#64) ↦₈ d20) ∗
      ((x + 21#64) ↦₈ d21) ∗
      ((x + 22#64) ↦₈ d22) ∗
      ((x + 23#64) ↦₈ d23)) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem off24 (i : Nat) (hi : i < 2 ^ 32) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 i <<< 1) <<< 3 = BitVec.ofNat 64 (24 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem triple_bytes (a : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 : BitVec 8) :
    ((a ↦₆₄ Xpk16.pk8 d0 d1 d2 d3 d4 d5 d6 d7) ∗ ((a + 8#64) ↦₆₄ Xpk16.pk8 d8 d9 d10 d11 d12 d13 d14 d15) ∗
      ((a + 16#64) ↦₆₄ Xpk16.pk8 d16 d17 d18 d19 d20 d21 d22 d23)) =
      (a ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) := by
  rw [pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes,
    Xpk16.unpack_pk8, Xpk16.unpack_pk8, Xpk16.unpack_pk8,
    show [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23] =
      [d0, d1, d2, d3, d4, d5, d6, d7] ++ ([d8, d9, d10, d11, d12, d13, d14, d15] ++
        [d16, d17, d18, d19, d20, d21, d22, d23]) from rfl,
    pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_cons, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

theorem sw32_8 (d : BitVec 8) :
    BitVec.setWidth 32 (BitVec.zeroExtend 64 d) = BitVec.zeroExtend 32 d := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_setWidth]

theorem sw64_8 (d : BitVec 8) :
    BitVec.setWidth 64 (BitVec.zeroExtend 32 d) = BitVec.zeroExtend 64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_setWidth]

/-- The registers the load leaves alone. -/
abbrev KD : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22ef54` to the chain loop (`0x22f104`) or, for digit 15, straight to the absorb (`0x22f068`). -/
theorem sload (s : State) (sigp dp z0 z1 z2 : BitVec 64) (i lim d : Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 : BitVec 8)
    (hi : i < lim) (hlim : lim < 2 ^ 32) (hd : d < 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ef54#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i)
    (hnext : ∀ s' : State, s'.pc = (if 14 < d then 0x22f068#64 else 0x22f104#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d → KeepRegsV KD s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
         ((s.sp + 56#64) ↦₆₄ sigp) ∗
         ((s.sp + 304#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
         ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((sigp + BitVec.ofNat 64 (24 * i)) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
       ((s.sp + 56#64) ↦₆₄ sigp) ∗
       ((s.sp + 304#64) ↦₆₄ z0) ∗ ((s.sp + 312#64) ↦₆₄ z1) ∗ ((s.sp + 320#64) ↦₆₄ z2) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((sigp + BitVec.ofNat 64 (24 * i)) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗ F) post := by
  have hcode := xpk24_hasCode
  have hne : (BitVec.ofNat 64 i == BitVec.ofNat 64 lim) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  rw [bytes24]
  have hne2 : (BitVec.ofNat 64 i == 0x100000000#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  have hule : (BitVec.ofNat 32 d).ule 14#32 = decide (d ≤ 14) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]; congr 1; simp; omega
  wp_sym_steps 69
  try rw [hule]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [← triple_bytes, bytes24]
    simp only [Xpk16.pk8, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, sw32_8, sw64_8]
  · by_cases h : 14 < d
    · simp [wp_norm, h, show ¬ d ≤ 14 by omega]
    · simp [wp_norm, h, show d ≤ 14 by omega]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KD, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Xpk24
