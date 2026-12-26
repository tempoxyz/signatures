/-
`slh_verify_with::<Shake, 32>` after `with_context` (`0x233184`) to the call of `h_msg::<32>`:
confirm the signature length again, copy `PK.root` to `sp + 0x28` (read as 16 halfwords), and
set up the call's arguments.
-/
import Harness.Shake.Vfy32Pro
import Harness.Shake.Vfy16Cmp
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16
open Harness.Shake.Vfy16 (mulN addN)

namespace Harness.Shake.Vfy32

arm64_proof_prelude

theorem len32 (l : List (BitVec 8)) (h : l.length = 32) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31,
      l = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
           c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
     c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31], _ =>
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
           c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩

theorem split32 (p : BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
     c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8) :
    (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
           c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]) =
      ((p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7]) ∗
       ((p + 8#64) ↦ₛ [c8, c9, c10, c11, c12, c13, c14, c15]) ∗
       ((p + 16#64) ↦ₛ [c16, c17, c18, c19, c20, c21, c22, c23]) ∗
       ((p + 24#64) ↦ₛ [c24, c25, c26, c27, c28, c29, c30, c31])) := by
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
            c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] =
      [c0, c1, c2, c3, c4, c5, c6, c7] ++
      ([c8, c9, c10, c11, c12, c13, c14, c15] ++
       ([c16, c17, c18, c19, c20, c21, c22, c23] ++
        [c24, c25, c26, c27, c28, c29, c30, c31])) from rfl]
  simp only [pointsToBytes_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd]

/-- The root's sixteen halfwords at `0x1244662`. -/
abbrev Root32 (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : BitVec 16) : SepProp :=
  (0x1244662#64 ↦₁₆ h0) ∗ (0x1244664#64 ↦₁₆ h1) ∗ (0x1244666#64 ↦₁₆ h2) ∗ (0x1244668#64 ↦₁₆ h3) ∗
  (0x124466a#64 ↦₁₆ h4) ∗ (0x124466c#64 ↦₁₆ h5) ∗ (0x124466e#64 ↦₁₆ h6) ∗ (0x1244670#64 ↦₁₆ h7) ∗
  (0x1244672#64 ↦₁₆ h8) ∗ (0x1244674#64 ↦₁₆ h9) ∗ (0x1244676#64 ↦₁₆ h10) ∗ (0x1244678#64 ↦₁₆ h11) ∗
  (0x124467a#64 ↦₁₆ h12) ∗ (0x124467c#64 ↦₁₆ h13) ∗ (0x124467e#64 ↦₁₆ h14) ∗ (0x1244680#64 ↦₁₆ h15)

theorem root32_eq
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
     c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8) :
    (0x1244662#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
                      c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]) =
      Root32 (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14)
             (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30) := by
  simp only [Root32, ← pointsToBytes2_eq_pointsTo16]
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
            c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] =
    [c0, c1] ++ ([c2, c3] ++ ([c4, c5] ++ ([c6, c7] ++ ([c8, c9] ++ ([c10, c11] ++
      ([c12, c13] ++ ([c14, c15] ++ ([c16, c17] ++ ([c18, c19] ++ ([c20, c21] ++ ([c22, c23] ++
        ([c24, c25] ++ ([c26, c27] ++ ([c28, c29] ++ [c30, c31])))))))))))))) from rfl]
  simp only [pointsToBytes_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    BitVec.reduceAdd]

abbrev KA32 : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 64000000 in
/-- `0x233184` to the call of `h_msg::<32>`: confirm the signature length again, copy `PK.root`
to `sp + 0x28`, and set up `x0 = sp + 0x48`, `x1 = m`, `x2 = R`, `x3 = PK.seed`, `x4 = PK.root`,
`x5, x6` from `with_context`. -/
theorem vargs (s : State) (P wcp : BitVec 64) (m wcl ka dX : Nat)
    (hka : ka < 2 ^ 32) (hdX : dX < 2 ^ 40)
    (rt : List (BitVec 8)) (hrt : rt.length = 32)
    (v0 v1 v2 v3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233184#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ka)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (32 + 32 * ka + dX))
    (hx25 : s.readReg64 (.gpr 25#5) = 32#64)
    (hx27 : s.readReg64 (.gpr 27#5) = P)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 dX)
    (hnext : ∀ s1 : State, s1.pc = 0x23051c#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x233240#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 72#64 → s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m →
      s1.readReg64 (.gpr 2#5) = 0x1244682#64 → s1.readReg64 (.gpr 3#5) = 0x1244642#64 →
      s1.readReg64 (.gpr 4#5) = 0x1244662#64 → s1.readReg64 (.gpr 5#5) = wcp →
      s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 wcl →
      s1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (32 * ka) →
      s1.readReg64 (.gpr 25#5) = 0x1244642#64 →
      KeepRegsV KA32 s s1 →
      SepWP Harness.Text.textProg target s1
        (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x1244662#64 ↦ₛ rt) ∗
         ((s.sp + 24#64) ↦₆₄ wcp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 wcl) ∗
         ((s.sp + 40#64) ↦ₛ rt) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x1244662#64 ↦ₛ rt) ∗
       ((s.sp + 24#64) ↦₆₄ wcp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 wcl) ∗
       ((s.sp + 40#64) ↦₆₄ v0) ∗ ((s.sp + 48#64) ↦₆₄ v1) ∗
       ((s.sp + 56#64) ↦₆₄ v2) ∗ ((s.sp + 64#64) ↦₆₄ v3) ∗ F) post := by
  have hcode := vfy32_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := len32 rt hrt
  rw [root32_eq]
  simp only [Root32]
  wp_sym_steps 5
  have hfs : BitVec.ofNat 64 ka * 32#64 = BitVec.ofNat 64 (32 * ka) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, mulN _ _ (by omega), Nat.mul_comm]
  have hsum : BitVec.ofNat 64 (32 * ka) + 32#64 + BitVec.ofNat 64 dX =
      BitVec.ofNat 64 (32 + 32 * ka + dX) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addN, addN]
    congr 1; omega
  simp only [hfs, hsum, bne_self_eq_false, Bool.false_eq_true, ite_false]
  wp_sym_steps 42
  rw [Vfy16.rootw c0 c1 c2 c3 c4 c5 c6 c7, Vfy16.rootw c8 c9 c10 c11 c12 c13 c14 c15,
    Vfy16.rootw c16 c17 c18 c19 c20 c21 c22 c23, Vfy16.rootw c24 c25 c26 c27 c28 c29 c30 c31]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [root32_eq, split32 (s.sp + 40#64), pointsToBytes8_eq_pointsTo64,
      pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      show s.sp + 40#64 + 8#64 = s.sp + 48#64 from by bv_omega,
      show s.sp + 40#64 + 16#64 = s.sp + 56#64 from by bv_omega,
      show s.sp + 40#64 + 24#64 = s.sp + 64#64 from by bv_omega]
    simp only [Root32, wp_norm]
    ac_rfl
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KA32, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy32
