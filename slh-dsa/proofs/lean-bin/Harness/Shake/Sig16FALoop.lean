/-
`slh_sign_internal::<16>`'s FORS authentication path loop for tree `i` (`0x227e8c` to
`0x227cdc`): the siblings at heights `j, …, a - 1` appended to the signature `Vec<u8>`.
-/
import Harness.Shake.Sig16FAPush
import Harness.Shake.Sig16FMath
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Alloc

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the loop keeps. -/
abbrev KA2 : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 26#5, 27#5]

set_option maxHeartbeats 80000000 in
theorem aloop (hmc : MemcpyOk)
    (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 doReserve1Spec)
    (hF : ∀ z, subroutine_ok Harness.Text.textProg 0x2288c0#64 (Fors16.fors16Spec z))
    (sk seed : List (BitVec 8)) (hsk : sk.length = 16) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (kp w2 w3 : BitVec 32) (i d a FS : Nat)
    (ha : a < 32) (hI : (i + 1) * 2 ^ a ≤ 2 ^ 32) (hd : d < 2 ^ a)
    (hFS : Fors16.frameN a ≤ FS) (hFS64 : FS < 2 ^ 63) :
    ∀ (r j : Nat) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
      (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
      j + r = a → 0 < r → VInv off0 cap data.length off ptr →
      off0 + 4 * (data.length + 16 * r) ≤ 0x1000000 →
      s.pc = 0x227e8c#64 → s.status = .Running → s.spAligned = true →
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j →
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i →
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d →
      s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 data.length →
      s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 r →
      (∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
        VInv off0 cap' (data.length + 16 * r) off' ptr' →
        s'.pc = 0x227cdc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
        s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (data.length + 16 * r) →
        s'.readReg64 (.gpr 25#5) = ptr' → KeepRegs KA2 s s' →
        SepWP Harness.Text.textProg target s'
          (VM s.sp off0 cap' ptr' off'
              (data ++ (List.range' j r).flatMap (authB seed sk layer tree kp i d a)) ∗
           ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16 * r)) ∗
           memRegion (s.sp + 688#64) 16 ∗ ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
           At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
           stackFrameAt s.sp FS ∗ F) post) →
      SepWP Harness.Text.textProg target s
        (VM s.sp off0 cap ptr off data ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
         memRegion (s.sp + 688#64) 16 ∗ ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
         At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp FS ∗ F) post := by
  intro r
  induction r with
  | zero => intro j s ptr off0 cap off data F target post _ h0; omega
  | succ r ih =>
  intro j s ptr off0 cap off data F target post hja _ hv hfit hpc hrun hal hx19 hx21 hx22 hx24 hx28
    hnext
  have hj : j < a := by omega
  have hpow : 2 ^ a = 2 ^ j * 2 ^ (r + 1) := by rw [← Nat.pow_add, hja]
  have hp1 : 1 < 2 ^ (r + 1) := Nat.one_lt_two_pow (by omega)
  have hiA : i * 2 ^ (r + 1) + 2 ^ (r + 1) ≤ 2 ^ 32 := by
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hI
  have hdA : d / 2 ^ j ^^^ 1 < 2 ^ (r + 1) :=
    Nat.xor_lt_two_pow (Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hd)) hp1
  have hd32 : d < 2 ^ 32 := by
    have : 2 ^ a ≤ 2 ^ 32 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hI
    omega
  have hN : Fors16.frameN j + (FS - Fors16.frameN j) = FS := by
    simp only [Fors16.frameN] at hFS ⊢; omega
  have hN2 : 112 + (Fors16.frameN j - 112) = Fors16.frameN j := by simp only [Fors16.frameN]; omega
  have e1 := stackFrameAt_split s.sp (Fors16.frameN j) (FS - Fors16.frameN j) (by omega)
  have e2 := stackFrameAt_split s.sp 112 (Fors16.frameN j - 112) (by simp only [Fors16.frameN]; omega)
  rw [hN] at e1
  rw [hN2] at e2
  generalize hG : stackFrameAt (s.sp - BitVec.ofNat 64 (Fors16.frameN j)) (FS - Fors16.frameN j) = G
    at e1
  generalize hH : stackFrameAt (s.sp - BitVec.ofNat 64 112) (Fors16.frameN j - 112) = H at e2
  have hra : a - j = r + 1 := by omega
  rw [e1]
  refine sepWP_of_pre_eq ?_ (anode i j (r + 1) d (hF j) s sk seed hsk hseed layer tree kp w2 w3
    (by omega) (by omega) hiA hdA hd32
    (VM s.sp off0 cap ptr off data ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ G ∗ F)
    target post hpc hrun hal hx19 hx21 hx22 hx28 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  have hnode := forsH_length seed sk layer tree 3#32 kp j
    (BitVec.ofNat 32 (i * 2 ^ (r + 1) + (d / 2 ^ j ^^^ 1)))
  have hab : Fors16.forsH seed sk layer tree 3#32 kp j
      (BitVec.ofNat 32 (i * 2 ^ (r + 1) + (d / 2 ^ j ^^^ 1))) =
      authB seed sk layer tree kp i d a j := by simp only [authB, hra]
  rw [hab] at hnode
  rw [e2, hab]
  refine sepWP_of_pre_eq ?_ (apush hmc hdr s1 ptr off0 cap off j (r + 1) data _ hnode hv
    (by omega) (by omega) (by omega) (by omega)
    (((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
     At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ H ∗ G ∗ F)
    target post hpc1 hrun1 hal1 (by rw [hk1.1 24#5 (by decide)]; exact hx24)
    (by rw [hk1.1 19#5 (by decide)]; exact hx19) (by rw [hk1.1 28#5 (by decide)]; exact hx28) ?_)
  · rw [hsp1]; ac_rfl
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h19 h24 h25 h28 hk2
  have hsp : s2.sp = s.sp := hsp2.trans hsp1
  have hK : KeepRegs KA2 s s2 := by
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · rw [hk2.1 q hq, hk1.1 q (by
        simp only [KA2, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h | h | h | h <;> subst h <;> decide)]
    · rw [hk2.2.1, hk1.2.1]
    · rw [hk2.2.2, hk1.2.2]
  have hfold : ∀ (P : SepProp) (n : Nat) (bs : List (BitVec 8)), bs.length = 16 →
      (P ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 n) ∗ ((s.sp + 688#64) ↦ₛ bs) ∗
        stackFrameAt s.sp 112 ∗ ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
        At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ H ∗ G ∗ F) ⊢
      (P ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 n) ∗ memRegion (s.sp + 688#64) 16 ∗
        ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
        At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
        stackFrameAt s.sp FS ∗ F) := by
    intro P n bs hbs
    rw [e1, e2]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (pointsToBytes_entails_memRegion_of_length hbs)))) (Entails.of_eq ?_)
    ac_rfl
  by_cases hr1 : r = 0
  · subst hr1
    simp only [ite_true] at hpc2
    rw [hsp1]
    refine SepWP.weaken_pre (hfold _ _ _ hnode) ?_
    have := hnext s2 cap2 ptr2 off2 (by simpa using hv2) hpc2 hrun2 hal2 hsp (by simpa using h24)
      h25 hK
    simpa [List.range'] using this
  · have hne : r + 1 ≠ 1 := by omega
    rw [if_neg hne] at hpc2
    rw [hsp1]
    refine SepWP.weaken_pre (hfold _ _ _ hnode) ?_
    rw [← hsp]
    refine sepWP_of_pre_eq ?_ (ih (j + 1) s2 ptr2 off0 cap2 off2
      (data ++ authB seed sk layer tree kp i d a j) F target post (by omega) (by omega)
      (by rw [List.length_append, hnode]; exact hv2)
      (by rw [List.length_append, hnode]; omega) hpc2 hrun2 hal2 (by rw [h19])
      (by rw [hk2.1 21#5 (by decide), hk1.1 21#5 (by decide), hx21])
      (by rw [hk2.1 22#5 (by decide), hk1.1 22#5 (by decide), hx22])
      (by rw [List.length_append, hnode, h24]) (by rw [h28]; simp) ?_)
    · simp only [hsp, List.length_append, hnode]
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h24' h25' hk'
    have hl : (data ++ authB seed sk layer tree kp i d a j).length + 16 * r =
        data.length + 16 * (r + 1) := by rw [List.length_append, hnode]; omega
    rw [hl] at hv' h24'
    refine sepWP_of_pre_eq ?_ (hnext s' cap' ptr' off' hv' hpc' hrun' hal' (hsp'.trans hsp) h24'
      h25' ?_)
    · simp only [hl, hsp, List.range'_succ, List.flatMap_cons, List.append_assoc]
    · refine ⟨fun q hq => ?_, ?_, ?_⟩
      · rw [hk'.1 q hq, hK.1 q hq]
      · rw [hk'.2.1, hK.2.1]
      · rw [hk'.2.2, hK.2.2]

end Harness.Shake.Sig16
