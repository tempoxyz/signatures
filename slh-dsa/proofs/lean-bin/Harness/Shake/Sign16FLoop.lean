/-
`slh_sign_internal_with::<Shake, 16>`: the FORS loop over trees (`0x22ad60` to `0x22ae90`).
-/
import Harness.Shake.Sign16FTree
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Alloc
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem loopP0 (c x1 x2 x3 x4 x5 x6 x7 R : SepProp) :
    (c ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ R) = (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ c ∗ R) := by
  ac_rfl

theorem loopP1 (z1 z2 M z4 z5 z6 z7 z8 z9 z10 K z12 z13 z14 z15 z16 z17 : SepProp) :
    (z1 ∗ z2 ∗ M ∗ z4 ∗ z5 ∗ z6 ∗ z7 ∗ z8 ∗ z9 ∗ z10 ∗ K ∗ z12 ∗ z13 ∗ z14 ∗ z15 ∗ z16 ∗ z17) =
    (K ∗ M ∗ (z1 ∗ z2 ∗ z4 ∗ z5 ∗ z12 ∗ z13 ∗ z14 ∗ z7 ∗ z8 ∗ z9 ∗ z10 ∗ z6 ∗ z15 ∗ z16 ∗ z17)) := by
  ac_rfl

theorem loopP2 (z1 z2 N z4 z5 z6 z7 z8 z9 z10 L z12 z13 z14 z15 z16 z17 : SepProp) :
    (L ∗ N ∗ (z1 ∗ z2 ∗ z4 ∗ z5 ∗ z12 ∗ z13 ∗ z14 ∗ z7 ∗ z8 ∗ z9 ∗ z10 ∗ z6 ∗ z15 ∗ z16 ∗ z17)) =
    (N ∗ z1 ∗ z2 ∗ L ∗ z4 ∗ z5 ∗ z12 ∗ z13 ∗ z14 ∗ z7 ∗ z8 ∗ z9 ∗ z10 ∗ z6 ∗ z15 ∗ z16 ∗ z17) := by
  ac_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One trip round the FORS tree loop: tree `i` appended, then `0x22ae40` to the loop test. -/
theorem forsBody (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (Fors16.fors16Spec z))
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ty kq w2 w3 : BitVec 32) (v29 : BitVec 64)
    (dp ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (ds : List Nat)
    (hv : VIo off0 cap data.length off ptr)
    (i n k : Nat) (hfit : off0 + 4 * (data.length + 16 + 16 * (n + 1)) ≤ 0x1000000)
    (ha32 : n + 1 < 32) (hi : i < ds.length) (hds : ds[i] < 2 ^ (n + 1))
    (hI : (i + 1) * 2 ^ (n + 1) ≤ 2 ^ 32) (hdl : ds.length < 2 ^ 32) (hk : k < 2 ^ 32)
    (hik : i < k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ad60#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = dp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx23 : (s.readReg64 (.gpr 23#5)).truncate 32 = layer)
    (hx24 : s.readReg64 (.gpr 24#5) = ptr)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16 + 16 * (n + 1)) off' ptr' →
      s'.pc = (if i + 1 = k then 0x22ae90#64 else 0x22ad60#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = dp →
      s'.readReg64 (.gpr 29#5) = v29 →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 16 + 16 * (n + 1)) →
      s'.readReg64 (.gpr 24#5) = ptr' →
      KeepRegsV [23#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 656#64) 28 ∗
         VMo (s.sp + 416#64) off0 cap' ptr' off'
            (data ++ skV seed sk layer tree kp (ds[i] + i * 2 ^ (n + 1)) ++
              authPathF seed sk layer tree ty kq i ds[i] 0 (n + 1)) ∗
         ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16 + 16 * (n + 1))) ∗
         memRegion (s.sp + 376#64) 16 ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
         ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
         (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
         At (s.sp + 448#64) layer tree ty kq w2 w3 ∗
         ((s.sp + 64#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 656#64) 28 ∗
       VMo (s.sp + 416#64) off0 cap ptr off data ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 376#64) 16 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
       (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
       At (s.sp + 448#64) layer tree ty kq w2 w3 ∗
       ((s.sp + 64#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ F) post := by
  have hcode := sign16_hasCode
  apply Harness.Shake.Xmss16.sepWP_mem28
  intro o0 o1 o2 o3 o4 o5
  rw [loopP0]
  refine treeStep hdr hmc hth hfn s seed sk hseed hsk layer tree kp o0 o1 o2 o3 o4 o5 ty kq w2 w3
    dp ptr off0 cap off data ds hv i n hfit ha32 hi hds hI hdl
    (((s.sp + 64#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ F) target post hpc hrun hal hx19 hx20
    hx22 hx23 hx24 hx26 ?_
  intro s1 cap1 ptr1 off1 hv1 hpc1 hrun1 hal1 hsp1 h29 h22 h24 hk1
  have e20 : s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i := by rw [hk1.1 20#5 (by decide), hx20]
  have e25 : s1.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k := by rw [hk1.1 25#5 (by decide), hx25]
  rw [← hsp1]
  wp_sym_steps 5
  have e1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hc : (BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 k) = decide (i + 1 = k) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · intro h; rw [h]
  rw [e1, hc]
  simp only [decide_eq_true_eq]
  refine SepWP.weaken_pre ?_ (hnext _ cap1 ptr1 off1 hv1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hsp1]
    refine Entails.trans (Entails.of_eq (loopP1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      (Entails.trans (sepConj_mono (pointsToBytes_entails_memRegion_of_length
        (a := s.sp + 376#64) (skV_length seed sk layer tree kp (ds[i] + i * 2 ^ (n + 1))))
        (sepConj_mono_left (Entails.of_eq
          (memRegion_split_le (s.sp + 656#64) 16 28 (by omega) (by omega)).symm)))
      (Entails.of_eq (loopP2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm, hsp1]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h22]
  · simp [wp_norm, h24]
  · refine ⟨fun q hq => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with h | h | h | h | h <;> subst h <;>
        simp [wp_norm, hk1.1 23#5 (by decide), hk1.1 25#5 (by decide), hk1.1 26#5 (by decide),
          hk1.1 27#5 (by decide), hk1.1 28#5 (by decide)]
    · simp [wp_norm, hk1.2.2]

/-- The FORS signature bytes for trees `i, i+1, ..., i+m-1`: each tree's secret-key value of leaf
`ds[j]` then its authentication path of `n + 1` siblings. -/
def forsSigF (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp ty kq : BitVec 32)
    (n : Nat) (ds : List Nat) : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | i, m + 1 => skV seed sk layer tree kp (ds.getD i 0 + i * 2 ^ (n + 1)) ++
      authPathF seed sk layer tree ty kq i (ds.getD i 0) 0 (n + 1) ++
      forsSigF seed sk layer tree kp ty kq n ds (i + 1) m

theorem getD_eq' (ds : List Nat) (i : Nat) (h : i < ds.length) : ds.getD i 0 = ds[i] := by
  simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- The FORS tree loop, `0x22ad60` to `0x22ae90`, for trees `i` to `i + m`. -/
theorem forsLoop (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (Fors16.fors16Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ty kq w2 w3 : BitVec 32) (v29 dp : BitVec 64) (ds : List Nat) (n : Nat)
    (ha32 : n + 1 < 32) (hdl : ds.length < 2 ^ 32)
    (hds : ∀ j (h : j < ds.length), ds[j] < 2 ^ (n + 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (m i : Nat) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)),
    VIo off0 cap data.length off ptr →
    off0 + 4 * (data.length + (m + 1) * (16 + 16 * (n + 1))) ≤ 0x1000000 →
    i + m < ds.length → (i + m + 1) * 2 ^ (n + 1) ≤ 2 ^ 32 →
    s.pc = 0x22ad60#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = dp →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
    (s.readReg64 (.gpr 23#5)).truncate 32 = layer →
    s.readReg64 (.gpr 24#5) = ptr →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (i + m + 1) →
    s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1) →
    (∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + (m + 1) * (16 + 16 * (n + 1))) off' ptr' →
      s'.pc = 0x22ae90#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = dp →
      s'.readReg64 (.gpr 29#5) = v29 →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (i + m + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + (m + 1) * (16 + 16 * (n + 1))) →
      s'.readReg64 (.gpr 24#5) = ptr' →
      KeepRegsV [23#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 656#64) 28 ∗
         VMo (s.sp + 416#64) off0 cap' ptr' off'
            (data ++ forsSigF seed sk layer tree kp ty kq n ds i (m + 1)) ∗
         ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 (data.length + (m + 1) * (16 + 16 * (n + 1)))) ∗
         memRegion (s.sp + 376#64) 16 ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
         ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
         (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
         At (s.sp + 448#64) layer tree ty kq w2 w3 ∗
         ((s.sp + 64#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 656#64) 28 ∗
       VMo (s.sp + 416#64) off0 cap ptr off data ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 376#64) 16 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kp) ∗
       (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
       At (s.sp + 448#64) layer tree ty kq w2 w3 ∗
       ((s.sp + 64#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ F) post := by
  have hp2 : 2 ≤ 2 ^ (n + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ n + 1 by omega); simpa using this
  intro m
  induction m with
  | zero =>
    intro i s ptr off0 cap off data hv hfit hi hI hpc hrun hal hx19 hx20 hx22 hx23 hx24 hx25 hx26 hnext
    have hL : data.length + (0 + 1) * (16 + 16 * (n + 1)) = data.length + 16 + 16 * (n + 1) := by
      omega
    rw [hL] at hfit hnext
    have hk : i + 0 + 1 < 2 ^ 32 := by
      have := Nat.mul_le_mul_left (i + 0 + 1) hp2; omega
    refine forsBody hdr hmc hth hfn s seed sk hseed hsk layer tree kp ty kq w2 w3 v29 dp ptr off0 cap
      off data ds hv i n (i + 0 + 1) hfit ha32 (by omega) (hds i (by omega))
      (by simpa using hI) hdl hk (by omega) F target post hpc hrun hal hx19 hx20 hx22 hx23 hx24 hx25
      hx26 ?_
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h19 h29 h20 h22 h24 hk'
    rw [if_pos (by omega)] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h19 h29
      (by simpa using h20) h22 h24 hk')
    simp only [forsSigF, getD_eq' ds i (by omega), List.append_nil, List.append_assoc]
  | succ m ih =>
    intro i s ptr off0 cap off data hv hfit hi hI hpc hrun hal hx19 hx20 hx22 hx23 hx24 hx25 hx26 hnext
    have hk : i + (m + 1) + 1 < 2 ^ 32 := by
      have := Nat.mul_le_mul_left (i + (m + 1) + 1) hp2; omega
    have hI1 : (i + 1) * 2 ^ (n + 1) ≤ 2 ^ 32 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hI
    have hI2 : (i + 1 + m + 1) * 2 ^ (n + 1) ≤ 2 ^ 32 := by
      rw [show i + 1 + m + 1 = i + (m + 1) + 1 by omega]; exact hI
    have hM : (m + 1 + 1) * (16 + 16 * (n + 1)) = (16 + 16 * (n + 1)) + (m + 1) * (16 + 16 * (n + 1)) := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hM] at hfit hnext
    generalize (m + 1) * (16 + 16 * (n + 1)) = P at hfit hnext ih
    refine forsBody hdr hmc hth hfn s seed sk hseed hsk layer tree kp ty kq w2 w3 v29 dp ptr off0 cap
      off data ds hv i n (i + (m + 1) + 1) (by omega) ha32 (by omega) (hds i (by omega))
      hI1 hdl hk (by omega) F target post hpc hrun hal hx19 hx20 hx22 hx23 hx24 hx25
      hx26 ?_
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h19 h29 h20 h22 h24 hk'
    rw [if_neg (by omega)] at hpc'
    have hlen : (data ++ skV seed sk layer tree kp (ds[i] + i * 2 ^ (n + 1)) ++
        authPathF seed sk layer tree ty kq i ds[i] 0 (n + 1)).length =
        data.length + 16 + 16 * (n + 1) := by
      simp only [List.length_append, skV_length, authPathF_length]
    rw [← hlen] at hv' h22
    rw [← hlen, ← hsp']
    refine ih (i + 1) s' ptr' off0 cap' off' _ hv' (by rw [hlen]; omega) (by omega) hI2 hpc' hrun'
      hal' h19 h20 h22 (by rw [hk'.1 23#5 (by decide), hx23]) h24
      (by rw [hk'.1 25#5 (by decide), hx25, show i + 1 + m + 1 = i + (m + 1) + 1 by omega])
      (by rw [hk'.1 26#5 (by decide), hx26]) ?_
    intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h19' h29' h20' h22' h24' hk2
    rw [hlen, show data.length + 16 + 16 * (n + 1) + P = data.length + (16 + 16 * (n + 1) + P) by omega]
      at hv2 h22'
    refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 (hsp2.trans hsp') h19' h29'
      (by rw [h20', show i + 1 + m + 1 = i + (m + 1) + 1 by omega]) h22' h24'
      (KeepRegsV.trans hk' hk2))
    rw [hsp', hlen, show data.length + 16 + 16 * (n + 1) + P = data.length + (16 + 16 * (n + 1) + P) by omega]
    simp only [forsSigF, getD_eq' ds i (by omega), List.append_assoc]

end Harness.Shake.Sign16
