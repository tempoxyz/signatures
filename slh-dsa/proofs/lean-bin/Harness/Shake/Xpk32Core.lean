/-
`xmss_pk_from_sig::<32>` from the outer loop to the copy out: the 67 chains, the public-key sponge's
`finish`, and the climb (`0x2315c0` to `0x231b50`).
-/
import Harness.Shake.Xpk32Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32 Harness.Shake.WDig
open Harness.Shake.Xmss16 (TreeTyp)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

theorem sqz_length (m : Nat) : ∀ (A : Sponge.Lanes) (k : Nat), (Sponge.sqz A k m).length = m := by
  induction m with
  | zero => intro A k; rfl
  | succ m ih => intro A k; unfold Sponge.sqz; split <;> simp [ih]

theorem finishRef_length (L : Sponge.Lanes) (pos n : Nat) : (Sponge.finishRef L pos n).length = n :=
  sqz_length n _ 0

/-- The root `xmss_pk_from_sig::<32>` returns. -/
abbrev rootP (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) : List (BitVec 8) :=
  (Climb32.climbR seed layer tree 2#32 0#32 sig 2144 0 hp
    (Sponge.finishRef (pkP seed layer tree kp sig ds 67).1 (pkP seed layer tree kp sig ds 67).2 32)
    kp.toNat).1

theorem rootP_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) :
    (rootP seed layer tree kp sig ds hp).length = 32 :=
  Climb32.climbF_length _ _ _ _ _ _ _ _ _ (by simp [finishRef_length])

theorem f1024 (x : BitVec 64) :
    stackFrameAt x 1024 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 ∗
      stackFrameAt (x - 512#64) 512 := by
  rw [show (1024 : Nat) = 512 + 512 from rfl, stackFrameAt_split x 512 512, Wots32.f512, sepConj_assoc]

theorem m368b (x : BitVec 64) :
    memRegion (x + 368#64) 208 = memRegion (x + 368#64) 28 ∗ memRegion (x + 396#64) 180 := by
  rw [show memRegion (x + 368#64) 208 = memRegion (x + 368#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

theorem m576b (x : BitVec 64) :
    memRegion (x + 576#64) 208 = memRegion (x + 576#64) 32 ∗ memRegion (x + 608#64) 176 := by
  rw [show memRegion (x + 576#64) 208 = memRegion (x + 576#64) (32 + 176) from rfl,
    memRegion_split _ 32 176 (by decide), BitVec.add_assoc]; rfl

/-- What the core leaves besides the climb's memory. -/
abbrev RestC (sp sigp dp : BitVec 64) (ds : List Nat) (lim hp siglen : Nat) (F : SepProp) : SepProp :=
  memRegion (sp + 396#64) 180 ∗ memRegion (sp + 608#64) 176 ∗ memRegion (sp + 96#64) 208 ∗
  memRegion (sp + 304#64) 32 ∗ memRegion (sp + 336#64) 28 ∗
  ((sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
  ((sp + 32#64) ↦₆₄ 67#64) ∗ ((sp + 40#64) ↦₆₄ dp) ∗ ((sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
  ((sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ (dp ↦ₛ WDig.enc ds) ∗ F

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
theorem pcore (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp sigp dp : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim hp : Nat)
    (hseed : seed.length = 32) (hds : ds.length = 67)
    (hdig : ∀ (j : Nat) (hj : j < ds.length), ds[j] < 16) (hsig : 2144 + 32 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hlim : 67 ≤ lim) (hlim2 : lim < 2 ^ 32) (hp0 : 0 < hp)
    (hhp : hp < 2 ^ 20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2315c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsP s seedp layer kp) (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 0)
    (hnext : ∀ s' : State, s'.pc = 0x231b50#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig tree (rootP seed layer tree kp sig ds hp)
          (RestC s.sp sigp dp ds lim hp sig.length F)) post) :
    SepWP Harness.Text.textProg target s
      (InvP s.sp seedp sigp dp (BitVec.ofNat 64 sig.length) seed sig ds layer tree kp lim 0
        (((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ TreeTyp ∗
         stackFrameAt (s.sp - 512#64) 512 ∗ F)) post := by
  obtain ⟨hA, hk⟩ := pkP_ok seed layer tree kp sig ds 67
  refine oloop hmc hs32 seedp sigp dp (BitVec.ofNat 64 sig.length) seed sig ds layer tree kp lim
    hseed hds hdig (by omega) hlim hlim2 66 s 0 _ target post (by omega) hpc hrun hal hR h24 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hR1 hv1
  unfold InvP
  rw [Wots32.f512]
  rw [← hsp1]
  refine sepWP_of_pre_eq ?_ (pmid hmc s1 _ hA _ hk sigp hp sig.length hp0 (by omega) (by omega) hsl
    (memRegion (s1.sp + 304#64) 32 ∗ memRegion (s1.sp + 336#64) 28 ∗ memRegion (s1.sp + 368#64) 208 ∗
     ((s1.sp + 64#64) ↦₆₄ tree) ∗ ((s1.sp + 32#64) ↦₆₄ 67#64) ∗
     ((s1.sp + 40#64) ↦₆₄ dp) ∗ ((s1.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
     (seedp ↦ₛ seed) ∗ (dp ↦ₛ WDig.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗
     stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 512 ∗ F)
    target post hpc1 hrun1 hal1 hR1.r27 ?_)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 e19 e20 e25 e28 e29 e24 e23 hk2
  have hfl : (Sponge.finishRef (pkP seed layer tree kp sig ds 67).1
      (pkP seed layer tree kp sig ds 67).2 32).length = 32 := by
    simp [finishRef_length]
  have hRX : RegsX s2 s2.sp seedp layer :=
    { r19 := e19
      r20 := e20
      r21 := by rw [hk2.1 21#5 (by decide), hR1.r21]
      r26 := by rw [hk2.1 26#5 (by decide), hR1.r26]
      r29 := by rw [e29, hsp2] }
  have e22 : s2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 kp.toNat := by
    rw [hk2.1 22#5 (by decide), hR1.r22]; apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨n, rfl⟩ : ∃ n, hp = n + 1 := ⟨hp - 1, by omega⟩
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (xloop hpair seedp sigp seed sig hseed layer tree hsl n s2 0
    _ kp.toNat ((sig.length - 2144) / 32) (RestC s2.sp sigp dp ds lim (n + 1) sig.length F)
    target post (by omega) (by omega) (by omega) hfl kp.isLt hpc2 hrun2 hal2 hRX e22 e23 e24 e25 e28 ?_)
  · simp only [InvX, RestC, Tables, TreeTyp, f1024, m576b, m368b]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 _ hv3
  have hs : s2.sp = s.sp := hsp2.trans hsp1
  have := hnext s3 hpc3 hrun3 hal3 (hsp3.trans hs) (hv3.trans (hk2.2.2.trans hv1))
  rw [← hs] at this
  exact this

end Harness.Shake.Xpk32
