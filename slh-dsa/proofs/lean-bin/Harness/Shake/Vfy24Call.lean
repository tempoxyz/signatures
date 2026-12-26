/-
`slh_verify_with::<Shake, 24>`'s calls of `h_msg::<24>` and `fors_pk_from_sig::<24>`, framed.
-/
import Harness.Shake.HMsg24Ok
import Harness.Shake.Fpk24Ok
import Harness.Shake.Vfy16Call
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Vfy24

arm64_proof_prelude

open Harness.Shake.Vfy16 (pull_pure)

/-- The call to `h_msg::<24>`. -/
theorem call_hmsg (h : subroutine_ok Harness.Text.textProg 0x22dc3c#64 HMsg24.hMsg24Spec)
    (s : State) (vec pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (m off : Nat)
    (hr : r.length = 24) (hseed : seed.length = 24) (hroot : root.length = 24)
    (hmsg : msg.length < 2 ^ 64) (hm : 0 < m) (hoff : off + m ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22dc3c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = vec)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m) (hx2 : s.readReg64 (.gpr 2#5) = pr)
    (hx3 : s.readReg64 (.gpr 3#5) = ps) (hx4 : s.readReg64 (.gpr 4#5) = pk)
    (hx5 : s.readReg64 (.gpr 5#5) = pm) (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((vec ↦₆₄ BitVec.ofNat 64 m) ∗ ((vec + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off)) ∗
         ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x244638#64 + BitVec.ofNat 64 off) ↦ₛ
           Sponge.finishRef (HMsg24.result r seed root msg).1 (HMsg24.result r seed root msg).2 m) ∗
         Harness.Alloc.HeapAt (off + m) ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
         rc ∗ stackFrameAt s.sp 720 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion vec 24 ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
       Harness.Alloc.HeapAt off ∗ rc ∗ stackFrameAt s.sp 720 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (vec, m, pr, ps, pk, pm, r, seed, root, msg, off))
    (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [HMsg24.hMsg24Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hr, hseed, hroot, hmsg, hm, hoff⟩,
      by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [HMsg24.hMsg24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [HMsg24.hMsg24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [HMsg24.hMsg24Spec, sepConj_assoc]

open Harness.Alloc in
/-- The call to `fors_pk_from_sig::<24>`. -/
theorem call_fpk24 (h : subroutine_ok Harness.Text.textProg 0x22e134#64 Fpk24.fpk24Spec)
    (s : State) (out md sigp seedp adrsp : BitVec 64) (bytes sig seed : List (BitVec 8))
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (a K off0 : Nat)
    (ha0 : 0 < a) (ha : a < 24) (hK0 : 0 < K) (hK : K < 2 ^ 20)
    (hheap : off0 + 20 * K + 20 ≤ 0x1000000) (hL : (a * K + 7) / 8 ≤ bytes.length)
    (hbl : bytes.length < 2 ^ 32) (hKa : K * 2 ^ a ≤ 2 ^ 32) (hsig : 24 * (K * (a + 1)) ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hseed : seed.length = 24)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e134#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 K)
    (hx3 : s.readReg64 (.gpr 3#5) = sigp) (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length)
    (hx5 : s.readReg64 (.gpr 5#5) = md) (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 bytes.length)
    (hx7 : s.readReg64 (.gpr 7#5) = seedp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      ∀ off : Nat, off0 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 24 * K + 48 →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Sponge.finishRef (Fpk24.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1
          (Fpk24.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2 24) ∗
         (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s.sp ↦₆₄ adrsp) ∗
         At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off ∗
         stackFrameAt s.sp 1936 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s.sp ↦₆₄ adrsp) ∗
        At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ HeapAt off0 ∗
        stackFrameAt s.sp 1936 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0))
    (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [Fpk24.fpk24Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, ha0, ha, hK0, hK, hheap, hL, hbl, hKa, hsig,
      hsl, hseed⟩, by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [Fpk24.fpk24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Fpk24.fpk24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [Fpk24.fpk24Spec, sepExists_sepConj_left, sepExists_sepConj_right]
    refine SepWP.exists_elim fun off => ?_
    simp only [sepConj_assoc, pull_pure]
    refine SepWP.pure_elim fun ⟨h1, h2, h3⟩ => ?_
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs off h1 h2 h3)
    simp only [At, Tables, HeapAt, sepConj_assoc]

end Harness.Shake.Vfy24
