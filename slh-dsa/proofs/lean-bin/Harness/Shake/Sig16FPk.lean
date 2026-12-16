/-
`slh_sign_internal::<16>`'s call of `fors_pk_from_sig::<16>` on the FORS signature it built
(`0x227f34` to `0x227f68`).
-/
import Harness.Shake.Sig16FOuter
import Harness.Shake.Vfy16Call
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Alloc Harness.Shake.Thash16

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the call keeps. -/
abbrev KP2 : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem fpkcall (hfpk : subroutine_ok Harness.Text.textProg 0x2289d0#64 Fpk16.fpk16Spec)
    (s : State) (dp sigp z0 z24 : BitVec 64) (bytes sig seed : List (BitVec 8))
    (layer : BitVec 32) (tree : BitVec 64) (kp w2 w3 : BitVec 32) (a k off : Nat)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hheap : off + 20 * k + 20 ≤ 0x1000000) (hL : (a * k + 7) / 8 ≤ bytes.length)
    (hbl : bytes.length < 2 ^ 32) (hka : k * 2 ^ a ≤ 2 ^ 32)
    (hsig : 16 * (k * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hseed : seed.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227f34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 sig.length)
    (hx25 : s.readReg64 (.gpr 25#5) = sigp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hnext : ∀ (sf : State) (off' : Nat), off ≤ off' → off' ≤ 0x1000000 →
      off' ≤ off + 24 * k + 48 →
      sf.pc = 0x227f68#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 19#5) = s.sp + 320#64 → KeepRegs KP2 s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 320#64) ↦ₛ Sponge.finishRef
            (Fpk16.rootsSt seed layer tree 3#32 kp sig (Fpk16.digits bytes a k) a k).1
            (Fpk16.rootsSt seed layer tree 3#32 kp sig (Fpk16.digits bytes a k) a k).2 16) ∗
         (dp ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ ((s.sp + 304#64) ↦ₛ seed) ∗
         (s.sp ↦₆₄ (s.sp + 272#64)) ∗ At (s.sp + 272#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (off' - off) ∗
         HeapAt off' ∗ stackFrameAt s.sp 1664 ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ ((s.sp + 24#64) ↦₆₄ sigp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 320#64) 16 ∗ (dp ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗
       ((s.sp + 304#64) ↦ₛ seed) ∗ (s.sp ↦₆₄ z0) ∗ At (s.sp + 272#64) layer tree 3#32 kp w2 w3 ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off ∗ stackFrameAt s.sp 1664 ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗ F) post := by
  have hcode := sig16_hasCode
  wp_sym_steps 13
  refine sepWP_of_pre_eq ?_ (Vfy16.call_fpk16 hfpk _ (s.sp + 320#64) dp sigp (s.sp + 304#64)
    (s.sp + 272#64) bytes sig seed layer tree 3#32 kp w2 w3 a k off ha0 ha hk0 hk hheap hL hbl hka
    hsig hsl hseed
    (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ ((s.sp + 24#64) ↦₆₄ sigp) ∗ F)
    0x227f68#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs off' h1 h2 h3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf off' h1 h2 h3 hpcf hrunf half hspf (by rw [c19])
    ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm]
  · simp only [KP2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [wp_norm, c20, c21, c22, c23, c24, c25, c26, c27, c28]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

end Harness.Shake.Sig16
