/-
`slh_sign_internal::<16>`'s FORS secret key `i` (`0x227cec` to `0x227e88`): the PRF address
(`FORS_PRF`, keypair, `word3 = i·2^a + d`), `start::<16>`, the inlined absorb of `SK.seed`,
`finish`, and the sixteen bytes appended to the signature `Vec<u8>`.
-/
import Harness.Shake.Sig16FLoop
import Harness.Shake.Sig16FFin
import Harness.Shake.Sig16Blk
import Harness.Shake.Xmss16Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sig16

arm64_proof_prelude

theorem w3_eq (i a d : Nat) (ha : a < 32) (hb : i * 2 ^ a + d < 2 ^ 32) :
    BitVec.ofNat 32 d + BitVec.setWidth 32 (BitVec.ofNat 64 i) <<<
      ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&&
        133143986207#64)).toNat % 32) = BitVec.ofNat 32 (i * 2 ^ a + d) := by
  have key : ∀ a, a < 32 → (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 a)) &&& 133143986207#64)).toNat % 32 = a := by decide
  have hsh := key a ha
  have hi : i < 2 ^ 32 := by
    have : i ≤ i * 2 ^ a := Nat.le_mul_of_pos_right i (Nat.two_pow_pos a)
    omega
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt (by omega : i * 2 ^ a < 2 ^ 32)]
  omega

/-- What the FORS secret-key prologue leaves alone. -/
abbrev KS1 : List (BitVec 5) := [20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x227cec`: the `FORS_PRF` address of leaf `i·2^a + d` at `sp + 0x1c0`, `start::<16>` into
the sponge at `sp + 0x1e0`, and the absorb loop's setup. -/
theorem fskpro (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer kp : BitVec 32) (tree dptr : BitVec 64) (i a d : Nat) (ha : a < 32)
    (hb : i * 2 ^ a + d < 2 ^ 32) (hi : i < 2 ^ 28)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227cec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (hnext : ∀ sf : State, sf.pc = 0x227d4c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 8#5) =
        BitVec.ofNat 64 (result seed layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d))).2 →
      sf.readReg64 (.gpr 19#5) = BitVec.ofNat 64 0 →
      sf.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d →
      KeepRegs KS1 s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 480#64) ↦₆₄*
            (result seed layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d))).1) ∗
         ((s.sp + 680#64) ↦₆₄
            BitVec.ofNat 64 (result seed layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d))).2) ∗
         At (s.sp + 448#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d)) ∗
         ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
         ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((s.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 480#64) 208 ∗
       ((s.sp + 448#64) ↦₆₄ o0) ∗ ((s.sp + 456#64) ↦₃₂ o1) ∗ ((s.sp + 460#64) ↦₃₂ o2) ∗
       ((s.sp + 464#64) ↦₃₂ o3) ∗ ((s.sp + 468#64) ↦₃₂ o4) ∗ ((s.sp + 472#64) ↦₃₂ o5) ∗
       ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sig16_hasCode
  rw [← Fpk16.shl2 i (by omega)]
  wp_sym_steps 18
  rw [w3_eq i a d ha hb, Fpk16.shl2 i (by omega)]
  have e460 : s.sp + 460#64 = s.sp + 456#64 + 4#64 := by bv_omega
  have a8 : s.sp + 448#64 + 8#64 = s.sp + 456#64 := by bv_omega
  have a16 : s.sp + 448#64 + 16#64 = s.sp + 464#64 := by bv_omega
  have a20 : s.sp + 448#64 + 20#64 = s.sp + 468#64 := by bv_omega
  have a24 : s.sp + 448#64 + 24#64 = s.sp + 472#64 := by bv_omega
  rw [e460, Xmss16.merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 480#64)
    (s.sp + 304#64) (s.sp + 448#64) seed hseed layer tree 6#32 kp 0#32
    (BitVec.ofNat 32 (i * 2 ^ a + d))
    (((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗ F)
    0x227d34#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, a8, a16, a20, a24]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  have e680 : sf.sp + 480#64 + 200#64 = sf.sp + 680#64 := by bv_omega
  rw [e680]
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, c22, Vfy16.z32 d (by omega)]) ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KS1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c20, c21, c23, c24, c25, c26, c27, c28]
    · simp [wp_norm, cfp]
    · simp [wp_norm, cv]

end Harness.Shake.Sig16
