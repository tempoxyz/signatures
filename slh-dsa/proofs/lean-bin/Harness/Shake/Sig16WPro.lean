/-
`slh_sign_internal::<16>`'s WOTS+ hash setup: the address at `sp + 0x1c0` and `start::<16>` into
the sponge at `sp + 0x1e0`, for chain `c`'s secret key (`0x2281a4`, `WOTS_PRF`) and for hash `j`
of chain `c` (`0x2282f0`, `WOTS_HASH`).
-/
import Harness.Shake.Sig16FSk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- The address cells at `sp + 0x1c0`, as the stores leave them. -/
abbrev AdrsCells (sp : BitVec 64) (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) : SepProp :=
  ((sp + 448#64) ↦₆₄ o0) ∗ ((sp + 456#64) ↦₃₂ o1) ∗ ((sp + 460#64) ↦₃₂ o2) ∗
  ((sp + 464#64) ↦₃₂ o3) ∗ ((sp + 468#64) ↦₃₂ o4) ∗ ((sp + 472#64) ↦₃₂ o5)

theorem trunc32_ofNat (n : Nat) : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

/-- What the PRF setup keeps. -/
abbrev KWP : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x2281a4`: the `WOTS_PRF` address of chain `c` of keypair `kp` in tree `tree`, layer `L`, and
`start::<16>`. -/
theorem wpro (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16) (L c : Nat)
    (kp : BitVec 32) (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2281a4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 L)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ sf : State, sf.pc = 0x2281f0#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 8#5) = BitVec.ofNat 64
        (result seed (BitVec.ofNat 32 L) tree 5#32 kp (BitVec.ofNat 32 c) 0#32).2 →
      sf.readReg64 (.gpr 19#5) = BitVec.ofNat 64 0 → KeepRegs KWP s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 480#64) ↦₆₄* (result seed (BitVec.ofNat 32 L) tree 5#32 kp (BitVec.ofNat 32 c) 0#32).1) ∗
         ((s.sp + 680#64) ↦₆₄
            BitVec.ofNat 64 (result seed (BitVec.ofNat 32 L) tree 5#32 kp (BitVec.ofNat 32 c) 0#32).2) ∗
         At (s.sp + 448#64) (BitVec.ofNat 32 L) tree 5#32 kp (BitVec.ofNat 32 c) 0#32 ∗
         ((s.sp + 180#64) ↦₃₂ kp) ∗ ((s.sp + 184#64) ↦₆₄ tree) ∗
         ((s.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 480#64) 208 ∗ AdrsCells s.sp o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 180#64) ↦₃₂ kp) ∗ ((s.sp + 184#64) ↦₆₄ tree) ∗
       ((s.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sig16_hasCode
  simp only [AdrsCells]
  wp_sym_steps 13
  have e460 : s.sp + 460#64 = s.sp + 456#64 + 4#64 := by bv_omega
  have a8 : s.sp + 448#64 + 8#64 = s.sp + 456#64 := by bv_omega
  have a16 : s.sp + 448#64 + 16#64 = s.sp + 464#64 := by bv_omega
  have a20 : s.sp + 448#64 + 20#64 = s.sp + 468#64 := by bv_omega
  have a24 : s.sp + 448#64 + 24#64 = s.sp + 472#64 := by bv_omega
  rw [e460, Xmss16.merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 480#64)
    (s.sp + 304#64) (s.sp + 448#64) seed hseed (BitVec.ofNat 32 L) tree 5#32 kp
    (BitVec.ofNat 32 c) 0#32
    (((s.sp + 180#64) ↦₃₂ kp) ∗ ((s.sp + 184#64) ↦₆₄ tree) ∗ F)
    0x2281d8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, a8, a16, a20, a24, trunc32_ofNat]; ac_rfl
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
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KWP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c20, c21, c22, c23, c24, c25, c26, c27, c28]
    · simp [wp_norm, cfp]
    · simp [wp_norm, cv]

/-- What the chain-step setup keeps. -/
abbrev KWC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x2282f0`: the `WOTS_HASH` address of hash `j` of chain `c`, and `start::<16>`. -/
theorem wcpro (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16) (L c j : Nat)
    (kp : BitVec 32) (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2282f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 j)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 L)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ sf : State, sf.pc = 0x228338#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 8#5) = BitVec.ofNat 64
        (result seed (BitVec.ofNat 32 L) tree 0#32 kp (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).2 →
      sf.readReg64 (.gpr 25#5) = BitVec.ofNat 64 0 → KeepRegs KWC s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 480#64) ↦₆₄*
            (result seed (BitVec.ofNat 32 L) tree 0#32 kp (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).1) ∗
         ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64
            (result seed (BitVec.ofNat 32 L) tree 0#32 kp (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).2) ∗
         At (s.sp + 448#64) (BitVec.ofNat 32 L) tree 0#32 kp (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) ∗
         ((s.sp + 180#64) ↦₃₂ kp) ∗ ((s.sp + 184#64) ↦₆₄ tree) ∗
         ((s.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 480#64) 208 ∗ AdrsCells s.sp o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 180#64) ↦₃₂ kp) ∗ ((s.sp + 184#64) ↦₆₄ tree) ∗
       ((s.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sig16_hasCode
  simp only [AdrsCells]
  wp_sym_steps 12
  have e460 : s.sp + 460#64 = s.sp + 456#64 + 4#64 := by bv_omega
  have a8 : s.sp + 448#64 + 8#64 = s.sp + 456#64 := by bv_omega
  have a16 : s.sp + 448#64 + 16#64 = s.sp + 464#64 := by bv_omega
  have a20 : s.sp + 448#64 + 20#64 = s.sp + 468#64 := by bv_omega
  have a24 : s.sp + 448#64 + 24#64 = s.sp + 472#64 := by bv_omega
  rw [e460, Xmss16.merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 480#64)
    (s.sp + 304#64) (s.sp + 448#64) seed hseed (BitVec.ofNat 32 L) tree 0#32 kp
    (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)
    (((s.sp + 180#64) ↦₃₂ kp) ∗ ((s.sp + 184#64) ↦₆₄ tree) ∗ F)
    0x228320#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, a8, a16, a20, a24, trunc32_ofNat]; ac_rfl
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
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KWC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c19, c20, c21, c22, c23, c24, c26, c27, c28]
    · simp [wp_norm, cfp]
    · simp [wp_norm, cv]

end Harness.Shake.Sig16
