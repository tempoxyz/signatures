/-
`slh_sign_internal::<16>`'s WOTS+ hash setup in the hypertree loop: the address at `sp + 0x1a0`
and `start::<16>` into the sponge at `sp + 0x1c0`, for chain `c`'s secret key (`0x22a7cc`,
`WOTS_PRF`) and for hash `j` of chain `c` (`0x22a928`, `WOTS_HASH`).
-/
import Harness.Shake.Sign16Code
import Harness.Shake.Xmss16Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem trunc32_ofNat (n : Nat) : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

/-- What the PRF setup keeps (`x26` becomes the absorb counter, `x29` the tree). -/
abbrev KWP : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x22a7cc`: chain `c`'s index check, the `WOTS_PRF` address of chain `c` of keypair `leaf` in
tree `tree` (from `sp + 0x98`), layer `L`, and `start::<16>`. -/
theorem wpro (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16) (L c leaf : Nat)
    (hc : c < 2 ^ 32) (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a7cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ sf : State, sf.pc = 0x22a820#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 8#5) = BitVec.ofNat 64
        (result seed (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) 0#32).2 →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 0 → sf.readReg64 (.gpr 29#5) = tree →
      KeepRegsV KWP s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 448#64) ↦₆₄*
            (result seed (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) 0#32).1) ∗
         ((s.sp + 648#64) ↦₆₄ BitVec.ofNat 64
            (result seed (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) 0#32).2) ∗
         At (s.sp + 416#64) (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) 0#32 ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 448#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sign16_hasCode
  have hne2 : (BitVec.ofNat 64 c == 0x100000000#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [Xmss16.Cells]
  wp_sym_steps 15
  have e428 : s.sp + 416#64 + 12#64 = s.sp + 416#64 + 8#64 + 4#64 := by bv_omega
  rw [e428, Xmss16.merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 448#64)
    (s.sp + 280#64) (s.sp + 416#64) seed hseed (BitVec.ofNat 32 L) tree 5#32 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 32 c) 0#32 (((s.sp + 152#64) ↦₆₄ tree) ∗ F)
    0x22a808#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, hx23, hx25, hx28, trunc32_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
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
  have e648 : sf.sp + 448#64 + 200#64 = sf.sp + 648#64 := by bv_omega
  rw [e648]
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, cfp]) ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KWP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c27, c28]
    · simp [wp_norm, cv]

/-- What the chain-step setup keeps (`x29` becomes the absorb counter). -/
abbrev KWC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x22a928`: the `WOTS_HASH` address of hash `j` of chain `c`, and `start::<16>`. -/
theorem wcpro (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16) (L c leaf j : Nat)
    (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a928#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hx29 : s.readReg64 (.gpr 29#5) = tree)
    (hnext : ∀ sf : State, sf.pc = 0x22a968#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 8#5) = BitVec.ofNat 64
        (result seed (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c)
          (BitVec.ofNat 32 j)).2 →
      sf.readReg64 (.gpr 29#5) = BitVec.ofNat 64 0 → KeepRegsV KWC s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 448#64) ↦₆₄*
            (result seed (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c)
              (BitVec.ofNat 32 j)).1) ∗
         ((s.sp + 648#64) ↦₆₄ BitVec.ofNat 64
            (result seed (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c)
              (BitVec.ofNat 32 j)).2) ∗
         At (s.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c)
           (BitVec.ofNat 32 j) ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 448#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [Xmss16.Cells]
  wp_sym_steps 10
  have e428 : s.sp + 416#64 + 12#64 = s.sp + 416#64 + 8#64 + 4#64 := by bv_omega
  rw [e428, Xmss16.merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 448#64)
    (s.sp + 280#64) (s.sp + 416#64) seed hseed (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) F
    0x22a950#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, hx23, hx25, hx26, hx28, hx29, trunc32_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd]
    ac_rfl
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
  have e648 : sf.sp + 448#64 + 200#64 = sf.sp + 648#64 := by bv_omega
  rw [e648]
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KWC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28]
    · simp [wp_norm, cv]

end Harness.Shake.Sign16
