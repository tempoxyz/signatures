/-
`slh_sign_internal::<16>`'s inlined `finish` after a WOTS+ hash in the hypertree loop (secret-key
PRF at `0x22a86c`, chain step at `0x22a9b4`): copy the sponge at `sp + 448` to `sp + 656`, pad,
permute; then the NEON extraction of the 16-byte result into the chain value at `sp + 0x190`
(`0x22a8c0`, `0x22aa04`).
-/
import Harness.Shake.Sign16Fin
import Harness.Shake.Fpk16Base
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- Registers the WOTS finish leaves alone. -/
abbrev KW : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- The inlined `finish` at `0x22a9b4`: copy the sponge at `sp + 448` to `sp + 656`, pad, permute. -/
theorem wfinC (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25)
    (pos : BitVec 64) (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a9b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22aa04#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KW s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 856#64) ↦₆₄ pos) ∗ ((s.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 656#64) 208 ∗ ((s.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := sign16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 656#64) (s.sp + 448#64) _ (by omega) _ 0x22a9c4#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf]
  rw [sepConj_assoc]
  wp_sym_steps 3
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 6
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 656#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 656#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 656#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e784 : sf.sp + 784#64 = sf.sp + 656#64 + 128#64 := by bv_omega
  rw [← e784]
  wp_sym_steps 3
  rw [e784, show sf.sp + 656#64 + 128#64 = sf.sp + 656#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 656#64 + 136#64 = sf.sp + 656#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 656#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 656#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 856#64) ↦₆₄ pos) ∗ ((sf.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) 0x22aa04#64
    target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf)
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp only [KW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h
    · exact d19.trans c19
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

set_option maxHeartbeats 16000000 in
/-- The inlined `finish` at `0x22a86c`: copy the sponge at `sp + 448` to `sp + 656`, pad, permute (and the vector length `x27` saved at `sp + 0xa8`). -/
theorem wfinP (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25)
    (pos : BitVec 64) (w : BitVec 64) (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a86c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22a8c0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KW s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 856#64) ↦₆₄ pos) ∗ ((s.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ ((s.sp + 168#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 656#64) 208 ∗ ((s.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ ((s.sp + 168#64) ↦₆₄ w) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := sign16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 656#64) (s.sp + 448#64) _ (by omega) _ 0x22a87c#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf]
  rw [sepConj_assoc]
  wp_sym_steps 3
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 7
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 656#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 656#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 656#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e784 : sf.sp + 784#64 = sf.sp + 656#64 + 128#64 := by bv_omega
  rw [← e784]
  wp_sym_steps 3
  rw [e784, show sf.sp + 656#64 + 128#64 = sf.sp + 656#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 656#64 + 136#64 = sf.sp + 656#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 656#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 656#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 856#64) ↦₆₄ pos) ∗ ((sf.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ ((sf.sp + 168#64) ↦₆₄ sf.readReg64 (.gpr 27#5)) ∗ F) 0x22a8c0#64
    target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, c27]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf)
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf, c27]; ac_rfl
  · simp only [KW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h
    · exact d19.trans c19
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

end Harness.Shake.Sign16
