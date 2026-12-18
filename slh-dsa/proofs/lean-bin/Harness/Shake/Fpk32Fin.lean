/-
`fors_pk_from_sig::<32>`'s three inlined `finish` calls: the even and odd pair hashes'
(`0x230f4c`, `0x230ff0`: copy the pair sponge at `sp + 0x1a0` to `sp + 0x270`, zero the
squeeze buffer at `sp + 0x340`, pad, permute) and the final one over the roots sponge
(`0x2310fc`: copy `sp + 0x70`, zero `sp + 0x1a0`, pad, permute).
-/
import Harness.Shake.Fpk32Sq
import Harness.Shake.Fpk16Fin
import Harness.Shake.Wots32Chain
import Harness.Shake.Thash32Ok
import Harness.Shake.Thash24Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs

namespace Harness.Shake.Fpk32

arm64_proof_prelude

/-- What the pair finishes keep. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- What the final finish keeps: `x19` becomes the copy's address. -/
abbrev KFF : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- The even pair hash's `finish` (`0x230f4c`). -/
theorem ffinE (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 : BitVec 128) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230f4c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28i : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ s' : State, s'.pc = 0x230fa0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 824#64) ↦₆₄ pos) ∗ ((s.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 832#64) ↦₆₄ 0#64) ∗ ((s.sp + 840#64) ↦₆₄ 0#64) ∗ ((s.sp + 848#64) ↦₆₄ 0#64) ∗
         ((s.sp + 856#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 832#64) ↦₁₂₈ z0) ∗ ((s.sp + 848#64) ↦₁₂₈ z1) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 624#64) (s.sp + 416#64) _ (by omega) _ 0x230f5c#64 target post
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
  rw [← Start16.sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf]
  have h28 : sf.readReg64 (.gpr 28#5) = sf.sp + 624#64 := by rw [c28, hspf, h28i]
  rw [sepConj_assoc]
  wp_sym_steps 4
  wp_sym_step
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  try rw [← hspf]
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 624#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 4
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 624#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 624#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e752 : sf.sp + 752#64 = sf.sp + 624#64 + 128#64 := by bv_omega
  rw [← e752]
  wp_sym_steps 3
  rw [e752]
  rw [show sf.sp + 624#64 + 128#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 624#64 + 136#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 624#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 624#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 824#64) ↦₆₄ pos) ∗ ((sf.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 832#64) ↦₆₄ 0#64) ∗ ((sf.sp + 840#64) ↦₆₄ 0#64) ∗ ((sf.sp + 848#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 856#64) ↦₆₄ 0#64) ∗ F)
    0x230fa0#64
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
  · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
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
/-- The odd pair hash's `finish` (`0x230ff0`). -/
theorem ffinO (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 : BitVec 128) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230ff0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28i : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ s' : State, s'.pc = 0x231044#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 824#64) ↦₆₄ pos) ∗ ((s.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 832#64) ↦₆₄ 0#64) ∗ ((s.sp + 840#64) ↦₆₄ 0#64) ∗ ((s.sp + 848#64) ↦₆₄ 0#64) ∗
         ((s.sp + 856#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 832#64) ↦₁₂₈ z0) ∗ ((s.sp + 848#64) ↦₁₂₈ z1) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 624#64) (s.sp + 416#64) _ (by omega) _ 0x231000#64 target post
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
  rw [← Start16.sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf]
  have h28 : sf.readReg64 (.gpr 28#5) = sf.sp + 624#64 := by rw [c28, hspf, h28i]
  rw [sepConj_assoc]
  wp_sym_steps 4
  wp_sym_step
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  try rw [← hspf]
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 624#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 4
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 624#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 624#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e752 : sf.sp + 752#64 = sf.sp + 624#64 + 128#64 := by bv_omega
  rw [← e752]
  wp_sym_steps 3
  rw [e752]
  rw [show sf.sp + 624#64 + 128#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 624#64 + 136#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 624#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 624#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 824#64) ↦₆₄ pos) ∗ ((sf.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 832#64) ↦₆₄ 0#64) ∗ ((sf.sp + 840#64) ↦₆₄ 0#64) ∗ ((sf.sp + 848#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 856#64) ↦₆₄ 0#64) ∗ F)
    0x231044#64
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
  · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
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
/-- The final `finish` over the roots sponge (`0x2310fc`). -/
theorem ffinF (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 : BitVec 128) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2310fc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    
    (hnext : ∀ s' : State, s'.pc = 0x231154#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 624#64 → KeepRegs KFF s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 824#64) ↦₆₄ pos) ∗ ((s.sp + 112#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 416#64) ↦₆₄ 0#64) ∗ ((s.sp + 424#64) ↦₆₄ 0#64) ∗ ((s.sp + 432#64) ↦₆₄ 0#64) ∗
         ((s.sp + 440#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 112#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 416#64) ↦₁₂₈ z0) ∗ ((s.sp + 432#64) ↦₁₂₈ z1) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 624#64) (s.sp + 112#64) _ (by omega) _ 0x231110#64 target post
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
  rw [← Start16.sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf]
  have h19 : sf.readReg64 (.gpr 19#5) = sf.sp + 624#64 := by rw [c19, hspf]
  rw [sepConj_assoc]
  wp_sym_steps 4
  wp_sym_step
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  try rw [← hspf]
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 624#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 4
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 624#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 624#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e752 : sf.sp + 752#64 = sf.sp + 624#64 + 128#64 := by bv_omega
  rw [← e752]
  wp_sym_steps 3
  rw [e752]
  rw [show sf.sp + 624#64 + 128#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 624#64 + 136#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 624#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 624#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 824#64) ↦₆₄ pos) ∗ ((sf.sp + 112#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 416#64) ↦₆₄ 0#64) ∗ ((sf.sp + 424#64) ↦₆₄ 0#64) ∗ ((sf.sp + 432#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 440#64) ↦₆₄ 0#64) ∗ F)
    0x231154#64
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
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf) (by rw [d19, h19, hspf]) 
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp only [KFF, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

end Harness.Shake.Fpk32
