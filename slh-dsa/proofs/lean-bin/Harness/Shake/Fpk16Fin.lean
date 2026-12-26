/-
`fors_pk_from_sig::<16>`'s two inlined `finish` calls: the climb step's (`0x22bd10`: copy the
pair sponge at `sp + 0x1d0` to `sp + 0x2a0`, pad, permute) and the final one over the roots
sponge (`0x22be2c`: copy `sp + 0xc0` to `sp + 0x2a0`, pad, permute, and the 16 output bytes).
-/
import Harness.Shake.Fpk16Out
import Harness.Shake.Xmss16Leaf
import Harness.Shake.Climb16
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- What the pair finish keeps. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- What the final finish keeps: `x19` becomes the copy's address. -/
abbrev KF : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- The climb step's inlined `finish`: copy the sponge at `sp + 464` to `sp + 672`, pad,
permute. -/
theorem ffin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22bd10#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22bd60#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 672#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 872#64) ↦₆₄ pos) ∗ ((s.sp + 464#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 672#64) 208 ∗ ((s.sp + 464#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 672#64) (s.sp + 464#64) _ (by omega) _ 0x22bd20#64 target post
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
  rw [pointsToWords64_focus_idx (sf.sp + 672#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 672#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 672#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e800 : sf.sp + 800#64 = sf.sp + 672#64 + 128#64 := by bv_omega
  rw [← e800]
  wp_sym_steps 3
  rw [e800, show sf.sp + 672#64 + 128#64 = sf.sp + 672#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 672#64 + 136#64 = sf.sp + 672#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 672#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 672#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 872#64) ↦₆₄ pos) ∗ ((sf.sp + 464#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) 0x22bd60#64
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
/-- The final inlined `finish`: copy the roots sponge at `sp + 192` to `sp + 672`, pad,
permute. -/
theorem ffin16 (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22be2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22be7c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KF s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 672#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 872#64) ↦₆₄ pos) ∗ ((s.sp + 192#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 672#64) 208 ∗ ((s.sp + 192#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 672#64) (s.sp + 192#64) _ (by omega) _ 0x22be40#64 target post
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
  have h19 : sf.readReg64 (.gpr 19#5) = sf.sp + 672#64 := by rw [c19, hspf]
  rw [sepConj_assoc]
  wp_sym_steps 3
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 672#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 672#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 672#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e800 : sf.sp + 800#64 = sf.sp + 672#64 + 128#64 := by bv_omega
  rw [← e800]
  wp_sym_steps 3
  rw [e800, show sf.sp + 672#64 + 128#64 = sf.sp + 672#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 672#64 + 136#64 = sf.sp + 672#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 672#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 672#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 872#64) ↦₆₄ pos) ∗ ((sf.sp + 192#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) 0x22be7c#64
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
  · simp only [KF, List.mem_cons, List.not_mem_nil, or_false] at hr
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

/-- The copy at `sp + 672` after the squeeze, as a 208-byte region. -/
theorem area672 (x c0 c1 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 23) :
    ((x + 672#64) ↦₆₄ c0) ∗ ((x + 672#64 + 8#64) ↦₆₄ c1) ∗ ((x + 672#64 + 8#64 + 8#64) ↦₆₄* t) ∗
      ((x + 872#64) ↦₆₄ v) ⊢ memRegion (x + 672#64) 208 := by
  have e : ((x + 672#64) ↦₆₄ c0) ∗ ((x + 672#64 + 8#64) ↦₆₄ c1) ∗ ((x + 672#64 + 8#64 + 8#64) ↦₆₄* t) ∗
      ((x + 872#64) ↦₆₄ v) = ((x + 672#64) ↦ₛ unpackL ((c0 :: c1 :: t) ++ [v])) := by
    rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [e]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length, ht])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22be2c` to the epilogue: `finish` and the sixteen output bytes. -/
theorem fin_out (hmc : MemcpyOk) (s : State) (out z0 z1 : BitVec 64) (L : Sponge.Lanes)
    (hL : L.length = 25) (k : Nat) (hk : k < 136)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22be2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ (s' : State) (z0' z1' : BitVec 64), s'.pc = 0x22bf78#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → KeepRegs KF s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ Sponge.finishRef L k 16) ∗ memRegion (s.sp + 192#64) 208 ∗
         memRegion (s.sp + 672#64) 208 ∗ Thash16.Tables2 ∗ ((s.sp + 176#64) ↦₆₄ z0') ∗
         ((s.sp + 184#64) ↦₆₄ z1') ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ ((s.sp + 192#64) ↦₆₄* L) ∗ ((s.sp + 192#64 + 200#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 672#64) 208 ∗ Thash16.Tables2 ∗ ((s.sp + 176#64) ↦₆₄ z0) ∗
       ((s.sp + 184#64) ↦₆₄ z1) ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  refine Xmss16.sepWP_bytes16 fun e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 => ?_
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  refine sepWP_of_pre_eq ?_ (ffin16 hmc s L hL (BitVec.ofNat 64 k) (by rw [hkk]; exact hk)
    ((out ↦ₛ [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]) ∗
      Thash16.Tables2 ∗ ((s.sp + 176#64) ↦₆₄ z0) ∗ ((s.sp + 184#64) ↦₆₄ z1) ∗
      ((s.sp + 16#64) ↦₆₄ out) ∗ F)
    target post hpc hrun hal ?_)
  · rw [← sponge_bytes (s.sp + 192#64) L hL]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  rw [hkk]
  have hA2 : (Ref.keccakF (Sponge.pad L k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hL])
  obtain ⟨c0, c1, t, hlt⟩ : ∃ c0 c1 t, Ref.keccakF (Sponge.pad L k) = c0 :: c1 :: t := by
    match Ref.keccakF (Sponge.pad L k), hA2 with
    | c0 :: c1 :: t, _ => exact ⟨c0, c1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepWP_of_pre_eq ?_ (out_raw s1 out c0 c1 z0 z1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
    e13 e14 e15
    (((s.sp + 688#64) ↦₆₄* t) ∗ ((s.sp + 872#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 192#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 ?_)
  · rw [hsp1]; simp only [Thash16.Tables2]; ac_rfl
  intro s2 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 z0' z1' h0 h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13 h14 h15 hpc2 hrun2 hal2 hsp2 hk2
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  have hu : (unpackL (L ++ [BitVec.ofNat 64 k])).length = 208 := by simp [unpackL_length, hL]
  refine SepWP.weaken_pre ?_ (hnext s2 z0' z1' hpc2 hrun2 hal2 hs2
    (hk1.trans (KeepRegs.mono (by decide) hk2)))
  rw [Climb16.fin16_bytes L k c0 c1 t hlt, hsp1]
  refine Entails.trans (Entails.of_eq (?_ :
    _ = (((s.sp + 672#64) ↦₆₄ c0) ∗ ((s.sp + 672#64 + 8#64) ↦₆₄ c1) ∗
      ((s.sp + 672#64 + 8#64 + 8#64) ↦₆₄* t) ∗ ((s.sp + 872#64) ↦₆₄ BitVec.ofNat 64 k)) ∗
      ((s.sp + 192#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗
      ((out ↦ₛ (unpack64 c0 ++ unpack64 c1)) ∗ Thash16.Tables2 ∗ ((s.sp + 176#64) ↦₆₄ z0') ∗
        ((s.sp + 184#64) ↦₆₄ z1') ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)))
    (Entails.trans (sepConj_mono_left (area672 s.sp c0 c1 _ t ht23))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hu))) (Entails.of_eq ?_)))
  · simp only [unpack64, List.cons_append, List.nil_append, pointsToBytes_cons, pointsToBytes_nil,
      sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · ac_rfl

end Harness.Shake.Fpk16
