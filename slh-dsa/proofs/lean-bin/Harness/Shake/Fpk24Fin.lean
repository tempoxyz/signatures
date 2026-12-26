/-
`fors_pk_from_sig::<24>`'s inlined `finish` calls: the climb step's two (`0x22e638` and
`0x22e6e0`: copy the pair sponge at `sp + 392` to `sp + 600`, pad, permute, squeeze 24 bytes
into `sp + 808`) and the final one over the roots sponge (`0x22e7f0`: copy `sp + 104` to
`sp + 600`, pad, permute, squeeze into `sp + 392`, copy the 24 bytes out).
-/
import Harness.Shake.Fpk24Sq
import Harness.Shake.Fpk24Loops
import Harness.Shake.Xpk24Tail
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16

namespace Harness.Shake.Fpk24

arm64_proof_prelude

/-- What the pair finish keeps. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- What the final finish keeps: `x19` becomes the copy's address. -/
abbrev KF : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- The copy at `sp + 600` after the squeeze, as a 208-byte region. -/
theorem area600 (x c0 c1 c2 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 22) :
    ((x + 600#64) ↦₆₄ c0) ∗ ((x + 600#64 + 8#64) ↦₆₄ c1) ∗ ((x + 600#64 + 8#64 + 8#64) ↦₆₄ c2) ∗
      ((x + 600#64 + 8#64 + 8#64 + 8#64) ↦₆₄* t) ∗ ((x + 800#64) ↦₆₄ v) ⊢ memRegion (x + 600#64) 208 := by
  have e : ((x + 600#64) ↦₆₄ c0) ∗ ((x + 600#64 + 8#64) ↦₆₄ c1) ∗ ((x + 600#64 + 8#64 + 8#64) ↦₆₄ c2) ∗
      ((x + 600#64 + 8#64 + 8#64 + 8#64) ↦₆₄* t) ∗ ((x + 800#64) ↦₆₄ v) =
      ((x + 600#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: t) ++ [v])) := by
    rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
      pointsToWords64_cons]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [e]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length, ht])

set_option maxHeartbeats 16000000 in
/-- The climb step's inlined `finish` at `0x22e638`: copy the pair sponge at `sp + 392` to
`sp + 600`, zero the squeeze buffer, pad, permute. -/
theorem pfinA (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e638#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ s' : State, s'.pc = 0x22e690#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 600#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 800#64) ↦₆₄ pos) ∗ ((s.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 808#64) ↦₆₄ 0#64) ∗ ((s.sp + 816#64) ↦₆₄ 0#64) ∗ ((s.sp + 824#64) ↦₆₄ 0#64) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 600#64) 208 ∗ ((s.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 808#64) ↦₆₄ z0) ∗ ((s.sp + 816#64) ↦₆₄ z1) ∗ ((s.sp + 824#64) ↦₆₄ z2) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk24_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 600#64) (s.sp + 392#64) _ (by omega) _ 0x22e648#64 target post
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
  have h28f : sf.readReg64 (.gpr 28#5) = sf.sp + 600#64 := by rw [c28, h28, hspf]
  rw [sepConj_assoc]
  wp_sym_steps 6
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 600#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 600#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 600#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e728 : sf.sp + 728#64 = sf.sp + 600#64 + 128#64 := by bv_omega
  rw [← e728]
  wp_sym_steps 3
  rw [e728, show sf.sp + 600#64 + 128#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 600#64 + 136#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 600#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 600#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 800#64) ↦₆₄ pos) ∗ ((sf.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 808#64) ↦₆₄ 0#64) ∗ ((sf.sp + 816#64) ↦₆₄ 0#64) ∗ ((sf.sp + 824#64) ↦₆₄ 0#64) ∗ F)
    0x22e690#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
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
/-- The climb step's inlined `finish` at `0x22e6e0`: copy the pair sponge at `sp + 392` to
`sp + 600`, zero the squeeze buffer, pad, permute. -/
theorem pfinB (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e6e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ s' : State, s'.pc = 0x22e738#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 600#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 800#64) ↦₆₄ pos) ∗ ((s.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 808#64) ↦₆₄ 0#64) ∗ ((s.sp + 816#64) ↦₆₄ 0#64) ∗ ((s.sp + 824#64) ↦₆₄ 0#64) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 600#64) 208 ∗ ((s.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 808#64) ↦₆₄ z0) ∗ ((s.sp + 816#64) ↦₆₄ z1) ∗ ((s.sp + 824#64) ↦₆₄ z2) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk24_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 600#64) (s.sp + 392#64) _ (by omega) _ 0x22e6f0#64 target post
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
  have h28f : sf.readReg64 (.gpr 28#5) = sf.sp + 600#64 := by rw [c28, h28, hspf]
  rw [sepConj_assoc]
  wp_sym_steps 6
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 600#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 600#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 600#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e728 : sf.sp + 728#64 = sf.sp + 600#64 + 128#64 := by bv_omega
  rw [← e728]
  wp_sym_steps 3
  rw [e728, show sf.sp + 600#64 + 128#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 600#64 + 136#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 600#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 600#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 800#64) ↦₆₄ pos) ∗ ((sf.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 808#64) ↦₆₄ 0#64) ∗ ((sf.sp + 816#64) ↦₆₄ 0#64) ∗ ((sf.sp + 824#64) ↦₆₄ 0#64) ∗ F)
    0x22e738#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22e638` to the climb tail `0x22e33c`: the pair hash's `finish`, its 24 bytes squeezed
into `sp + 808`. -/
theorem pairA (hmc : MemcpyOk) (s : State) (L : Sponge.Lanes)
    (hL : L.length = 25) (k : Nat) (hk : k < 136)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e638#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (hnext : ∀ s' : State, s'.pc = 0x22e33c#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 808#64) ↦ₛ Sponge.finishRef L k 24) ∗ memRegion (s.sp + 392#64) 208 ∗
         memRegion (s.sp + 600#64) 208 ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 808#64) 24 ∗ ((s.sp + 392#64) ↦₆₄* L) ∗
       ((s.sp + 392#64 + 200#64) ↦₆₄ BitVec.ofNat 64 k) ∗ memRegion (s.sp + 600#64) 208 ∗
       rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  refine Xmss24.sepWP_mem24 fun z0 z1 z2 => ?_
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  refine sepWP_of_pre_eq ?_ (pfinA hmc s L hL (BitVec.ofNat 64 k) (by rw [hkk]; exact hk) z0 z1 z2
    F target post hpc hrun hal h28 ?_)
  · rw [← sponge_bytes (s.sp + 392#64) L hL]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  rw [hkk]
  have hA2 : (Ref.keccakF (Sponge.pad L k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hL])
  obtain ⟨l0, l1, l2, t, hlt⟩ : ∃ l0 l1 l2 t, Ref.keccakF (Sponge.pad L k) = l0 :: l1 :: l2 :: t := by
    match Ref.keccakF (Sponge.pad L k), hA2 with
    | l0 :: l1 :: l2 :: t, _ => exact ⟨l0, l1, l2, t, rfl⟩
  have ht22 : t.length = 22 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have h28' : s1.readReg64 (.gpr 28#5) = s.sp + 600#64 := by rw [hk1.1 28#5 (by decide), h28]
  have h21' : s1.readReg64 (.gpr 21#5) = s1.sp + 808#64 := by rw [hk1.1 21#5 (by decide), h21, hsp1]
  refine sepWP_of_pre_eq ?_ (sqa s1 (s.sp + 600#64) l0 l1 l2 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((s.sp + 624#64) ↦₆₄* t) ∗ ((s.sp + 800#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 392#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 h28' h21' ?_)
  · rw [← Xmss24.cells24R, hsp1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s2 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 hpc2 hrun2 hal2 hsp2 hk2
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23
  rw [← Xmss24.cells24R, ← Xpk24.words3R (s1.sp + 808#64)]
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  rw [hsp1]
  have hu : (unpackL (L ++ [BitVec.ofNat 64 k])).length = 208 := by simp [unpackL_length, hL]
  refine SepWP.weaken_pre ?_ (hnext s2 hpc2 hrun2 hal2 hs2 (hk1.toV.trans hk2))
  rw [Xpk24.fin24_bytes L k l0 l1 l2 t hlt]
  refine Entails.trans (Entails.of_eq (?_ :
    _ = (((s.sp + 600#64) ↦₆₄ l0) ∗ ((s.sp + 600#64 + 8#64) ↦₆₄ l1) ∗
      ((s.sp + 600#64 + 8#64 + 8#64) ↦₆₄ l2) ∗ ((s.sp + 600#64 + 8#64 + 8#64 + 8#64) ↦₆₄* t) ∗
      ((s.sp + 800#64) ↦₆₄ BitVec.ofNat 64 k)) ∗
      ((s.sp + 392#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗
      (((s.sp + 808#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2)) ∗
        rc ∗ stackFrameAt s.sp 176 ∗ F)))
    (Entails.trans (sepConj_mono_left (area600 s.sp l0 l1 l2 _ t ht22))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hu))) (Entails.of_eq ?_)))
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · ac_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22e6e0` to the climb tail `0x22e33c`: the pair hash's `finish`, its 24 bytes squeezed
into `sp + 808`. -/
theorem pairB (hmc : MemcpyOk) (s : State) (L : Sponge.Lanes)
    (hL : L.length = 25) (k : Nat) (hk : k < 136)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e6e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (hnext : ∀ s' : State, s'.pc = 0x22e33c#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 808#64) ↦ₛ Sponge.finishRef L k 24) ∗ memRegion (s.sp + 392#64) 208 ∗
         memRegion (s.sp + 600#64) 208 ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 808#64) 24 ∗ ((s.sp + 392#64) ↦₆₄* L) ∗
       ((s.sp + 392#64 + 200#64) ↦₆₄ BitVec.ofNat 64 k) ∗ memRegion (s.sp + 600#64) 208 ∗
       rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  refine Xmss24.sepWP_mem24 fun z0 z1 z2 => ?_
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  refine sepWP_of_pre_eq ?_ (pfinB hmc s L hL (BitVec.ofNat 64 k) (by rw [hkk]; exact hk) z0 z1 z2
    F target post hpc hrun hal h28 ?_)
  · rw [← sponge_bytes (s.sp + 392#64) L hL]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  rw [hkk]
  have hA2 : (Ref.keccakF (Sponge.pad L k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hL])
  obtain ⟨l0, l1, l2, t, hlt⟩ : ∃ l0 l1 l2 t, Ref.keccakF (Sponge.pad L k) = l0 :: l1 :: l2 :: t := by
    match Ref.keccakF (Sponge.pad L k), hA2 with
    | l0 :: l1 :: l2 :: t, _ => exact ⟨l0, l1, l2, t, rfl⟩
  have ht22 : t.length = 22 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have h28' : s1.readReg64 (.gpr 28#5) = s.sp + 600#64 := by rw [hk1.1 28#5 (by decide), h28]
  have h21' : s1.readReg64 (.gpr 21#5) = s1.sp + 808#64 := by rw [hk1.1 21#5 (by decide), h21, hsp1]
  refine sepWP_of_pre_eq ?_ (sqb s1 (s.sp + 600#64) l0 l1 l2 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((s.sp + 624#64) ↦₆₄* t) ∗ ((s.sp + 800#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 392#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 h28' h21' ?_)
  · rw [← Xmss24.cells24R, hsp1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s2 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 hpc2 hrun2 hal2 hsp2 hk2
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23
  rw [← Xmss24.cells24R, ← Xpk24.words3R (s1.sp + 808#64)]
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  rw [hsp1]
  have hu : (unpackL (L ++ [BitVec.ofNat 64 k])).length = 208 := by simp [unpackL_length, hL]
  refine SepWP.weaken_pre ?_ (hnext s2 hpc2 hrun2 hal2 hs2 (hk1.toV.trans hk2))
  rw [Xpk24.fin24_bytes L k l0 l1 l2 t hlt]
  refine Entails.trans (Entails.of_eq (?_ :
    _ = (((s.sp + 600#64) ↦₆₄ l0) ∗ ((s.sp + 600#64 + 8#64) ↦₆₄ l1) ∗
      ((s.sp + 600#64 + 8#64 + 8#64) ↦₆₄ l2) ∗ ((s.sp + 600#64 + 8#64 + 8#64 + 8#64) ↦₆₄* t) ∗
      ((s.sp + 800#64) ↦₆₄ BitVec.ofNat 64 k)) ∗
      ((s.sp + 392#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗
      (((s.sp + 808#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2)) ∗
        rc ∗ stackFrameAt s.sp 176 ∗ F)))
    (Entails.trans (sepConj_mono_left (area600 s.sp l0 l1 l2 _ t ht22))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hu))) (Entails.of_eq ?_)))
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · ac_rfl

set_option maxHeartbeats 16000000 in
/-- The final inlined `finish` at `0x22e7f0`: copy the roots sponge at `sp + 104` to `sp + 600`,
zero the squeeze buffer at `sp + 392`, pad, permute. -/
theorem ffinF (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e7f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22e848#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 600#64 → KeepRegs KF s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 600#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 800#64) ↦₆₄ pos) ∗ ((s.sp + 104#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 392#64) ↦₆₄ 0#64) ∗ ((s.sp + 400#64) ↦₆₄ 0#64) ∗ ((s.sp + 408#64) ↦₆₄ 0#64) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 600#64) 208 ∗ ((s.sp + 104#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 392#64) ↦₆₄ z0) ∗ ((s.sp + 400#64) ↦₆₄ z1) ∗ ((s.sp + 408#64) ↦₆₄ z2) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk24_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 600#64) (s.sp + 104#64) _ (by omega) _ 0x22e804#64 target post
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
  have h19 : sf.readReg64 (.gpr 19#5) = sf.sp + 600#64 := by rw [c19, hspf]
  rw [sepConj_assoc]
  wp_sym_steps 5
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 600#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 600#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 600#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e728 : sf.sp + 728#64 = sf.sp + 600#64 + 128#64 := by bv_omega
  rw [← e728]
  wp_sym_steps 3
  rw [e728, show sf.sp + 600#64 + 128#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 600#64 + 136#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 600#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 600#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 800#64) ↦₆₄ pos) ∗ ((sf.sp + 104#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 392#64) ↦₆₄ 0#64) ∗ ((sf.sp + 400#64) ↦₆₄ 0#64) ∗ ((sf.sp + 408#64) ↦₆₄ 0#64) ∗ F)
    0x22e848#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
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

/-- What the end of the function keeps. -/
abbrev KO : List (BitVec 5) := [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22e7f0` to the epilogue: the final `finish`, its 24 bytes squeezed into `sp + 392` and
copied to `out`. -/
theorem fin_out (hmc : MemcpyOk) (s : State) (out : BitVec 64) (L : Sponge.Lanes)
    (hL : L.length = 25) (k : Nat) (hk : k < 136)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e7f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22e8b0#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → KeepRegs KO s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ Sponge.finishRef L k 24) ∗ memRegion (s.sp + 392#64) 24 ∗
         memRegion (s.sp + 104#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗
         ((s.sp + 8#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 392#64) 24 ∗ memRegion out 24 ∗ ((s.sp + 104#64) ↦₆₄* L) ∗
       ((s.sp + 104#64 + 200#64) ↦₆₄ BitVec.ofNat 64 k) ∗ memRegion (s.sp + 600#64) 208 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  refine Xmss24.sepWP_mem24 fun z0 z1 z2 => ?_
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  refine sepWP_of_pre_eq ?_ (ffinF hmc s L hL (BitVec.ofNat 64 k) (by rw [hkk]; exact hk) z0 z1 z2
    (memRegion out 24 ∗ ((s.sp + 8#64) ↦₆₄ out) ∗ F) target post hpc hrun hal ?_)
  · rw [← sponge_bytes (s.sp + 104#64) L hL]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h19 hk1
  rw [hkk]
  have hA2 : (Ref.keccakF (Sponge.pad L k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hL])
  obtain ⟨l0, l1, l2, t, hlt⟩ : ∃ l0 l1 l2 t, Ref.keccakF (Sponge.pad L k) = l0 :: l1 :: l2 :: t := by
    match Ref.keccakF (Sponge.pad L k), hA2 with
    | l0 :: l1 :: l2 :: t, _ => exact ⟨l0, l1, l2, t, rfl⟩
  have ht22 : t.length = 22 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  refine sepWP_of_pre_eq ?_ (sqf s1 (s.sp + 600#64) l0 l1 l2 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((s.sp + 624#64) ↦₆₄* t) ∗ ((s.sp + 800#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 104#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ memRegion out 24 ∗
      ((s.sp + 8#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 h19 ?_)
  · rw [← Xmss24.cells24R, hsp1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s2 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 hpc2 hrun2 hal2 hsp2 hk2
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23
  rw [← Xmss24.cells24R, ← Xpk24.words3R (s1.sp + 392#64)]
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  rw [hsp1, ← hs2]
  have hb : (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2).length = 24 := by simp [unpack64]
  rw [show memRegion out 24 = memRegion out (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2).length by
    rw [hb]]
  have hcode := fpk24_hasCode
  refine sepWP_of_pre_eq (P' := memRegion out (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2).length ∗
      ((s2.sp + 392#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2)) ∗
      (((s2.sp + 8#64) ↦₆₄ out) ∗ ((s2.sp + 600#64) ↦₆₄ l0) ∗ ((s2.sp + 600#64 + 8#64) ↦₆₄ l1) ∗
        ((s2.sp + 600#64 + 16#64) ↦₆₄ l2) ∗ ((s2.sp + 624#64) ↦₆₄* t) ∗
        ((s2.sp + 800#64) ↦₆₄ BitVec.ofNat 64 k) ∗
        ((s2.sp + 104#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ rc ∗
        stackFrameAt s2.sp 176 ∗ F)) ?_ ?_
  · ac_rfl
  wp_sym_steps 4
  refine call_memcpy hmc _ out (s2.sp + 392#64) _ (by rw [hb]; omega) _ 0x22e8b0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hs2]
  · simp [wp_norm, hb]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hu : (unpackL (L ++ [BitVec.ofNat 64 k])).length = 208 := by simp [unpackL_length, hL]
  refine SepWP.weaken_pre ?_ (hnext sf hpcf hrunf half (hspf.trans hs2) ⟨fun r hr => ?_, ?_, ?_⟩)
  · rw [Xpk24.fin24_bytes L k l0 l1 l2 t hlt, ← hs2]
    refine Entails.trans (Entails.of_eq (?_ :
      _ = (((s2.sp + 600#64) ↦₆₄ l0) ∗ ((s2.sp + 600#64 + 8#64) ↦₆₄ l1) ∗
        ((s2.sp + 600#64 + 8#64 + 8#64) ↦₆₄ l2) ∗ ((s2.sp + 600#64 + 8#64 + 8#64 + 8#64) ↦₆₄* t) ∗
        ((s2.sp + 800#64) ↦₆₄ BitVec.ofNat 64 k)) ∗
        ((s2.sp + 104#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗
        ((s2.sp + 392#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2)) ∗
        ((out ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2)) ∗ ((s2.sp + 8#64) ↦₆₄ out) ∗
          rc ∗ stackFrameAt s2.sp 176 ∗ F)))
      (Entails.trans (sepConj_mono_left (area600 s2.sp l0 l1 l2 _ t ht22))
        (Entails.trans (sepConj_mono_right (sepConj_mono_left
          (pointsToBytes_entails_memRegion_of_length hu)))
          (Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (pointsToBytes_entails_memRegion_of_length hb)))) (Entails.of_eq ?_))))
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ac_rfl
    · ac_rfl
  · simp only [KO, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h
    · rw [c22, hk2.1 _ (by decide), hk1.1 _ (by decide)]
    · rw [c23, hk2.1 _ (by decide), hk1.1 _ (by decide)]
    · rw [c24, hk2.1 _ (by decide), hk1.1 _ (by decide)]
    · rw [c25, hk2.1 _ (by decide), hk1.1 _ (by decide)]
    · rw [c26, hk2.1 _ (by decide), hk1.1 _ (by decide)]
    · rw [c27, hk2.1 _ (by decide), hk1.1 _ (by decide)]
    · rw [c28, hk2.1 _ (by decide), hk1.1 _ (by decide)]
  · rw [cfp, hk2.2.1, hk1.2.1]
  · rw [cv, hk2.2.2, hk1.2.2]

end Harness.Shake.Fpk24

