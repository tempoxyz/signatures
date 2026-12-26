/-
`xmss_pk_from_sig::<24>`'s chain step (`0x22f104` round to `0x22f104` or out at `0x22f068`): the
address of hash `j` of chain `c` (the tree from `sp + 72`), `start::<24>`, the inlined absorb of the
chain value at `sp + 312`, the inlined `finish` (copy to `sp + 600`, zero the buffer at `sp + 808`,
pad, permute, squeeze 24 bytes) and the copy back into the chain value. The same code as
`xmss_node::<24>`'s chain step (`Xmss24Chain`) without the register rotation.
-/
import Harness.Shake.Xpk24Loops
import Harness.Shake.Xpk24Sq
import Harness.Shake.Xmss24Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk24

arm64_proof_prelude

/-- The sponge at `sp + 600` after the squeeze, as its 208 bytes. -/
theorem sponge568 (x c0 c1 c2 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 22) :
    ((x + 568#64) ↦₆₄ c0) ∗ ((x + 576#64) ↦₆₄ c1) ∗ ((x + 584#64) ↦₆₄ c2) ∗
      ((x + 592#64) ↦₆₄* t) ∗ ((x + 768#64) ↦₆₄ v) =
    ((x + 568#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: t) ++ [v])) := by
  rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- What `start` keeps. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- Address of hash `j` of chain `c` (`tree` in `x19`, the layer from `sp + 68`), then
`start::<24>` into the sponge at `sp + 360`. -/
theorem fpro (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 24) (layer : BitVec 32)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f104#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ sf : State, sf.pc = 0x22f130#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 360#64) ↦₆₄* (result seed layer
            (s.readReg64 (.gpr 19#5)) 0#32 ((s.readReg64 (.gpr 23#5)).truncate 32)
            ((s.readReg64 (.gpr 21#5)).truncate 32) ((s.readReg64 (.gpr 29#5)).truncate 32)).1) ∗
         ((s.sp + 360#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer
            (s.readReg64 (.gpr 19#5)) 0#32 ((s.readReg64 (.gpr 23#5)).truncate 32)
            ((s.readReg64 (.gpr 21#5)).truncate 32) ((s.readReg64 (.gpr 29#5)).truncate 32)).2) ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗
         At (s.sp + 328#64) layer (s.readReg64 (.gpr 19#5)) 0#32
           ((s.readReg64 (.gpr 23#5)).truncate 32) ((s.readReg64 (.gpr 21#5)).truncate 32)
           ((s.readReg64 (.gpr 29#5)).truncate 32) ∗
         ((s.sp + 68#64) ↦₃₂ layer) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 360#64) 208 ∗
       ((s.sp + 328#64) ↦₆₄ o0) ∗ ((s.sp + 336#64) ↦₃₂ o1) ∗ ((s.sp + 340#64) ↦₃₂ o2) ∗
       ((s.sp + 344#64) ↦₃₂ o3) ∗ ((s.sp + 348#64) ↦₃₂ o4) ∗ ((s.sp + 352#64) ↦₃₂ o5) ∗
       ((s.sp + 68#64) ↦₃₂ layer) ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xpk24_hasCode
  have a8 : s.sp + 328#64 + 8#64 = s.sp + 336#64 := by bv_omega
  have a16 : s.sp + 328#64 + 16#64 = s.sp + 344#64 := by bv_omega
  have a20 : s.sp + 328#64 + 20#64 = s.sp + 348#64 := by bv_omega
  have a24 : s.sp + 328#64 + 24#64 = s.sp + 352#64 := by bv_omega
  wp_sym_steps 11
  have e12 : s.sp + 340#64 = s.sp + 336#64 + 4#64 := by bv_omega
  rw [e12, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash24.call_start hs24 _ (s.sp + 360#64)
    (s.readReg64 (.gpr 20#5)) (s.sp + 328#64) seed hseed
    layer (s.readReg64 (.gpr 19#5)) 0#32
    ((s.readReg64 (.gpr 23#5)).truncate 32) ((s.readReg64 (.gpr 21#5)).truncate 32)
    ((s.readReg64 (.gpr 29#5)).truncate 32) (((s.sp + 68#64) ↦₃₂ layer) ∗ F) 0x22f130#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm]; ac_rfl
  · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 392` to `sp + 600`, zero the buffer at
`sp + 808`, pad, permute. -/
theorem ffin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f194#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 568#64)
    (hnext : ∀ s' : State, s'.pc = 0x22f1ec#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 568#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 768#64) ↦₆₄ pos) ∗ ((s.sp + 360#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 776#64) ↦₆₄ 0#64) ∗ ((s.sp + 784#64) ↦₆₄ 0#64) ∗ ((s.sp + 792#64) ↦₆₄ 0#64) ∗
         rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 568#64) 208 ∗ ((s.sp + 360#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 776#64) ↦₆₄ z0) ∗ ((s.sp + 784#64) ↦₆₄ z1) ∗ ((s.sp + 792#64) ↦₆₄ z2) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xpk24_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 568#64) 208 = memRegion (s.sp + 568#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 568#64) (s.sp + 360#64) _ (by omega) _ 0x22f1a4#64 target post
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
  rw [← hspf] at hx28 ⊢
  have h28 : sf.readReg64 (.gpr 28#5) = sf.sp + 568#64 := by rw [c28, hx28]
  rw [sepConj_assoc]
  wp_sym_steps 6
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 568#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 568#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 568#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e696 : sf.sp + 696#64 = sf.sp + 568#64 + 128#64 := by bv_omega
  rw [← e696]
  wp_sym_steps 3
  rw [e696, show sf.sp + 568#64 + 128#64 = sf.sp + 568#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 568#64 + 136#64 = sf.sp + 568#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 568#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 568#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 768#64) ↦₆₄ pos) ∗ ((sf.sp + 360#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 776#64) ↦₆₄ 0#64) ∗ ((sf.sp + 784#64) ↦₆₄ 0#64) ∗ ((sf.sp + 792#64) ↦₆₄ 0#64) ∗ F)
    0x22f1ec#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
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
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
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
/-- The squeezed words back into the chain value, `j + 1`. -/
theorem fout (s : State) (l0 l1 l2 z0 z1 z2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f0e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 29#5)).setWidth 32 + 1#32 = 15#32 then 0x22f068#64
        else 0x22f104#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = ((s.readReg64 (.gpr 29#5)).setWidth 32 + 1#32).setWidth 64 →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 776#64) ↦₆₄ l0) ∗ ((s.sp + 784#64) ↦₆₄ l1) ∗ ((s.sp + 792#64) ↦₆₄ l2) ∗
         ((s.sp + 304#64) ↦₆₄ l0) ∗ ((s.sp + 312#64) ↦₆₄ l1) ∗ ((s.sp + 320#64) ↦₆₄ l2) ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 776#64) ↦₆₄ l0) ∗ ((s.sp + 784#64) ↦₆₄ l1) ∗ ((s.sp + 792#64) ↦₆₄ l2) ∗
       ((s.sp + 304#64) ↦₆₄ z0) ∗ ((s.sp + 312#64) ↦₆₄ z1) ∗ ((s.sp + 320#64) ↦₆₄ z2) ∗ F) post := by
  have hcode := xpk24_hasCode
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · trivial
    · simp [wp_norm]

theorem mem776 (x w0 w1 w2 : BitVec 64) :
    ((x + 776#64) ↦₆₄ w0) ∗ ((x + 784#64) ↦₆₄ w1) ∗ ((x + 792#64) ↦₆₄ w2) ⊢
      memRegion (x + 776#64) 24 := by
  rw [show x + 784#64 = x + 776#64 + 8#64 by bv_omega, show x + 792#64 = x + 776#64 + 16#64 by bv_omega,
    ← Xmss24.words3]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem val304 (x w0 w1 w2 : BitVec 64) :
    ((x + 304#64) ↦₆₄ w0) ∗ ((x + 312#64) ↦₆₄ w1) ∗ ((x + 320#64) ↦₆₄ w2) =
      ((x + 304#64) ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2)) := by
  rw [show x + 312#64 = x + 304#64 + 8#64 by bv_omega, show x + 320#64 = x + 304#64 + 16#64 by bv_omega,
    ← Xmss24.words3]

theorem f512 (x : BitVec 64) :
    stackFrameAt x 512 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 := by
  rw [show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split x 176 336]

/-- The registers the chain step keeps: not the counter `x26` or the hash index `x29`. -/
abbrev KS : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One hash of a WOTS+ chain: the chain value `m` at `sp + 312` becomes
`F(PK.seed, ADRS, m)` with `ADRS = (layer, tree, WOTS_HASH, i, c, j)`. -/
theorem fstep (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 24) (hm : m.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f104#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = tree)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 304#64) (h25 : s.readReg64 (.gpr 25#5) = s.sp + 360#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 568#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 776#64)
    (hi : (s.readReg64 (.gpr 23#5)).truncate 32 = i) (hc : (s.readReg64 (.gpr 21#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 29#5)).truncate 32 = j)
    (hnext : ∀ s' : State, s'.pc = (if j + 1#32 = 15#32 then 0x22f068#64 else 0x22f104#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = (j + 1#32).setWidth 64 →
      KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 304#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24) ∗
         At (s.sp + 328#64) layer tree 0#32 i c j ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
         memRegion (s.sp + 360#64) 208 ∗ memRegion (s.sp + 568#64) 208 ∗ memRegion (s.sp + 776#64) 24 ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 304#64) ↦ₛ m) ∗ At (s.sp + 328#64) al at' ty ak aw2 aw3 ∗
       ((s.sp + 68#64) ↦₃₂ layer) ∗ memRegion (s.sp + 360#64) 208 ∗ memRegion (s.sp + 568#64) 208 ∗
       memRegion (s.sp + 776#64) 24 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  simp only [At]
  rw [← merge32 (s.sp + 328#64 + 8#64) al ty]
  have a8 : s.sp + 328#64 + 8#64 = s.sp + 336#64 := by bv_omega
  have a12 : s.sp + 336#64 + 4#64 = s.sp + 340#64 := by bv_omega
  have a16 : s.sp + 328#64 + 16#64 = s.sp + 344#64 := by bv_omega
  have a20 : s.sp + 328#64 + 20#64 = s.sp + 348#64 := by bv_omega
  have a24 : s.sp + 328#64 + 24#64 = s.sp + 352#64 := by bv_omega
  refine sepWP_of_pre_eq ?_ (fpro hs24 s seed hseed layer at' al ty ak aw2 aw3
    (((s.sp + 304#64) ↦ₛ m) ∗ memRegion (s.sp + 568#64) 208 ∗ memRegion (s.sp + 776#64) 24 ∗ F)
    target post hpc hrun hal ?_)
  · rw [a8, a12, a16, a20, a24]; ac_rfl
  intro sf hpcf hrunf half hspf hkf
  rw [h19, hi, hc, hj]
  have hk24 := hkf.1 24#5 (by decide)
  have hk25 := hkf.1 25#5 (by decide)
  have hk28 := hkf.1 28#5 (by decide)
  have hk22 := hkf.1 22#5 (by decide)
  rw [← hspf, f512 sf.sp]
  have hcode := xpk24_hasCode
  have e560 : sf.sp + 360#64 + 200#64 = sf.sp + 560#64 := by bv_omega
  rw [e560]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree 0#32 i c j
  have hk0 : (result seed layer tree 0#32 i c j).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (cl_loop m hm 23 _ (sf.sp + 360#64) (sf.sp + 304#64)
    (result seed layer tree 0#32 i c j).1 (result seed layer tree 0#32 i c j).2 0
    ((s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 328#64) layer tree 0#32 i c j ∗
      ((sf.sp + 68#64) ↦₃₂ layer) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ memRegion (sf.sp + 568#64) 208 ∗
      memRegion (sf.sp + 776#64) 24 ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_cl, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk24, h24, hspf]
  · simp only [wp_norm]; rw [hk25, h25, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx242 hx252 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree 0#32 i c j = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) m = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx28' : s2.readReg64 (.gpr 28#5) = s2.sp + 568#64 := by
    rw [hk2.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk28, h28, hsp2, hspf]
  simp only [Inv_cl]
  wp_reframe [memRegion (sf.sp + 776#64) 24]
  refine Xmss24.sepWP_mem24 fun z0 z1 z2 => ?_
  refine sepWP_of_pre_eq ?_ (ffin hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    z0 z1 z2
    ((s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 328#64) layer tree 0#32 i c j ∗
      ((sf.sp + 68#64) ↦₃₂ layer) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 304#64) ↦ₛ m) ∗ F)
    target post hpc2 hrun2 hal2 hx28' ?_)
  · rw [hsp2, ← sponge_bytes (sf.sp + 360#64) fs.1 hA1, e560]
    simp only [wp_norm, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, l2, t, hlt⟩ :
      ∃ l0 l1 l2 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: l2 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: l2 :: t, _ => exact ⟨l0, l1, l2, t, rfl⟩
  have ht22 : t.length = 22 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have hx28s3 : s3.readReg64 (.gpr 28#5) = sf.sp + 568#64 := by
    rw [hk3.1 28#5 (by decide), hx28', hsp2]
  have hx22s3 : s3.readReg64 (.gpr 22#5) = s3.sp + 776#64 := by
    rw [hk3.1 22#5 (by decide), hk2.1 22#5 (by decide)]; simp only [wp_norm]
    rw [hk22, h22, hs3, hspf]
  refine sepWP_of_pre_eq ?_ (sqc s3 (sf.sp + 568#64) l0 l1 l2 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((sf.sp + 592#64) ↦₆₄* t) ∗ ((sf.sp + 768#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 360#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 328#64) layer tree 0#32 i c j ∗
      ((sf.sp + 68#64) ↦₃₂ layer) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 304#64) ↦ₛ m) ∗ F)
    target post hpc3 hrun3 hal3 hx28s3 hx22s3 ?_)
  · rw [← Xmss24.cells24R, hs3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 hpc4 hrun4 hal4 hsp4 hk4
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23
  rw [← Xmss24.cells24R, hs3]
  obtain ⟨y0, y1, y2, _, hym⟩ := Xmss24.exists_unpack64_of_length_24 hm
  rw [hym (sf.sp + 304#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs4 : s4.sp = sf.sp := by rw [hsp4, hs3]
  have hx29s4 : s4.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) :=
    hk4.2.1.trans ((hk3.2.1.trans hk2.2.1).trans hkf.2.1)
  have hj' : (s.readReg64 (.gpr 29#5)).setWidth 32 = j := hj
  refine sepWP_of_pre_eq ?_ (fout s4 l0 l1 l2 y0 y1 y2
    (((sf.sp + 568#64) ↦₆₄ l0) ∗ ((sf.sp + 576#64) ↦₆₄ l1) ∗ ((sf.sp + 584#64) ↦₆₄ l2) ∗
      ((sf.sp + 592#64) ↦₆₄* t) ∗ ((sf.sp + 768#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 360#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 328#64) layer tree 0#32 i c j ∗
      ((sf.sp + 68#64) ↦₃₂ layer) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc4 hrun4 hal4 ?_)
  · rw [hs4]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hx295 hk5
  rw [hx29s4, hj'] at hpc5 hx295
  rw [hs4]
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24 =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
    have hr : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree 0#32 i c j).bytes) =
      res := hres
    rw [hr, show (res.1, res.2) = res from rfl] at *
    rw [hfin]
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash24.tbyte0, Thash24.tshift_ext]
  wp_reframe [(sf.sp + 568#64) ↦₆₄ l0, (sf.sp + 576#64) ↦₆₄ l1, (sf.sp + 584#64) ↦₆₄ l2,
    (sf.sp + 592#64) ↦₆₄* t, (sf.sp + 768#64) ↦₆₄ BitVec.ofNat 64 fs.2]
  rw [sponge568 _ _ _ _ _ _ ht22]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht22])) ?_
  wp_reframe [(sf.sp + 360#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA1])) ?_
  wp_reframe [(sf.sp + 776#64) ↦₆₄ l0, (sf.sp + 784#64) ↦₆₄ l1, (sf.sp + 792#64) ↦₆₄ l2]
  refine atom_weaken (mem776 _ _ _ _) ?_
  wp_reframe [(sf.sp + 304#64) ↦₆₄ l0, (sf.sp + 312#64) ↦₆₄ l1, (sf.sp + 320#64) ↦₆₄ l2]
  rw [val304]
  have k5 := hk5.1
  have k4 := hk4.1
  have k3 := hk3.1
  have k2 := hk2.1
  refine sepWP_of_pre_eq ?_ (hnext s5 hpc5 hrun5 hal5 (by rw [hsp5, hs4, hspf]) hx295
    ⟨fun r hr => ?_, ?_, ?_⟩)
  · rw [hbytes, hspf, f512]
    simp only [List.append_assoc, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp only [KS, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h
    all_goals first
      | (rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx242, h24, hspf]; done)
      | (rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx252, h25, hspf]; done)
      | (rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
         simp only [wp_norm]; exact hkf.1 _ (by decide))
  · trivial
  · rw [hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2]; simp only [wp_norm]; exact hkf.2.2

end Harness.Shake.Xpk24
