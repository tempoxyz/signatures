/-
`xmss_node::<16>`'s chain step (`0x2251f8` to `0x22532c`): the address of hash `j` of chain `c`,
`start::<16>`, the inlined absorb of the chain value, the inlined `finish` (copy, pad, permute)
and the NEON extraction back into the chain value.
-/
import Harness.Shake.Xmss16Loops
import Harness.Shake.Xmss16Out
import Harness.Shake.Thash16
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16

namespace Harness.Shake.Xmss16

arm64_proof_prelude

theorem merge32 (a : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) = (a ↦₆₄ (hi ++ lo)) := by
  rw [pointsTo64_split32, lo_append, hi_append]

theorem merge32R (a : BitVec 64) (lo hi : BitVec 32) (R : SepProp) :
    ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi) ∗ R) = ((a ↦₆₄ (hi ++ lo)) ∗ R) := by
  rw [← sepConj_assoc, merge32]

theorem byte0 (y : BitVec 64) : y.setWidth 8 = y.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi]

theorem shift_ext (y : BitVec 64) (n : Nat) : (y >>> n).extractLsb' 0 8 = y.extractLsb' n 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, Nat.add_comm]

/-- Two words as the sixteen bytes they hold. -/
theorem words2 (a w0 w1 : BitVec 64) :
    (a ↦ₛ (unpack64 w0 ++ unpack64 w1)) = ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1)) := by
  rw [pointsToBytes_append, unpack64_length, ← pointsTo64_eq_pointsToBytes,
    ← pointsTo64_eq_pointsToBytes]

/-- The sponge at `sp + 576` after the squeeze, as its 208 bytes. -/
theorem sponge576 (x c0 c1 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 23) :
    ((x + 576#64) ↦₆₄ c0) ∗ ((x + 584#64) ↦₆₄ c1) ∗ ((x + 592#64) ↦₆₄* t) ∗ ((x + 776#64) ↦₆₄ v) =
    ((x + 576#64) ↦ₛ unpackL ((c0 :: c1 :: t) ++ [v])) := by
  rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- The registers the chain step keeps. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- Address of hash `j` of chain `c`, then `start::<16>` into the sponge at `sp + 368`. -/
theorem fpro (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c36c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ sf : State, sf.pc = 0x22c394#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 368#64) ↦₆₄* (result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) 0#32 ((s.readReg64 (.gpr 21#5)).truncate 32)
            ((s.readReg64 (.gpr 27#5)).truncate 32) ((s.readReg64 (.gpr 24#5)).truncate 32)).1) ∗
         ((s.sp + 368#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed
            ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) 0#32 ((s.readReg64 (.gpr 21#5)).truncate 32)
            ((s.readReg64 (.gpr 27#5)).truncate 32) ((s.readReg64 (.gpr 24#5)).truncate 32)).2) ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗
         At (s.sp + 336#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 0#32
           ((s.readReg64 (.gpr 21#5)).truncate 32) ((s.readReg64 (.gpr 27#5)).truncate 32)
           ((s.readReg64 (.gpr 24#5)).truncate 32) ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 368#64) 208 ∗
       ((s.sp + 336#64) ↦₆₄ o0) ∗ ((s.sp + 344#64) ↦₃₂ o1) ∗ ((s.sp + 348#64) ↦₃₂ o2) ∗
       ((s.sp + 352#64) ↦₃₂ o3) ∗ ((s.sp + 356#64) ↦₃₂ o4) ∗ ((s.sp + 360#64) ↦₃₂ o5) ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xmss16_hasCode
  have a8 : s.sp + 336#64 + 8#64 = s.sp + 344#64 := by bv_omega
  have a16 : s.sp + 336#64 + 16#64 = s.sp + 352#64 := by bv_omega
  have a20 : s.sp + 336#64 + 20#64 = s.sp + 356#64 := by bv_omega
  have a24 : s.sp + 336#64 + 24#64 = s.sp + 360#64 := by bv_omega
  wp_sym_steps 10
  have e48 : s.sp + 348#64 = s.sp + 344#64 + 4#64 := by bv_omega
  rw [e48, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 368#64)
    (s.readReg64 (.gpr 20#5)) (s.sp + 336#64) seed hseed
    ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 0#32
    ((s.readReg64 (.gpr 21#5)).truncate 32) ((s.readReg64 (.gpr 27#5)).truncate 32)
    ((s.readReg64 (.gpr 24#5)).truncate 32) F 0x22c394#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  · simp only [wp_norm]
  · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 368` to `sp + 576`, pad, permute. -/
theorem ffin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c3f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 26#5) = s.sp + 576#64)
    (hnext : ∀ s' : State, s'.pc = 0x22c444#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 576#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 776#64) ↦₆₄ pos) ∗ ((s.sp + 368#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 576#64) 208 ∗ ((s.sp + 368#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xmss16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 576#64) (s.sp + 368#64) _ (by omega) _ 0x22c408#64 target post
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
  rw [← hspf] at hx26 ⊢
  have h26 : sf.readReg64 (.gpr 26#5) = sf.sp + 576#64 := by rw [c26, hx26]
  rw [sepConj_assoc]
  wp_sym_steps 3
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 576#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 576#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 576#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e704 : sf.sp + 704#64 = sf.sp + 576#64 + BitVec.ofNat 64 (8 * 16) := by bv_omega
  wp_sym_steps 3
  rw [show sf.sp + 576#64 + 128#64 = sf.sp + 576#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 576#64 + 136#64 = sf.sp + 576#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 576#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 576#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 776#64) ↦₆₄ pos) ∗ ((sf.sp + 368#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) 0x22c444#64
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- One hash of a WOTS+ chain: the chain value `m` at `sp + 320` becomes
`F(PK.seed, ADRS, m)` with `ADRS = (layer, tree, WOTS_HASH, i, c, j)`. -/
theorem fstep (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 16) (hm : m.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c36c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 368#64) (h26 : s.readReg64 (.gpr 26#5) = s.sp + 576#64)
    (h29 : s.readReg64 (.gpr 29#5) = s.sp + 320#64)
    (hl : (s.readReg64 (.gpr 22#5)).truncate 32 = layer) (ht : s.readReg64 (.gpr 23#5) = tree)
    (hi : (s.readReg64 (.gpr 21#5)).truncate 32 = i) (hc : (s.readReg64 (.gpr 27#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 24#5)).truncate 32 = j)
    (hnext : ∀ s' : State, s'.pc = (if j + 1#32 = 15#32 then 0x22c4a4#64 else 0x22c36c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 24#5) = (j + 1#32).setWidth 64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 16) ∗
         At (s.sp + 336#64) layer tree 0#32 i c j ∗ memRegion (s.sp + 368#64) 208 ∗
         memRegion (s.sp + 576#64) 208 ∗ (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ TabS s.sp ∗
         rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦ₛ m) ∗ At (s.sp + 336#64) al at' ty ak aw2 aw3 ∗
       memRegion (s.sp + 368#64) 208 ∗ memRegion (s.sp + 576#64) 208 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ TabS s.sp ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
      post := by
  simp only [At]
  rw [← merge32 (s.sp + 336#64 + 8#64) al ty]
  have a8 : s.sp + 336#64 + 8#64 = s.sp + 344#64 := by bv_omega
  have a12 : s.sp + 344#64 + 4#64 = s.sp + 348#64 := by bv_omega
  have a16 : s.sp + 336#64 + 16#64 = s.sp + 352#64 := by bv_omega
  have a20 : s.sp + 336#64 + 20#64 = s.sp + 356#64 := by bv_omega
  have a24 : s.sp + 336#64 + 24#64 = s.sp + 360#64 := by bv_omega
  refine sepWP_of_pre_eq ?_ (fpro h16 s seed hseed at' al ty ak aw2 aw3
    (((s.sp + 320#64) ↦ₛ m) ∗ memRegion (s.sp + 576#64) 208 ∗ TabS s.sp ∗ F) target post
    hpc hrun hal ?_)
  · rw [a8, a12, a16, a20, a24]; ac_rfl
  intro sf hpcf hrunf half hspf hkf
  rw [hl, ht, hi, hc, hj]
  have hk28 := hkf.1 28#5 (by decide)
  have hk26 := hkf.1 26#5 (by decide)
  have hk29 := hkf.2.1
  rw [← hspf]
  rw [show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have hcode := xmss16_hasCode
  have e568 : sf.sp + 368#64 + 200#64 = sf.sp + 568#64 := by bv_omega
  rw [e568]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree 0#32 i c j
  have hk0 : (result seed layer tree 0#32 i c j).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (fl_loop m hm 15 _ (sf.sp + 368#64) (sf.sp + 320#64)
    (result seed layer tree 0#32 i c j).1 (result seed layer tree 0#32 i c j).2 0
    ((s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 336#64) layer tree 0#32 i c j ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ memRegion (sf.sp + 576#64) 208 ∗
      TabS sf.sp ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_fl, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk29, h29, hspf]
  · simp only [wp_norm]; rw [hk28, h28, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx292 hx282 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree 0#32 i c j = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) m = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx26' : s2.readReg64 (.gpr 26#5) = s2.sp + 576#64 := by
    rw [hk2.1 26#5 (by decide)]; simp only [wp_norm]; rw [hk26, h26, hsp2, hspf]
  refine sepWP_of_pre_eq ?_ (ffin hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    ((s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 336#64) layer tree 0#32 i c j ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 320#64) ↦ₛ m) ∗
      TabS sf.sp ∗ F) target post hpc2 hrun2 hal2 hx26' ?_)
  · simp only [Inv_fl, wp_norm]
    rw [hsp2, ← sponge_bytes (sf.sp + 368#64) fs.1 hA1, e568]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  obtain ⟨z0, z1, hz, hzm⟩ := exists_unpack64_of_length_16 hm
  rw [hzm (sf.sp + 320#64),
    show sf.sp + 320#64 + 8#64 = sf.sp + 328#64 from by rw [BitVec.add_assoc]; rfl]
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  refine sepWP_of_pre_eq ?_ (fout s3 l0 l1 z0 z1
    (((sf.sp + 592#64) ↦₆₄* t) ∗ ((sf.sp + 776#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 368#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 336#64) layer tree 0#32 i c j ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc3 hrun3 hal3 ?_)
  · rw [hs3]; ac_rfl
  intro s4 c0 c1 hc0 hc1 hpc4 hrun4 hal4 hsp4 hx244 hk4
  subst hc0 hc1
  have hx24s : s3.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 24#5) := by
    rw [hk3.1 24#5 (by decide), hk2.1 24#5 (by decide)]; simp only [wp_norm]
    exact hkf.1 24#5 (by decide)
  have hj' : (s.readReg64 (.gpr 24#5)).setWidth 32 = j := hj
  rw [hx24s, hj'] at hpc4 hx244
  have hkeep : KeepRegs [20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5] s s4 := by
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h
      case inr.inr.inr.inr.inr.inr.inr => rw [hk4.1 _ (by decide), hk3.1 _ (by decide), hx282, h28, hspf]
      all_goals (rw [hk4.1 _ (by decide), hk3.1 _ (by decide), hk2.1 _ (by decide)]; simp only [wp_norm]; exact hkf.1 _ (by decide))
    · rw [hk4.2.1, hk3.2.1, hx292, h29, hspf]
    · rw [hk4.2.2, hk3.2.2, hk2.2.2]; simp only [wp_norm]; exact hkf.2.2
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 16 =
      unpack64 c0 ++ unpack64 c1 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
    have hr : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree 0#32 i c j).bytes) =
      res := hres
    rw [hr, show (res.1, res.2) = res from rfl] at *
    rw [hfin]
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, byte0, shift_ext]
  rw [hs3, hspf]
  have hu : (unpackL ((c0 :: c1 :: t) ++ [BitVec.ofNat 64 fs.2])).length = 208 := by
    simp [unpackL_length, ht23]
  have hv : (unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])).length = 208 := by
    simp [unpackL_length, hA1]
  refine SepWP.weaken_pre ?_ (hnext s4 (by rw [hpc4]) hrun4 hal4 (by rw [hsp4, hs3, hspf])
    (by rw [hx244]) hkeep)
  rw [hbytes, words2, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336]
  refine Entails.trans (Entails.of_eq (?_ :
    _ = (((s.sp + 576#64) ↦ₛ unpackL ((c0 :: c1 :: t) ++ [BitVec.ofNat 64 fs.2])) ∗
      ((s.sp + 368#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗
      (((s.sp + 320#64) ↦₆₄ c0) ∗ ((s.sp + 320#64 + 8#64) ↦₆₄ c1) ∗
       At (s.sp + 336#64) layer tree 0#32 i c j ∗ (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗
       TabS s.sp ∗ rc ∗ stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 336 ∗
       F))))
    (Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hu))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hv))) (Entails.of_eq ?_)))
  · rw [← sponge576 s.sp c0 c1 _ t ht23,
      show s.sp + 320#64 + 8#64 = s.sp + 328#64 from by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  · ac_rfl

end Harness.Shake.Xmss16
