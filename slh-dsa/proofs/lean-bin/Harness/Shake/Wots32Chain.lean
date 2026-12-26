/-
`wots_pk_gen::<32>`'s chain step (`0x226e0c` round to `0x226e0c` or out at `0x226f44`): the
address of hash `j` of chain `c`, `start::<32>`, the inlined absorb of the chain value, the
inlined `finish` (copy, zero the buffer, pad, permute, squeeze 32 bytes) and the copy back into
the chain value. Throughout, `x24` is `PK.seed`, `w25` the layer, `w22` the address type,
`w26` the key pair, `w28` the chain and `w20` the hash index; the tree is at `sp + 24`.
-/
import Harness.Shake.Wots32Loops
import Harness.Shake.Wots32Sq
import Harness.Shake.Thash32Ok
import Harness.Shake.Xmss16Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken)

namespace Harness.Shake.Wots32

arm64_proof_prelude

/-- Four words as their 32 byte cells, with a frame. -/
theorem cells32R (b w0 w1 w2 w3 : BitVec 64) (R : SepProp) :
    ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗ R) =
     ((b ↦₈ w0.extractLsb' 0 8) ∗ ((b + 1#64) ↦₈ w0.extractLsb' 8 8) ∗
      ((b + 2#64) ↦₈ w0.extractLsb' 16 8) ∗ ((b + 3#64) ↦₈ w0.extractLsb' 24 8) ∗
      ((b + 4#64) ↦₈ w0.extractLsb' 32 8) ∗ ((b + 5#64) ↦₈ w0.extractLsb' 40 8) ∗
      ((b + 6#64) ↦₈ w0.extractLsb' 48 8) ∗ ((b + 7#64) ↦₈ w0.extractLsb' 56 8) ∗
      ((b + 8#64) ↦₈ w1.extractLsb' 0 8) ∗ ((b + 9#64) ↦₈ w1.extractLsb' 8 8) ∗
      ((b + 10#64) ↦₈ w1.extractLsb' 16 8) ∗ ((b + 11#64) ↦₈ w1.extractLsb' 24 8) ∗
      ((b + 12#64) ↦₈ w1.extractLsb' 32 8) ∗ ((b + 13#64) ↦₈ w1.extractLsb' 40 8) ∗
      ((b + 14#64) ↦₈ w1.extractLsb' 48 8) ∗ ((b + 15#64) ↦₈ w1.extractLsb' 56 8) ∗
      ((b + 16#64) ↦₈ w2.extractLsb' 0 8) ∗ ((b + 17#64) ↦₈ w2.extractLsb' 8 8) ∗
      ((b + 18#64) ↦₈ w2.extractLsb' 16 8) ∗ ((b + 19#64) ↦₈ w2.extractLsb' 24 8) ∗
      ((b + 20#64) ↦₈ w2.extractLsb' 32 8) ∗ ((b + 21#64) ↦₈ w2.extractLsb' 40 8) ∗
      ((b + 22#64) ↦₈ w2.extractLsb' 48 8) ∗ ((b + 23#64) ↦₈ w2.extractLsb' 56 8) ∗
      ((b + 24#64) ↦₈ w3.extractLsb' 0 8) ∗ ((b + 25#64) ↦₈ w3.extractLsb' 8 8) ∗
      ((b + 26#64) ↦₈ w3.extractLsb' 16 8) ∗ ((b + 27#64) ↦₈ w3.extractLsb' 24 8) ∗
      ((b + 28#64) ↦₈ w3.extractLsb' 32 8) ∗ ((b + 29#64) ↦₈ w3.extractLsb' 40 8) ∗
      ((b + 30#64) ↦₈ w3.extractLsb' 48 8) ∗ ((b + 31#64) ↦₈ w3.extractLsb' 56 8) ∗ R) := by
  rw [Thash32.tword, Thash32.tword, Thash32.tword, Thash32.tword]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem words4 (a w0 w1 w2 w3 : BitVec 64) :
    (a ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2 ++ unpack64 w3)) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3)) := by
  rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_append, unpack64_length, Nat.reduceAdd]
  rw [← pointsTo64_eq_pointsToBytes, ← pointsTo64_eq_pointsToBytes,
    ← pointsTo64_eq_pointsToBytes, ← pointsTo64_eq_pointsToBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem mem720 (x w0 w1 w2 w3 : BitVec 64) :
    ((x + 720#64) ↦₆₄ w0) ∗ ((x + 728#64) ↦₆₄ w1) ∗ ((x + 736#64) ↦₆₄ w2) ∗
      ((x + 744#64) ↦₆₄ w3) ⊢ memRegion (x + 720#64) 32 := by
  rw [show x + 728#64 = x + 720#64 + 8#64 by bv_omega, show x + 736#64 = x + 720#64 + 16#64 by bv_omega,
    show x + 744#64 = x + 720#64 + 24#64 by bv_omega, ← words4]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem val240 (x w0 w1 w2 w3 : BitVec 64) :
    ((x + 240#64) ↦₆₄ w0) ∗ ((x + 248#64) ↦₆₄ w1) ∗ ((x + 256#64) ↦₆₄ w2) ∗
      ((x + 264#64) ↦₆₄ w3) =
      ((x + 240#64) ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2 ++ unpack64 w3)) := by
  rw [show x + 248#64 = x + 240#64 + 8#64 by bv_omega, show x + 256#64 = x + 240#64 + 16#64 by bv_omega,
    show x + 264#64 = x + 240#64 + 24#64 by bv_omega, ← words4]

theorem sepWP_mem32 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ d0 d1 d2 d3 : BitVec 64,
      SepWP Harness.Text.textProg target s
        ((a ↦₆₄ d0) ∗ ((a + 8#64) ↦₆₄ d1) ∗ ((a + 16#64) ↦₆₄ d2) ∗ ((a + 24#64) ↦₆₄ d3) ∗ R)
        post) :
    SepWP Harness.Text.textProg target s (memRegion a 32 ∗ R) post := by
  rw [show memRegion a 32 = memRegion a (16 + 16) from rfl, memRegion_split a 16 16 (by decide),
    sepConj_assoc]
  refine Harness.Shake.Xmss16.sepWP_mem16 fun d0 d1 => ?_
  refine sepWP_of_pre_eq (P' := memRegion (a + 16#64) 16 ∗ ((a ↦₆₄ d0) ∗ ((a + 8#64) ↦₆₄ d1) ∗ R))
    (by ac_rfl) ?_
  refine Harness.Shake.Xmss16.sepWP_mem16 fun d2 d3 => ?_
  refine sepWP_of_pre_eq ?_ (h d0 d1 d2 d3)
  rw [show a + 16#64 + 8#64 = a + 24#64 from by rw [BitVec.add_assoc]; rfl]
  ac_rfl

theorem f512 (x : BitVec 64) :
    stackFrameAt x 512 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 := by
  rw [show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split x 176 336]

/-- The sponge at `sp + 512` after the squeeze, as its 208 bytes. -/
theorem sponge512 (x c0 c1 c2 c3 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 21) :
    ((x + 512#64) ↦₆₄ c0) ∗ ((x + 520#64) ↦₆₄ c1) ∗ ((x + 528#64) ↦₆₄ c2) ∗
      ((x + 536#64) ↦₆₄ c3) ∗ ((x + 544#64) ↦₆₄* t) ∗ ((x + 712#64) ↦₆₄ v) =
    ((x + 512#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: c3 :: t) ++ [v])) := by
  rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_cons, pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 16000000 in
/-- Address of hash `j` of chain `c`, then `start::<32>` into the sponge at `sp + 304`. -/
theorem wpro (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 32) (seedp tree : BitVec 64)
    (layer ty kp c j : BitVec 32)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231e48#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (hl : (s.readReg64 (.gpr 8#5)).truncate 32 = layer)
    (ht : s.readReg64 (.gpr 24#5) = tree)
    (hk : (s.readReg64 (.gpr 22#5)).truncate 32 = kp)
    (hc : (s.readReg64 (.gpr 28#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 26#5)).truncate 32 = j)
    (hnext : ∀ sf : State, sf.pc = 0x231e78#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.readReg64 (.gpr 23#5) = seedp →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 304#64) ↦₆₄* (result seed layer tree ty kp c j).1) ∗
         ((s.sp + 304#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree ty kp c j).2) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 272#64) layer tree ty kp c j ∗ ((s.sp + 28#64) ↦₃₂ ty) ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 304#64) 208 ∗ Cells (s.sp + 272#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 28#64) ↦₃₂ ty) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
      post := by
  have hcode := wots32_hasCode
  simp only [Cells]
  wp_sym_steps 12
  rw [show s.sp + 272#64 + 12#64 = s.sp + 272#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  rw [← h20, ← hl, ← ht, ← hk, ← hc, ← hj]
  refine sepWP_of_pre_eq ?_ (Thash32.call_start hs32 _ (s.sp + 304#64)
    (s.readReg64 (.gpr 20#5)) (s.sp + 272#64) seed hseed
    ((s.readReg64 (.gpr 8#5)).truncate 32) (s.readReg64 (.gpr 24#5)) ty
    ((s.readReg64 (.gpr 22#5)).truncate 32) ((s.readReg64 (.gpr 28#5)).truncate 32)
    ((s.readReg64 (.gpr 26#5)).truncate 32)
    (((s.sp + 28#64) ↦₃₂ ty) ∗ F) 0x231e78#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At]; ac_rfl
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
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf (by rw [c23, h20]) ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm, hl, ht, hk, hc, hj, h20]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 304` to `sp + 512`, zero the buffer at
`sp + 720`, pad, permute. -/
theorem wfin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 z3 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231edc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = s.sp + 512#64)
    (hnext : ∀ s' : State, s'.pc = 0x231f30#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 512#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 712#64) ↦₆₄ pos) ∗ ((s.sp + 304#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 720#64) ↦₆₄ 0#64) ∗ ((s.sp + 728#64) ↦₆₄ 0#64) ∗ ((s.sp + 736#64) ↦₆₄ 0#64) ∗
         ((s.sp + 744#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 512#64) 208 ∗ ((s.sp + 304#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 720#64) ↦₆₄ z0) ∗ ((s.sp + 728#64) ↦₆₄ z1) ∗ ((s.sp + 736#64) ↦₆₄ z2) ∗
        ((s.sp + 744#64) ↦₆₄ z3) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := wots32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 512#64) 208 = memRegion (s.sp + 512#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 512#64) (s.sp + 304#64) _ (by omega) _ 0x231eec#64 target post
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
  rw [← hspf] at hx27 ⊢
  have h27 : sf.readReg64 (.gpr 27#5) = sf.sp + 512#64 := by rw [c27, hx27]
  rw [sepConj_assoc]
  wp_sym_steps 3
  wp_step
  wp_sym_step
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  try rw [← hspf]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 512#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 512#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 512#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 512#64 + 128#64 = sf.sp + 512#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 512#64 + 136#64 = sf.sp + 512#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 512#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 512#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 712#64) ↦₆₄ pos) ∗ ((sf.sp + 304#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 720#64) ↦₆₄ 0#64) ∗ ((sf.sp + 728#64) ↦₆₄ 0#64) ∗ ((sf.sp + 736#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 744#64) ↦₆₄ 0#64) ∗ F)
    0x231f30#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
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
/-- The squeezed buffer back into the chain value, `j + 1`. -/
theorem wout (s : State) (l0 l1 l2 l3 y0 y1 y2 y3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231e2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 26#5)).setWidth 32 + 1#32 = 15#32 then 0x231f80#64
        else 0x231e48#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = ((s.readReg64 (.gpr 26#5)).setWidth 32 + 1#32).setWidth 64 →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 23#5) →
      (s'.readReg64 (.gpr 8#5)).truncate 32 = (s.readReg64 (.gpr 25#5)).truncate 32 →
      KeepRegs [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 720#64) ↦₆₄ l0) ∗ ((s.sp + 728#64) ↦₆₄ l1) ∗ ((s.sp + 736#64) ↦₆₄ l2) ∗
         ((s.sp + 744#64) ↦₆₄ l3) ∗
         ((s.sp + 240#64) ↦₆₄ l0) ∗ ((s.sp + 248#64) ↦₆₄ l1) ∗ ((s.sp + 256#64) ↦₆₄ l2) ∗
         ((s.sp + 264#64) ↦₆₄ l3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 720#64) ↦₆₄ l0) ∗ ((s.sp + 728#64) ↦₆₄ l1) ∗ ((s.sp + 736#64) ↦₆₄ l2) ∗
       ((s.sp + 744#64) ↦₆₄ l3) ∗
       ((s.sp + 240#64) ↦₆₄ y0) ∗ ((s.sp + 248#64) ↦₆₄ y1) ∗ ((s.sp + 256#64) ↦₆₄ y2) ∗
       ((s.sp + 264#64) ↦₆₄ y3) ∗ F) post := by
  have hcode := wots32_hasCode
  wp_sym_steps 7
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One hash of a WOTS+ chain: the chain value `m` at `sp + 240` becomes
`F(PK.seed, ADRS, m)` with `ADRS = (layer, tree, ty, kp, c, j)`. -/
theorem wstep (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 32) (hm : m.length = 32)
    (seedp tree : BitVec 64) (layer ty kp c j : BitVec 32)
    (al : BitVec 32) (at' : BitVec 64) (aty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231e48#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 240#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 720#64)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 512#64) (h29 : s.readReg64 (.gpr 29#5) = s.sp + 304#64)
    (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (hl : (s.readReg64 (.gpr 25#5)).truncate 32 = layer)
    (hl8 : (s.readReg64 (.gpr 8#5)).truncate 32 = layer)
    (ht : s.readReg64 (.gpr 24#5) = tree)
    (hk : (s.readReg64 (.gpr 22#5)).truncate 32 = kp)
    (hc : (s.readReg64 (.gpr 28#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 26#5)).truncate 32 = j)
    (hnext : ∀ s' : State, s'.pc = (if j + 1#32 = 15#32 then 0x231f80#64 else 0x231e48#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = (j + 1#32).setWidth 64 →
      s'.readReg64 (.gpr 20#5) = seedp →
      (s'.readReg64 (.gpr 8#5)).truncate 32 = layer →
      KeepRegs [19#5, 21#5, 22#5, 24#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree ty kp c j).bytes ++ m) 32) ∗
         At (s.sp + 272#64) layer tree ty kp c j ∗ memRegion (s.sp + 304#64) 208 ∗
         memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 32 ∗
         ((s.sp + 28#64) ↦₃₂ ty) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ m) ∗ At (s.sp + 272#64) al at' aty ak aw2 aw3 ∗
       memRegion (s.sp + 304#64) 208 ∗ memRegion (s.sp + 512#64) 208 ∗
       memRegion (s.sp + 720#64) 32 ∗ ((s.sp + 28#64) ↦₃₂ ty) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  rw [← cells_at (s.sp + 272#64) at' al aty ak aw2 aw3]
  refine sepWP_of_pre_eq ?_ (wpro hs32 s seed hseed seedp tree layer ty kp c j at' al aty ak aw2 aw3
    (((s.sp + 240#64) ↦ₛ m) ∗ memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 32 ∗ F)
    target post hpc hrun hal h20 hl8 ht hk hc hj ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf h23f hkf
  have hk19 := hkf.1 19#5 (by decide)
  have hk21 := hkf.1 21#5 (by decide)
  have hk25 := hkf.1 25#5 (by decide)
  have hk26 := hkf.1 26#5 (by decide)
  have hk27 := hkf.1 27#5 (by decide)
  have hk29 := hkf.2.1
  rw [← hspf, f512 sf.sp]
  have hcode := wots32_hasCode
  have e504 : sf.sp + 304#64 + 200#64 = sf.sp + 504#64 := by bv_omega
  rw [e504]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree ty kp c j
  have hk0 : (result seed layer tree ty kp c j).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (cl_loop m hm 31 _ (sf.sp + 304#64) (sf.sp + 240#64)
    (result seed layer tree ty kp c j).1 (result seed layer tree ty kp c j).2 0
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 272#64) layer tree ty kp c j ∗ ((sf.sp + 28#64) ↦₃₂ ty) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ memRegion (sf.sp + 512#64) 208 ∗
      memRegion (sf.sp + 720#64) 32 ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_cl, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk19, h19, hspf]
  · simp only [wp_norm]; rw [hk29, h29, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx192 hx292 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree ty kp c j = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) m = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx27' : s2.readReg64 (.gpr 27#5) = s2.sp + 512#64 := by
    rw [hk2.1 27#5 (by decide)]; simp only [wp_norm]; rw [hk27, h27, hsp2, hspf]
  simp only [Inv_cl]
  wp_reframe [memRegion (sf.sp + 720#64) 32]
  refine sepWP_mem32 fun z0 z1 z2 z3 => ?_
  refine sepWP_of_pre_eq ?_ (wfin hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    z0 z1 z2 z3
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 272#64) layer tree ty kp c j ∗ ((sf.sp + 28#64) ↦₃₂ ty) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 240#64) ↦ₛ m) ∗ F)
    target post hpc2 hrun2 hal2 hx27' ?_)
  · rw [hsp2, ← sponge_bytes (sf.sp + 304#64) fs.1 hA1, e504]
    simp only [wp_norm, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ :
      ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht21 : t.length = 21 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have hx27s3 : s3.readReg64 (.gpr 27#5) = sf.sp + 512#64 := by
    rw [hk3.1 27#5 (by decide), hx27', hsp2]
  have hx21s3 : s3.readReg64 (.gpr 21#5) = s3.sp + 720#64 := by
    rw [hk3.1 21#5 (by decide), hk2.1 21#5 (by decide)]; simp only [wp_norm]
    rw [hk21, h21, hs3, hspf]
  refine sepWP_of_pre_eq ?_ (csq s3 (sf.sp + 512#64) l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((sf.sp + 544#64) ↦₆₄* t) ∗ ((sf.sp + 712#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 304#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (seedp ↦ₛ seed) ∗ At (sf.sp + 272#64) layer tree ty kp c j ∗ ((sf.sp + 28#64) ↦₃₂ ty) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 240#64) ↦ₛ m) ∗ F)
    target post hpc3 hrun3 hal3 hx27s3 hx21s3 ?_)
  · rw [← cells32R, hs3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31 hpc4 hrun4 hal4 hsp4 hk4
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31
  rw [← cells32R, hs3]
  obtain ⟨y0, y1, y2, y3, _, hym⟩ := exists_unpack64_of_length_32 hm
  rw [hym (sf.sp + 240#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs4 : s4.sp = sf.sp := by rw [hsp4, hs3]
  have hx26s4 : s4.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 26#5) := by
    rw [hk4.1 26#5 (by decide), hk3.1 26#5 (by decide), hk2.1 26#5 (by decide)]
    simp only [wp_norm]; exact hk26
  have hx23s4 : s4.readReg64 (.gpr 23#5) = seedp := by
    rw [hk4.1 23#5 (by decide), hk3.1 23#5 (by decide), hk2.1 23#5 (by decide)]
    simp only [wp_norm]; exact h23f
  have hx25s4 : (s4.readReg64 (.gpr 25#5)).truncate 32 = layer := by
    rw [hk4.1 25#5 (by decide), hk3.1 25#5 (by decide), hk2.1 25#5 (by decide)]
    simp only [wp_norm]; rw [hk25, hl]
  have hj' : (s.readReg64 (.gpr 26#5)).setWidth 32 = j := hj
  refine sepWP_of_pre_eq ?_ (wout s4 l0 l1 l2 l3 y0 y1 y2 y3
    (((sf.sp + 512#64) ↦₆₄ l0) ∗ ((sf.sp + 520#64) ↦₆₄ l1) ∗ ((sf.sp + 528#64) ↦₆₄ l2) ∗
      ((sf.sp + 536#64) ↦₆₄ l3) ∗
      ((sf.sp + 544#64) ↦₆₄* t) ∗ ((sf.sp + 712#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 304#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (seedp ↦ₛ seed) ∗ At (sf.sp + 272#64) layer tree ty kp c j ∗ ((sf.sp + 28#64) ↦₃₂ ty) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc4 hrun4 hal4 ?_)
  · rw [hs4]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hx265 hx205 hl85 hk5
  rw [hx26s4, hj'] at hpc5 hx265
  rw [hx23s4] at hx205
  rw [hx25s4] at hl85
  rw [hs4]
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree ty kp c j).bytes ++ m) 32 =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
    have hr : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree ty kp c j).bytes) =
      res := hres
    rw [hr, show (res.1, res.2) = res from rfl] at *
    rw [hfin]
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash32.tbyte0, Thash32.tshift_ext]
  generalize hPS : (fs.1 ++ [BitVec.ofNat 64 fs.2]) = PS at *
  have hPSl : PS.length = 26 := by rw [← hPS]; simp [hA1]
  wp_reframe [(sf.sp + 512#64) ↦₆₄ l0, (sf.sp + 520#64) ↦₆₄ l1, (sf.sp + 528#64) ↦₆₄ l2,
    (sf.sp + 536#64) ↦₆₄ l3, (sf.sp + 544#64) ↦₆₄* t,
    (sf.sp + 712#64) ↦₆₄ BitVec.ofNat 64 fs.2]
  rw [sponge512 _ _ _ _ _ _ _ ht21]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht21])) ?_
  wp_reframe [(sf.sp + 304#64) ↦ₛ unpackL PS]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hPSl])) ?_
  wp_reframe [(sf.sp + 720#64) ↦₆₄ l0, (sf.sp + 728#64) ↦₆₄ l1, (sf.sp + 736#64) ↦₆₄ l2,
    (sf.sp + 744#64) ↦₆₄ l3]
  refine atom_weaken (mem720 _ _ _ _ _) ?_
  wp_reframe [(sf.sp + 240#64) ↦₆₄ l0, (sf.sp + 248#64) ↦₆₄ l1, (sf.sp + 256#64) ↦₆₄ l2,
    (sf.sp + 264#64) ↦₆₄ l3]
  rw [val240]
  have k5 := hk5.1
  have k4 := hk4.1
  have k3 := hk3.1
  have k2 := hk2.1
  refine sepWP_of_pre_eq ?_ (hnext s5 hpc5 hrun5 hal5 (by rw [hsp5, hs4, hspf]) hx265 hx205 hl85
    ⟨fun r hr => ?_, ?_, ?_⟩)
  · rw [hbytes, hspf, f512]
    simp only [List.append_assoc, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx192, h19, hspf]
    all_goals first
      | (rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
         simp only [wp_norm]; exact hkf.1 _ (by decide))
  · rw [hk5.2.1, hk4.2.1, hk3.2.1, hx292, h29, hspf]
  · rw [hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2]; simp only [wp_norm]; exact hkf.2.2

end Harness.Shake.Wots32
