/-
`wots_pk_gen::<32>` (`0x226d28`) meets `wots32Spec`: it writes `T_len` of the 67 chain ends,
`wotsPk`, to `out`. The prologue saves twelve registers and opens a 752-byte frame (`wsave`),
starts the public-key sponge (`wset`); `cloop` runs the chains; the public key is the sponge's
squeeze (`wfin2`, `sqb`), copied out by the epilogue (`wepi`).
-/
import Harness.Shake.Wots32Wots
import Harness.Shake.Xmss16Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  beq_succ succ_ofNat Saved saved_frame sepWP_mem16)

namespace Harness.Shake.Wots32

arm64_proof_prelude

/-- The WOTS+ public key: `T_len` of the 67 chain ends, under `(layer, tree, WOTS_PK, kp, 0, 0)`. -/
abbrev wotsPk (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32) :
    List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 1#32 kp 0#32 0#32).bytes ++
    tmpL seed sk layer tree ty kp 67) 32

/-- `wots_pk_gen::<32>(out, sk_seed, pk_seed, adrs)`; the address is read as its six fields. -/
def wots32Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  pre := fun (out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = skp ∧
      s0.readReg64 (.gpr 2#5) = seedp ∧ s0.readReg64 (.gpr 3#5) = adrsp ∧ seed.length = 32 ∧
      sk.length = 32⌝ ∗
    memRegion out 32 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Cells adrsp tree layer ty kp w2 w3 ∗
    Tables ∗ rc ∗ stackFrameAt s0.sp 1856
  post := fun (out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3) s0 _ =>
    (out ↦ₛ wotsPk seed sk layer tree ty kp) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
    Cells adrsp tree layer ty kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt s0.sp 1856

/-- The saves and the 752-byte frame. -/
theorem wsave (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231d5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x231d78#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 848#64 →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗ F) post := by
  have hcode := wots32_hasCode
  wp_sym_steps 7
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The set-up: `out` and `SK.seed` saved, the tree copied, `start::<32>` of the public-key sponge
at `sp + 32` with `ADRS = (layer, tree, WOTS_PK, kp, 0, 0)` at `sp + 512`, the chain registers
set, `c = 0`. -/
theorem wset (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 32)
    (out skp seedp adrsp tree : BitVec 64) (layer ty kp w2 w3 : BitVec 32)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) (u0 u1 : BitVec 64) (u28 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231d78#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h0 : s.readReg64 (.gpr 0#5) = out) (h1 : s.readReg64 (.gpr 1#5) = skp)
    (h2 : s.readReg64 (.gpr 2#5) = seedp) (h3 : s.readReg64 (.gpr 3#5) = adrsp)
    (hnext : ∀ s' : State, s'.pc = 0x231de8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsC s' seedp skp tree layer kp → s'.readReg64 (.gpr 28#5) = 0#64 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄* (result seed layer tree 1#32 kp 0#32 0#32).1) ∗
         ((s.sp + 32#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 1#32 kp 0#32 0#32).2) ∗
         At (s.sp + 512#64) layer tree 1#32 kp 0#32 0#32 ∗
         ((s.sp + 8#64) ↦₆₄ out) ∗ ((s.sp + 16#64) ↦₆₄ skp) ∗ ((s.sp + 28#64) ↦₃₂ ty) ∗
         Cells adrsp tree layer ty kp w2 w3 ∗
         (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 208 ∗ Cells (s.sp + 512#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 8#64) ↦₆₄ u0) ∗ ((s.sp + 16#64) ↦₆₄ u1) ∗ ((s.sp + 28#64) ↦₃₂ u28) ∗
       Cells adrsp tree layer ty kp w2 w3 ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := wots32_hasCode
  simp only [Cells]
  wp_sym_steps 19
  rw [show s.sp + 512#64 + 12#64 = s.sp + 512#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (Thash32.call_start hs32 _ (s.sp + 32#64)
    seedp (s.sp + 512#64) seed hseed layer tree 1#32 kp 0#32 0#32
    (((s.sp + 8#64) ↦₆₄ out) ∗ ((s.sp + 16#64) ↦₆₄ u1) ∗
      ((s.sp + 28#64) ↦₃₂ u28) ∗
      (adrsp ↦₆₄ tree) ∗ ((adrsp + 8#64) ↦₃₂ layer) ∗
      ((adrsp + 12#64) ↦₃₂ ty) ∗ ((adrsp + 16#64) ↦₃₂ kp) ∗
      ((adrsp + 20#64) ↦₃₂ w2) ∗ ((adrsp + 24#64) ↦₃₂ w3) ∗ F)
    0x231dc4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, h0, h1, h2, h3]; ac_rfl
  · simp [wp_norm, h0, h1, h2, h3]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm, h0, h1, h2, h3]
  · simp [wp_norm, h0, h1, h2, h3]
  · simp [wp_norm, h0, h1, h2, h3]
  · simp [wp_norm, h0, h1, h2, h3]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have e22 : sf.readReg64 (.gpr 22#5) = adrsp := by
    first | simpa [wp_norm, h3] using c22 | (rw [c22]; simp [wp_norm, h3])
  clear c22
  simp only [wp_norm]
  rw [← hspf]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf, e22, h0, h1, h2, h3, Cells]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, cv]

set_option maxHeartbeats 16000000 in
/-- The public-key sponge's `finish`: copy it to `sp + 512`, zero the buffer at `sp + 304`,
pad, permute. -/
theorem wfin2 (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25)
    (pos : BitVec 64) (hpos : pos.toNat < 136) (z0 z1 z2 z3 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232010#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x232068#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 512#64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 512#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 712#64) ↦₆₄ pos) ∗ ((s.sp + 32#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 304#64) ↦₆₄ 0#64) ∗ ((s.sp + 312#64) ↦₆₄ 0#64) ∗ ((s.sp + 320#64) ↦₆₄ 0#64) ∗
         ((s.sp + 328#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 512#64) 208 ∗ ((s.sp + 32#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 304#64) ↦₆₄ z0) ∗ ((s.sp + 312#64) ↦₆₄ z1) ∗ ((s.sp + 320#64) ↦₆₄ z2) ∗
        ((s.sp + 328#64) ↦₆₄ z3) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := wots32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 512#64) 208 = memRegion (s.sp + 512#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 512#64) (s.sp + 32#64) _ (by omega) _ 0x232024#64 target post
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
  rw [← hspf] at c19 ⊢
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
    (((sf.sp + 712#64) ↦₆₄ pos) ∗ ((sf.sp + 32#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 304#64) ↦₆₄ 0#64) ∗ ((sf.sp + 312#64) ↦₆₄ 0#64) ∗ ((sf.sp + 320#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 328#64) ↦₆₄ 0#64) ∗ F)
    0x232068#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf) ?_
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · rw [d19, c19, hspf]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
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

set_option maxHeartbeats 16000000 in
/-- The public key from the buffer at `sp + 304` to `out`, then restore and return. -/
theorem wepi (hmc : MemcpyOk) (s : State) (out : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 32) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2320c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 848#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 848#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        (out ↦ₛ bs) ∗ ((s.sp + 304#64) ↦ₛ bs) ∗ ((s.sp + 8#64) ↦₆₄ out) ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (memRegion out 32 ∗ ((s.sp + 304#64) ↦ₛ bs) ∗ ((s.sp + 8#64) ↦₆₄ out) ∗
        Saved (s.sp + 848#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := wots32_hasCode
  have hS : Saved (s.sp + 848#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 752#64) ↦₆₄ x29) ∗ ((s.sp + 760#64) ↦₆₄ x30) ∗ ((s.sp + 768#64) ↦₆₄ x28) ∗
       ((s.sp + 776#64) ↦₆₄ x27) ∗ ((s.sp + 784#64) ↦₆₄ x26) ∗ ((s.sp + 792#64) ↦₆₄ x25) ∗
       ((s.sp + 800#64) ↦₆₄ x24) ∗ ((s.sp + 808#64) ↦₆₄ x23) ∗ ((s.sp + 816#64) ↦₆₄ x22) ∗
       ((s.sp + 824#64) ↦₆₄ x21) ∗ ((s.sp + 832#64) ↦₆₄ x20) ∗ ((s.sp + 840#64) ↦₆₄ x19)) := by
    simp only [Saved, sepConj_assoc]
    rw [show s.sp + 848#64 - 96#64 = s.sp + 752#64 from by bv_omega,
      show s.sp + 848#64 - 88#64 = s.sp + 760#64 from by bv_omega,
      show s.sp + 848#64 - 80#64 = s.sp + 768#64 from by bv_omega,
      show s.sp + 848#64 - 72#64 = s.sp + 776#64 from by bv_omega,
      show s.sp + 848#64 - 64#64 = s.sp + 784#64 from by bv_omega,
      show s.sp + 848#64 - 56#64 = s.sp + 792#64 from by bv_omega,
      show s.sp + 848#64 - 48#64 = s.sp + 800#64 from by bv_omega,
      show s.sp + 848#64 - 40#64 = s.sp + 808#64 from by bv_omega,
      show s.sp + 848#64 - 32#64 = s.sp + 816#64 from by bv_omega,
      show s.sp + 848#64 - 24#64 = s.sp + 824#64 from by bv_omega,
      show s.sp + 848#64 - 16#64 = s.sp + 832#64 from by bv_omega,
      show s.sp + 848#64 - 8#64 = s.sp + 840#64 from by bv_omega]
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ out (s.sp + 304#64) bs (by omega) _ 0x2320d0#64 x30 post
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
  rw [hS, ← hspf]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrunf]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS, hspf]; try simp only [wp_norm]
    ac_rfl
  all_goals simp [wp_norm, hrunf, hspf, cv]

/-! ## The whole function -/

theorem sepWP_mem24' {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ (d0 d1 : BitVec 64) (d2 : BitVec 32),
      SepWP Harness.Text.textProg target s
        ((a ↦₆₄ d0) ∗ ((a + 8#64) ↦₆₄ d1) ∗ memRegion (a + 16#64) 4 ∗ ((a + 20#64) ↦₃₂ d2) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 24 ∗ R) post := by
  rw [show memRegion a 24 = memRegion a (8 + (8 + (4 + 4))) from rfl,
    memRegion_split a 8 (8 + (4 + 4)) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8) 8 (4 + 4) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 4 4 (by decide),
    memRegion_eight a, memRegion_eight (a + BitVec.ofNat 64 8),
    memRegion_four (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc, BitVec.add_assoc,
    BitVec.reduceAdd]
  exact SepWP.exists_elim fun x => SepWP.exists_elim fun y => SepWP.exists_elim fun z => by
    first | exact h y z x | exact h z y x

/-- The frame's pieces, coalesced. -/
theorem mem752 (sp : BitVec 64) :
    (memRegion sp 8 ∗ memRegion (sp + 8#64) 24 ∗ memRegion (sp + 32#64) 208 ∗
      memRegion (sp + 240#64) 32 ∗ memRegion (sp + 272#64) 28 ∗ memRegion (sp + 300#64) 4 ∗
      memRegion (sp + 304#64) 208 ∗ memRegion (sp + 512#64) 208 ∗ memRegion (sp + 720#64) 32) =
      memRegion sp 752 := by
  rw [show (752 : Nat) = 8 + (24 + (208 + (32 + (28 + (4 + (208 + (208 + 32))))))) from rfl,
    memRegion_split _ 8 _ (by decide), memRegion_split _ 24 _ (by decide),
    memRegion_split _ 208 _ (by decide), memRegion_split _ 32 _ (by decide),
    memRegion_split _ 28 _ (by decide), memRegion_split _ 4 _ (by decide),
    memRegion_split _ 208 _ (by decide), memRegion_split _ 208 32 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  try rfl

theorem m304 (x : BitVec 64) :
    memRegion (x + 304#64) 208 = memRegion (x + 304#64) 32 ∗ memRegion (x + 336#64) 176 := by
  rw [show memRegion (x + 304#64) 208 = memRegion (x + 304#64) (32 + 176) from rfl,
    memRegion_split _ 32 176 (by decide), BitVec.add_assoc]; rfl

theorem words3 (a w0 w1 w2 : BitVec 64) :
    (a ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2)) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2)) := by
  rw [pointsToBytes_append, pointsToBytes_append, List.length_append, unpack64_length,
    unpack64_length, ← pointsTo64_eq_pointsToBytes, ← pointsTo64_eq_pointsToBytes,
    ← pointsTo64_eq_pointsToBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, Nat.reduceAdd]

theorem mem24w (x a b c : BitVec 64) :
    ((x + 8#64) ↦₆₄ a) ∗ ((x + 16#64) ↦₆₄ b) ∗ ((x + 24#64) ↦₆₄ c) ⊢ memRegion (x + 8#64) 24 := by
  rw [show x + 16#64 = x + 8#64 + 8#64 by bv_omega, show x + 24#64 = x + 8#64 + 16#64 by bv_omega,
    ← words3]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem cells_mem (a o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) :
    Cells a o0 o1 o2 o3 o4 o5 ⊢ memRegion a 28 := by
  rw [cells_at]; exact at_mem _ _ _ _ _ _ _

theorem m16w (x a : BitVec 64) (b : BitVec 32) :
    ((x + 16#64) ↦₆₄ a) ∗ memRegion (x + 24#64) 4 ∗ ((x + 28#64) ↦₃₂ b) ⊢ memRegion (x + 16#64) 16 := by
  have h1 : ((x + 16#64) ↦₆₄ a) ⊢ memRegion (x + 16#64) 8 := by
    rw [pointsTo64_eq_pointsToBytes]; exact pointsToBytes_entails_memRegion_of_length (by simp)
  have h2 : ((x + 28#64) ↦₃₂ b) ⊢ memRegion (x + 28#64) 4 := by
    rw [pointsTo32_eq_pointsToBytes]; exact pointsToBytes_entails_memRegion_of_length (by simp)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono_right h2)) (Entails.of_eq ?_)
  rw [show memRegion (x + 16#64) 16 = memRegion (x + 16#64) (8 + (4 + 4)) from rfl,
    memRegion_split (x + 16#64) 8 (4 + 4) (by decide),
    memRegion_split (x + 16#64 + BitVec.ofNat 64 8) 4 4 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem entails_frame_left {A B F T : SepProp} (h : A ⊢ B) (h2 : B ∗ F ⊢ T) : A ∗ F ⊢ T :=
  Entails.trans (sepConj_mono_left h) h2

/-- The frame at the end, coalesced. -/
theorem final752 (sp out : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 32) :
    ((sp + 304#64) ↦ₛ bs) ∗ ((sp + 8#64) ↦₆₄ out) ∗ memRegion sp 8 ∗ memRegion (sp + 16#64) 16 ∗
      memRegion (sp + 32#64) 208 ∗ memRegion (sp + 240#64) 32 ∗ memRegion (sp + 272#64) 28 ∗
      memRegion (sp + 300#64) 4 ∗ memRegion (sp + 336#64) 176 ∗ memRegion (sp + 512#64) 208 ∗
      memRegion (sp + 720#64) 32 ⊢ memRegion sp 752 := by
  have h1 : ((sp + 304#64) ↦ₛ bs) ⊢ memRegion (sp + 304#64) 32 :=
    pointsToBytes_entails_memRegion_of_length hbs
  have h2 : ((sp + 8#64) ↦₆₄ out) ⊢ memRegion (sp + 8#64) 8 := by
    rw [pointsTo64_eq_pointsToBytes]
    exact pointsToBytes_entails_memRegion_of_length (by simp)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono_left h2)) (Entails.of_eq ?_)
  rw [← mem752, m304, show memRegion (sp + 8#64) 24 = memRegion (sp + 8#64) (8 + 16) from rfl,
    memRegion_split _ 8 16 (by decide), BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  ac_rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem wots_main (hmc : MemcpyOk)
    (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (ht32 : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec) :
    subroutine_ok Harness.Text.textProg 0x231d5c#64 wots32Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3⟩ R s0 hpc hrun hpre hal
  simp only [wots32Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hseed, hsk⟩, hm⟩ := hpre
  rw [show (1856 : Nat) = 96 + (752 + 1008) from rfl,
    stackFrameAt_split s0.sp 96 _ (by omega), stackFrameAt_split _ 752 _ (by omega),
    show stackFrameAt s0.sp 96 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 12,
    stackFrameAt_eq_memRegion _ 752] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 12⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 12)) ↦₆₄* ws) ∗ memRegion out 32 ∗ (seedp ↦ₛ seed) ∗
      (skp ↦ₛ sk) ∗ Cells adrsp tree layer ty kp w2 w3 ∗ Tables ∗ rc ∗
      memRegion (s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 752) 752 ∗
      stackFrameAt (s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 752) 1008 ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩ :
      ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11,
        ws = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := by
    match ws, hws with
    | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11], _ =>
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩
  have e848 : s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 752 = s0.sp - 848#64 := by bv_omega
  rw [show s0.sp - BitVec.ofNat 64 (8 * 12) = s0.sp - 96#64 from rfl, e848] at hm
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hm
  rw [show s0.sp - 96#64 + 8#64 = s0.sp - 88#64 from by bv_omega,
    show s0.sp - 96#64 + 16#64 = s0.sp - 80#64 from by bv_omega,
    show s0.sp - 96#64 + 24#64 = s0.sp - 72#64 from by bv_omega,
    show s0.sp - 96#64 + 32#64 = s0.sp - 64#64 from by bv_omega,
    show s0.sp - 96#64 + 40#64 = s0.sp - 56#64 from by bv_omega,
    show s0.sp - 96#64 + 48#64 = s0.sp - 48#64 from by bv_omega,
    show s0.sp - 96#64 + 56#64 = s0.sp - 40#64 from by bv_omega,
    show s0.sp - 96#64 + 64#64 = s0.sp - 32#64 from by bv_omega,
    show s0.sp - 96#64 + 72#64 = s0.sp - 24#64 from by bv_omega,
    show s0.sp - 96#64 + 80#64 = s0.sp - 16#64 from by bv_omega,
    show s0.sp - 96#64 + 88#64 = s0.sp - 8#64 from by bv_omega] at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((((s0.sp - 96#64) ↦₆₄ v0) ∗
    ((s0.sp - 88#64) ↦₆₄ v1) ∗ ((s0.sp - 80#64) ↦₆₄ v2) ∗ ((s0.sp - 72#64) ↦₆₄ v3) ∗
    ((s0.sp - 64#64) ↦₆₄ v4) ∗ ((s0.sp - 56#64) ↦₆₄ v5) ∗ ((s0.sp - 48#64) ↦₆₄ v6) ∗
    ((s0.sp - 40#64) ↦₆₄ v7) ∗ ((s0.sp - 32#64) ↦₆₄ v8) ∗ ((s0.sp - 24#64) ↦₆₄ v9) ∗
    ((s0.sp - 16#64) ↦₆₄ v10) ∗ ((s0.sp - 8#64) ↦₆₄ v11) ∗
    (memRegion (s0.sp - 848#64) 752 ∗ memRegion out 32 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
      Cells adrsp tree layer ty kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt (s0.sp - 848#64) 1008)) ∗
    R))) hm, ?_⟩
  clear hm
  simp only [sepConj_assoc]
  refine wsave s0 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h0 h1 h2 h3 hk1
  have e : s1.sp + 848#64 = s0.sp := by rw [hsp1]; bv_omega
  rw [← hsp1, ← mem752 s1.sp, m512a]
  wp_reframe [memRegion (s1.sp + 512#64) 28, memRegion (s1.sp + 8#64) 24]
  simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  wp_reframe [memRegion (s1.sp + 8#64) 24]
  refine sepWP_mem24' fun u0 u1 u28 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [f1008]
  generalize hSV : Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
    (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
    (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5))
    (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5))
    (s0.readReg64 (.gpr 30#5)) = SV
  refine SepWP.weaken_pre ?_ (wset hs32 s1 seed hseed out skp seedp adrsp tree layer ty kp w2 w3
    o0 o1 o2 o3 o4 o5 u0 u1 u28
    (SV ∗ memRegion out 32 ∗ (skp ↦ₛ sk) ∗ stackFrameAt (s1.sp - 512#64) 496 ∗
      memRegion s1.sp 8 ∗ memRegion (s1.sp + 24#64) 4 ∗ memRegion (s1.sp + 240#64) 32 ∗
      memRegion (s1.sp + 272#64) 28 ∗ memRegion (s1.sp + 300#64) 4 ∗ memRegion (s1.sp + 304#64) 208 ∗
      memRegion (s1.sp + 540#64) 180 ∗ memRegion (s1.sp + 720#64) 32)
    _ _ hpc1 hrun1 hal1 (by rw [h0, hx0]) (by rw [h1, hx1]) (by rw [h2, hx2]) (by rw [h3, hx3]) ?_)
  · subst hSV; simp only [Cells, Tables, Saved]; sep_entail
  intro s2 hpc2 hrun2 hal2 hsp2 hR2 h282 hv2
  wp_reframe [At (s1.sp + 512#64) layer tree 1#32 kp 0#32 0#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (cloop hmc hs32 ht32 seed sk hseed hsk seedp skp layer tree ty kp 66
    s2 0
    (SV ∗ memRegion out 32 ∗ ((s1.sp + 8#64) ↦₆₄ out) ∗ Cells adrsp tree layer ty kp w2 w3 ∗
      memRegion s1.sp 8 ∗ memRegion (s1.sp + 24#64) 4 ∗ memRegion (s1.sp + 300#64) 4)
    _ _ (by decide) hpc2 hrun2 hal2 hR2 (by rw [h282]; try rfl) ?_)
  · rw [hsp2]; simp only [InvC]
    rw [f1008, show pkSt seed sk layer tree ty kp 0 = result seed layer tree 1#32 kp 0#32 0#32 from rfl,
      m512a, show s1.sp + 32#64 + 200#64 = s1.sp + 232#64 from by rw [BitVec.add_assoc]; rfl]
    sep_entail
  intro s3 hpc3 hrun3 hal3 hsp3 hR3 hv3
  simp only [InvC]
  have hA67 : (pkSt seed sk layer tree ty kp 67).1.length = 25 :=
    Sponge.absorbL_length _ _ (result_length _ _ _ _ _ _ _)
  have hk67 : (pkSt seed sk layer tree ty kp 67).2 < 136 :=
    Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))
  have hkk : (BitVec.ofNat 64 (pkSt seed sk layer tree ty kp 67).2).toNat =
      (pkSt seed sk layer tree ty kp 67).2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hs3 : s3.sp = s1.sp := by rw [hsp3, hsp2]
  have hbytes : wotsPk seed sk layer tree ty kp =
      Sponge.finishRef (pkSt seed sk layer tree ty kp 67).1 (pkSt seed sk layer tree ty kp 67).2 32 := by
    rw [wotsPk, Sponge.shake256_eq, Sponge.absorbL_append]
  generalize hPS : pkSt seed sk layer tree ty kp 67 = PS at *
  rw [hsp2, m304]
  wp_reframe [memRegion (s1.sp + 304#64) 32]
  refine sepWP_mem32 fun z0 z1 z2 z3 => ?_
  refine SepWP.weaken_pre ?_ (wfin2 hmc s3 PS.1 hA67 (BitVec.ofNat 64 PS.2) (by rw [hkk]; exact hk67)
    z0 z1 z2 z3
    (memRegion (s1.sp + 240#64) 32 ∗ memRegion (s1.sp + 272#64) 28 ∗
     memRegion (s1.sp + 336#64) 176 ∗ memRegion (s1.sp + 720#64) 32 ∗
     ((s1.sp + 16#64) ↦₆₄ skp) ∗ ((s1.sp + 28#64) ↦₃₂ ty) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
     Tables ∗ stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 496 ∗
     SV ∗ memRegion out 32 ∗ ((s1.sp + 8#64) ↦₆₄ out) ∗ Cells adrsp tree layer ty kp w2 w3 ∗
     memRegion s1.sp 8 ∗ memRegion (s1.sp + 24#64) 4 ∗ memRegion (s1.sp + 300#64) 4)
    _ _ hpc3 hrun3 hal3 ?_)
  · rw [hs3, ← sponge_bytes _ _ hA67, f1008, f512,
      show s1.sp + 32#64 + 200#64 = s1.sp + 232#64 from by rw [BitVec.add_assoc]; rfl]
    sep_entail
  intro s4 hpc4 hrun4 hal4 hsp4 hx194 hk4
  rw [hkk, hs3]
  have hs4 : s4.sp = s1.sp := by rw [hsp4, hs3]
  have hA2 : (Ref.keccakF (Sponge.pad PS.1 PS.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA67])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ :
      ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad PS.1 PS.2) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad PS.1 PS.2), hA2 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht21 : t.length = 21 := by rw [hlt] at hA2; simpa using hA2
  have hbytes' : wotsPk seed sk layer tree ty kp =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
    rw [hbytes]
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash32.tbyte0, Thash32.tshift_ext]
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  refine sepWP_of_pre_eq ?_ (fsq s4 (s1.sp + 512#64) l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((s1.sp + 544#64) ↦₆₄* t) ∗ ((s1.sp + 712#64) ↦₆₄ BitVec.ofNat 64 PS.2) ∗
     ((s1.sp + 32#64) ↦ₛ unpackL (PS.1 ++ [BitVec.ofNat 64 PS.2])) ∗ rc ∗ stackFrameAt s1.sp 176 ∗
     memRegion (s1.sp + 240#64) 32 ∗ memRegion (s1.sp + 272#64) 28 ∗
     memRegion (s1.sp + 336#64) 176 ∗ memRegion (s1.sp + 720#64) 32 ∗
     ((s1.sp + 16#64) ↦₆₄ skp) ∗ ((s1.sp + 28#64) ↦₃₂ ty) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
     Tables ∗ stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 496 ∗
     SV ∗ memRegion out 32 ∗ ((s1.sp + 8#64) ↦₆₄ out) ∗ Cells adrsp tree layer ty kp w2 w3 ∗
     memRegion s1.sp 8 ∗ memRegion (s1.sp + 24#64) 4 ∗ memRegion (s1.sp + 300#64) 4)
    _ _ hpc4 hrun4 hal4 (by rw [hx194, hs3]) ?_)
  · rw [hs4, ← cells32R]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31 hpc5 hrun5 hal5 hsp5 hk5
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31
  rw [← cells32R, hs4]
  have hs5 : s5.sp = s1.sp := by rw [hsp5, hs4]
  try rw [show s1.sp + 312#64 = s1.sp + 304#64 + 8#64 from by bv_omega,
    show s1.sp + 320#64 = s1.sp + 304#64 + 16#64 from by bv_omega,
    show s1.sp + 328#64 = s1.sp + 304#64 + 24#64 from by bv_omega]
  wp_reframe [(s1.sp + 304#64) ↦₆₄ l0, (s1.sp + 304#64 + 8#64) ↦₆₄ l1,
    (s1.sp + 304#64 + 16#64) ↦₆₄ l2, (s1.sp + 304#64 + 24#64) ↦₆₄ l3]
  rw [← words4, ← hbytes']
  wp_reframe [(s1.sp + 512#64) ↦₆₄ l0, (s1.sp + 520#64) ↦₆₄ l1, (s1.sp + 528#64) ↦₆₄ l2,
    (s1.sp + 536#64) ↦₆₄ l3, (s1.sp + 544#64) ↦₆₄* t, (s1.sp + 712#64) ↦₆₄ BitVec.ofNat 64 PS.2]
  rw [sponge512 _ _ _ _ _ _ _ ht21]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht21])) ?_
  wp_reframe [(s1.sp + 32#64) ↦ₛ unpackL (PS.1 ++ [BitVec.ofNat 64 PS.2])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA67])) ?_
  wp_reframe [(s1.sp + 16#64) ↦₆₄ skp, memRegion (s1.sp + 24#64) 4, (s1.sp + 28#64) ↦₃₂ ty]
  refine atom_weaken (m16w _ _ _) ?_
  have hpk32 : (wotsPk seed sk layer tree ty kp).length = 32 := by simp [wotsPk]
  rw [← hSV, ← e]
  refine SepWP.weaken_pre ?_ (wepi hmc s5 out (wotsPk seed sk layer tree ty kp) hpk32
    (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
    (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
    (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5))
    (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
    ((seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Cells adrsp tree layer ty kp w2 w3 ∗ Tables ∗ rc ∗
     stackFrameAt s1.sp 176 ∗ stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 496 ∗
     memRegion s1.sp 8 ∗ memRegion (s1.sp + 16#64) 16 ∗ memRegion (s1.sp + 32#64) 208 ∗
     memRegion (s1.sp + 240#64) 32 ∗ memRegion (s1.sp + 272#64) 28 ∗
     memRegion (s1.sp + 300#64) 4 ∗ memRegion (s1.sp + 336#64) 176 ∗
     memRegion (s1.sp + 512#64) 208 ∗ memRegion (s1.sp + 720#64) 32)
    _ hpc5 hrun5 hal5 ?_)
  · rw [hs5]; sep_entail
  intro s6 hpc6 hrun6 hsp6 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv6
  refine ⟨fun hmf => ?_, by rw [hsp6, hs5, e], r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
    by rw [hv6, hk5.2.2, hk4.2.2, hv3, hv2, hk1.2.2]⟩
  simp only [wots32Spec]
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  rw [hs5, e]
  refine Entails.trans (sepConj_mono_left (saved_frame _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
  rw [show (1856 : Nat) = 96 + (752 + 1008) from rfl,
    stackFrameAt_split s0.sp 96 _ (by omega), stackFrameAt_split _ 752 _ (by omega),
    stackFrameAt_eq_memRegion _ 752,
    show s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 752 = s1.sp from by rw [hsp1]; bv_omega,
    f1008, f512]
  sep_frame_apply entails_frame_left (final752 s1.sp out _ hpk32)
  sep_entail

end Harness.Shake.Wots32
