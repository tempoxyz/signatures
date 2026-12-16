/-
`xmss_node::<16>`'s frame: the prologue (`0x22507c`, saves and the branch on `z`) and the
epilogue (`0x2254d4`, restores and `ret`), and the `.rodata` word the recursive case loads.
-/
import Harness.Shake.Xmss16Wots
import Harness.Shake.ThashPair16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16

namespace Harness.Shake.Xmss16

arm64_proof_prelude

/-- The word at `0x2001c8`: the low half is `TREE` (2), the high half key pair 0. -/
abbrev TreeTyp : SepProp := (0x2001c8#64 ↦₆₄ᵣ 2#64)

open ProofLib.ProgramReflection in
/-- The word is the ELF's (`.rodata` at file offset `0x1c8`, address `0x2001c8`). -/
theorem treeTyp_eq_elf : (Harness.elfBytes.drop 0x1c8).take 8 = unpack64 2#64 := by
  rfl_kernel

theorem cbz_cond (v : BitVec 32) : ((BitVec.zeroExtend 64 v == 0#64) = true) = (v = 0#32) := by
  apply propext
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    have := v.isLt
    simp at h1 ⊢
    omega
  · intro h; subst h; rfl

/-- `bfi w2, w21, #1, #31` on `w2 = 1`: the right child's index. -/
theorem bfi_eq (v : BitVec 64) :
    BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (1#64 ||| (BitVec.setWidth 64 (BitVec.setWidth 32 v) &&& 2147483647#64) <<< 1))) =
    (BitVec.truncate 32 v <<< 1) ||| 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_one]
  by_cases h0 : j = 0
  · simp [h0]
  · have hc : (2147483647#32).getLsbD (j - 1) = true := by
      rw [show (2147483647#32) = BitVec.ofNat 32 (2 ^ 31 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      simp; omega
    simp [h0, hc, hj, show j - 1 < 32 by omega]

/-- The twelve registers the prologue saves, below the entry `sp`. -/
abbrev Saved (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) : SepProp :=
  ((sp - 96#64) ↦₆₄ x29) ∗ ((sp - 88#64) ↦₆₄ x30) ∗ ((sp - 80#64) ↦₆₄ x28) ∗
  ((sp - 72#64) ↦₆₄ x27) ∗ ((sp - 64#64) ↦₆₄ x26) ∗ ((sp - 56#64) ↦₆₄ x25) ∗
  ((sp - 48#64) ↦₆₄ x24) ∗ ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗
  ((sp - 24#64) ↦₆₄ x21) ∗ ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

/-- The prologue: save, open the 784-byte frame, move the arguments, branch on `w3`. -/
theorem xpro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c1d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 3#5)).truncate 32 = 0#32 then 0x22c2b0#64 else 0x22c20c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 880#64 →
      s'.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 0#5) →
      s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      (s'.readReg64 (.gpr 21#5)).truncate 32 = (s.readReg64 (.gpr 2#5)).truncate 32 →
      s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 4#5) →
      s'.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 5#5) →
      (s'.readReg64 (.gpr 22#5)).truncate 32 = (s.readReg64 (.gpr 6#5)).truncate 32 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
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
  have hcode := xmss16_hasCode
  wp_sym_steps 13
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp only [wp_norm, cbz_cond]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  all_goals simp [wp_norm]

/-- The epilogue: close the frame, restore, return. -/
theorem xepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c290#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 880#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 880#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 880#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xmss16_hasCode
  have hS : Saved (s.sp + 880#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 784#64) ↦₆₄ x29) ∗ ((s.sp + 792#64) ↦₆₄ x30) ∗ ((s.sp + 800#64) ↦₆₄ x28) ∗ ((s.sp + 808#64) ↦₆₄ x27) ∗ ((s.sp + 816#64) ↦₆₄ x26) ∗ ((s.sp + 824#64) ↦₆₄ x25) ∗ ((s.sp + 832#64) ↦₆₄ x24) ∗ ((s.sp + 840#64) ↦₆₄ x23) ∗ ((s.sp + 848#64) ↦₆₄ x22) ∗ ((s.sp + 856#64) ↦₆₄ x21) ∗ ((s.sp + 864#64) ↦₆₄ x20) ∗ ((s.sp + 872#64) ↦₆₄ x19)) := by
    simp only [Saved, sepConj_assoc]
    rw [show s.sp + 880#64 - 96#64 = s.sp + 784#64 from by bv_omega, show s.sp + 880#64 - 88#64 = s.sp + 792#64 from by bv_omega, show s.sp + 880#64 - 80#64 = s.sp + 800#64 from by bv_omega, show s.sp + 880#64 - 72#64 = s.sp + 808#64 from by bv_omega, show s.sp + 880#64 - 64#64 = s.sp + 816#64 from by bv_omega, show s.sp + 880#64 - 56#64 = s.sp + 824#64 from by bv_omega, show s.sp + 880#64 - 48#64 = s.sp + 832#64 from by bv_omega, show s.sp + 880#64 - 40#64 = s.sp + 840#64 from by bv_omega, show s.sp + 880#64 - 32#64 = s.sp + 848#64 from by bv_omega, show s.sp + 880#64 - 24#64 = s.sp + 856#64 from by bv_omega, show s.sp + 880#64 - 16#64 = s.sp + 864#64 from by bv_omega, show s.sp + 880#64 - 8#64 = s.sp + 872#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals simp [wp_norm, hrun]

/-- The WOTS+ public key the leaf computes: `T_len` of the 35 chain ends. -/
abbrev wotsH (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) :
    List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 1#32 i 0#32 0#32).bytes ++ tmpL seed sk layer tree i 35) 16

/-- The node `xmss_node::<16>` computes at height `z`, index `i`. -/
def xmssH (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) :
    Nat → BitVec 32 → List (BitVec 8)
  | 0, i => wotsH seed sk layer tree i
  | z + 1, i => Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 (BitVec.ofNat 32 (z + 1)) i).bytes ++
      xmssH seed sk layer tree z (i <<< 1) ++ xmssH seed sk layer tree z ((i <<< 1) ||| 1#32)) 16

theorem xmssH_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (z : Nat)
    (i : BitVec 32) : (xmssH seed sk layer tree z i).length = 16 := by
  cases z <;> simp only [xmssH, wotsH, Spec.shake256_length]

/-- The stack a call at height `z` uses below its entry `sp`: 880 bytes a level, and
`thash_pair`'s 1008 under the lowest. -/
abbrev frameN (z : Nat) : Nat := 880 * (z + 1) + 1008

/-- `xmss_node::<16>(out, sk_seed, i, z, pk_seed, tree, layer)`. -/
def xmss16Spec (z : Nat) : Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32) where
  pre := fun (out, skp, seedp, sk, seed, layer, tree, i) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = skp ∧
      (s0.readReg64 (.gpr 2#5)).truncate 32 = i ∧
      (s0.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z ∧
      s0.readReg64 (.gpr 4#5) = seedp ∧ s0.readReg64 (.gpr 5#5) = tree ∧
      (s0.readReg64 (.gpr 6#5)).truncate 32 = layer ∧ seed.length = 16 ∧ sk.length = 16 ∧
      z < 32⌝ ∗
    memRegion out 16 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗
    stackFrameAt s0.sp (frameN z)
  post := fun (out, skp, seedp, sk, seed, layer, tree, i) s0 _ =>
    (out ↦ₛ xmssH seed sk layer tree z i) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
    Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt s0.sp (frameN z)

theorem call_xmss16 (z : Nat) (h : subroutine_ok Harness.Text.textProg 0x22c1d8#64 (xmss16Spec z))
    (s : State) (out skp seedp : BitVec 64) (sk seed : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (i : BitVec 32) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (hz : z < 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c1d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z)
    (hx4 : s.readReg64 (.gpr 4#5) = seedp) (hx5 : s.readReg64 (.gpr 5#5) = tree)
    (hx6 : (s.readReg64 (.gpr 6#5)).truncate 32 = layer)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ xmssH seed sk layer tree z i) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
         Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗
        rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seedp, sk, seed, layer, tree, i)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [xmss16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hseed, hsk, hz⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [xmss16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [xmss16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [xmss16Spec, sepConj_assoc]

theorem call_pair16 (h : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec)
    (s : State) (out src a ap bp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (va vb : List (BitVec 8))
    (hva : va.length = 16) (hvb : vb.length = 16) (sp : BitVec 64)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hsp : s.sp = sp) (hpc : s.pc = 0x22cbe0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = ap) (hx4 : s.readReg64 (.gpr 4#5) = bp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ va ++ vb) 16) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (ap ↦ₛ va) ∗ (bp ↦ₛ vb) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (ap ↦ₛ va) ∗
        (bp ↦ₛ vb) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt sp 1008 ∗ F) post := by
  subst hsp
  refine SepWP.call_subroutine_frame h
    (x := (out, src, a, ap, bp, seed, layer, tree, typ, kp, w2, w3, va, vb)) (F := F) hpc hrun hal
    hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [ThashPair16.thashPair16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hseed, hva, hvb⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [ThashPair16.thashPair16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [ThashPair16.thashPair16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [ThashPair16.thashPair16Spec, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The recursive case (`z + 1`): the two children into `sp + 112` and `sp + 368`, then
`thash_pair` into `out`. -/
theorem xrec (z : Nat) (hz : z + 1 < 32)
    (ih : subroutine_ok Harness.Text.textProg 0x22c1d8#64 (xmss16Spec z))
    (hp : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c20c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 (z + 1))
    (hnext : ∀ s' : State, s'.pc = 0x22c290#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((s.readReg64 (.gpr 24#5) ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) (z + 1) ((s.readReg64 (.gpr 21#5)).truncate 32)) ∗
         ((s.sp + 112#64) ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) z ((s.readReg64 (.gpr 21#5)).truncate 32 <<< 1)) ∗
         ((s.sp + 368#64) ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) z (((s.readReg64 (.gpr 21#5)).truncate 32 <<< 1) ||| 1#32)) ∗
         At (s.sp + 576#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 2#32
           0#32 (BitVec.ofNat 32 (z + 1)) ((s.readReg64 (.gpr 21#5)).truncate 32) ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗
         Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 24#5)) 16 ∗ memRegion (s.sp + 112#64) 16 ∗
       memRegion (s.sp + 368#64) 16 ∗ Cells (s.sp + 576#64) o0 o1 o2 o3 o4 o5 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗
       Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post := by
  have hcode := xmss16_hasCode
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (call_xmss16 z ih _ (s.sp + 112#64) (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 20#5)) sk seed ((s.readReg64 (.gpr 22#5)).truncate 32)
    (s.readReg64 (.gpr 23#5)) ((s.readReg64 (.gpr 21#5)).truncate 32 <<< 1) hseed hsk (by omega)
    (memRegion (s.readReg64 (.gpr 24#5)) 16 ∗ memRegion (s.sp + 368#64) 16 ∗
      Cells (s.sp + 576#64) o0 o1 o2 o3 o4 o5 ∗ F)
    0x22c230#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    all_goals omega
  · simp only [wp_norm]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (call_xmss16 z ih _ (s.sp + 368#64) (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 20#5)) sk seed ((s.readReg64 (.gpr 22#5)).truncate 32)
    (s.readReg64 (.gpr 23#5)) (((s.readReg64 (.gpr 21#5)).truncate 32 <<< 1) ||| 1#32) hseed hsk
    (by omega)
    ((s.sp + 112#64) ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32)
        (s.readReg64 (.gpr 23#5)) z ((s.readReg64 (.gpr 21#5)).truncate 32 <<< 1) ∗
      memRegion (s.readReg64 (.gpr 24#5)) 16 ∗ Cells (s.sp + 576#64) o0 o1 o2 o3 o4 o5 ∗ F)
    0x22c254#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm]
  · simp [wp_norm, hsp1]
  · simp [wp_norm, c25]
  · simp only [wp_norm, c21]; exact bfi_eq _
  · simp only [wp_norm, c19]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · simp [wp_norm, c20]
  · simp [wp_norm, c23]
  · simp [wp_norm, c22]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  simp only [wp_norm]
  simp only [Cells, TreeTyp, hsp1]
  rw [show frameN z = 1008 + 880 * (z + 1) from by simp only [frameN]; omega,
    stackFrameAt_split s.sp 1008 _ (by omega)]
  wp_sym_steps 15
  refine sepWP_of_pre_eq ?_ (call_pair16 hp _ (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 20#5))
    (s.sp + 576#64) (s.sp + 112#64) (s.sp + 368#64) seed hseed ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 2#32 0#32
    (BitVec.ofNat 32 (z + 1)) ((s.readReg64 (.gpr 21#5)).truncate 32) (xmssH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) z (((s.readReg64 (.gpr 21#5)).truncate 32) <<< 1)) (xmssH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) z ((((s.readReg64 (.gpr 21#5)).truncate 32) <<< 1) ||| 1#32))
    (xmssH_length _ _ _ _ _ _) (xmssH_length _ _ _ _ _ _) s.sp
    ((s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ (0x2001c8#64 ↦₆₄ᵣ 2#64) ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 1008) (880 * (z + 1)) ∗ F)
    0x22c290#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [c23, At, BitVec.add_assoc, BitVec.reduceAdd]
    rw [show s.sp + 588#64 = s.sp + 584#64 + 4#64 from by bv_omega, merge32R]
    ac_rfl
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm, hsp2, hsp1] using hal2
  · simp [wp_norm]
  · simp [wp_norm, d24, c24]
  · simp [wp_norm, d20, c20]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s3 hpc3 hrun3 hal3 hsp3 hcs3
  obtain ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, efp, ev⟩ := hcs3
  simp only [wp_norm] at hsp3 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 efp ev
  refine sepWP_of_pre_eq ?_ (hnext s3 ?_ ?_ ?_ ?_ ?_)
  · simp only [xmssH, TreeTyp, At, BitVec.add_assoc, BitVec.reduceAdd]
    try simp only [BitVec.or_comm (1#32)]
    rw [show frameN z = 1008 + 880 * (z + 1) from by simp only [frameN]; omega,
      stackFrameAt_split s.sp 1008 _ (by omega)]
    ac_rfl
  · exact hpc3
  · exact hrun3
  · exact hal3
  · rw [hsp3, hsp2, hsp1]
  · rw [ev, dv, cv]

end Harness.Shake.Xmss16
