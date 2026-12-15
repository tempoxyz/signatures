/-
`xmss32_ok`: `xmss_node::<32>` (`0x231414`) at height `z` writes `xmssH … z i` to `out`, by
induction on `z`. Unlike `<16>`/`<24>`, the leaf is an out-of-line call to `wots_pk_gen::<32>`
(`Wots32.wots_main`); the frame is 160 bytes: the two children at `sp`, `sp + 32`, the address
at `sp + 64`, eight saves at `sp + 96`.
-/
import Harness.Shake.Wots32Leaf
import Harness.Shake.ThashPair32Ok
import Harness.Shake.Xmss32Code
import Harness.Shake.Xmss16Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  TreeTyp cbz_cond bfi_eq)

namespace Harness.Shake.Xmss32

arm64_proof_prelude

/-- The node `xmss_node::<32>` computes at height `z`, index `i`. -/
def xmssH (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) :
    Nat → BitVec 32 → List (BitVec 8)
  | 0, i => Wots32.wotsPk seed sk layer tree 0#32 i
  | z + 1, i => Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 (BitVec.ofNat 32 (z + 1)) i).bytes ++
      xmssH seed sk layer tree z (i <<< 1) ++ xmssH seed sk layer tree z ((i <<< 1) ||| 1#32)) 32

theorem xmssH_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (z : Nat)
    (i : BitVec 32) : (xmssH seed sk layer tree z i).length = 32 := by
  cases z <;> simp only [xmssH, Wots32.wotsPk, Spec.shake256_length]

/-- The stack a call at height `z` uses below its entry `sp`: 160 bytes a level, and
`wots_pk_gen`'s 1856 under the lowest. -/
abbrev frameN (z : Nat) : Nat := 160 * (z + 1) + 1856

/-- `xmss_node::<32>(out, sk_seed, i, z, pk_seed, tree, layer)`. -/
def xmss32Spec (z : Nat) : Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32) where
  pre := fun (out, skp, seedp, sk, seed, layer, tree, i) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = skp ∧
      (s0.readReg64 (.gpr 2#5)).truncate 32 = i ∧
      (s0.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z ∧
      s0.readReg64 (.gpr 4#5) = seedp ∧ s0.readReg64 (.gpr 5#5) = tree ∧
      (s0.readReg64 (.gpr 6#5)).truncate 32 = layer ∧ seed.length = 32 ∧ sk.length = 32 ∧
      z < 32⌝ ∗
    memRegion out 32 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ TreeTyp ∗ rc ∗
    stackFrameAt s0.sp (frameN z)
  post := fun (out, skp, seedp, sk, seed, layer, tree, i) s0 _ =>
    (out ↦ₛ xmssH seed sk layer tree z i) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
    TreeTyp ∗ rc ∗ stackFrameAt s0.sp (frameN z)

/-- The eight saves, below the caller's `sp`. -/
abbrev Sv (sp x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ x30) ∗ ((sp - 56#64) ↦₆₄ x25) ∗ ((sp - 48#64) ↦₆₄ x24) ∗
  ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗ ((sp - 24#64) ↦₆₄ x21) ∗
  ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

theorem sv_words (sp x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64) :
    ((sp - 64#64) ↦₆₄* [x30, x25, x24, x23, x22, x21, x20, x19]) =
      Sv sp x19 x20 x21 x22 x23 x24 x25 x30 := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]
  rw [show sp - 64#64 + 8#64 = sp - 56#64 from by bv_omega,
    show sp - 64#64 + 16#64 = sp - 48#64 from by bv_omega,
    show sp - 64#64 + 24#64 = sp - 40#64 from by bv_omega,
    show sp - 64#64 + 32#64 = sp - 32#64 from by bv_omega,
    show sp - 64#64 + 40#64 = sp - 24#64 from by bv_omega,
    show sp - 64#64 + 48#64 = sp - 16#64 from by bv_omega,
    show sp - 64#64 + 56#64 = sp - 8#64 from by bv_omega]

theorem sv_frame (sp x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64) :
    Sv sp x19 x20 x21 x22 x23 x24 x25 x30 ⊢ stackFrameAt sp 64 := by
  rw [show stackFrameAt sp 64 = _ from stackFrameAt_eq_exists_pointsToWords64 sp 8]
  refine Entails.trans ?_ (Entails.sepExists_intro
    (P := fun ws => ⌜ws.length = 8⌝ ∗ ((sp - BitVec.ofNat 64 (8 * 8)) ↦₆₄* ws))
    [x30, x25, x24, x23, x22, x21, x20, x19])
  refine Entails.pure_right rfl (Entails.of_eq ?_)
  rw [show sp - BitVec.ofNat 64 (8 * 8) = sp - 64#64 from rfl, sv_words]

/-- The prologue: open the frame, save eight registers, branch on `w3`. -/
theorem xpro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231414#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 3#5)).truncate 32 = 0#32 then 0x2314cc#64 else 0x23142c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 160#64 →
      KeepRegs [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5,
        26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (Sv s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 30#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 64#64) ↦₆₄ w0) ∗ ((s.sp - 56#64) ↦₆₄ w1) ∗ ((s.sp - 48#64) ↦₆₄ w2) ∗
       ((s.sp - 40#64) ↦₆₄ w3) ∗ ((s.sp - 32#64) ↦₆₄ w4) ∗ ((s.sp - 24#64) ↦₆₄ w5) ∗
       ((s.sp - 16#64) ↦₆₄ w6) ∗ ((s.sp - 8#64) ↦₆₄ w7) ∗ F) post := by
  have hcode := xmss32_hasCode
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm, Sv, sepConj_assoc]
  · simp only [wp_norm, cbz_cond]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- The epilogue (at `0x2314b4` or `0x2314e8`): restore, close the frame, return. -/
theorem xepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2314b4#64 ∨ s.pc = 0x2314e8#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 160#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → KeepRegs [26#5, 27#5, 28#5] s s' →
      post s' (Sv (s.sp + 160#64) x19 x20 x21 x22 x23 x24 x25 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Sv (s.sp + 160#64) x19 x20 x21 x22 x23 x24 x25 x30 ∗ F) post := by
  have hcode := xmss32_hasCode
  have hS : Sv (s.sp + 160#64) x19 x20 x21 x22 x23 x24 x25 x30 =
      (((s.sp + 96#64) ↦₆₄ x30) ∗ ((s.sp + 104#64) ↦₆₄ x25) ∗ ((s.sp + 112#64) ↦₆₄ x24) ∗
       ((s.sp + 120#64) ↦₆₄ x23) ∗ ((s.sp + 128#64) ↦₆₄ x22) ∗ ((s.sp + 136#64) ↦₆₄ x21) ∗
       ((s.sp + 144#64) ↦₆₄ x20) ∗ ((s.sp + 152#64) ↦₆₄ x19)) := by
    simp only [Sv]
    rw [show s.sp + 160#64 - 64#64 = s.sp + 96#64 from by bv_omega,
      show s.sp + 160#64 - 56#64 = s.sp + 104#64 from by bv_omega,
      show s.sp + 160#64 - 48#64 = s.sp + 112#64 from by bv_omega,
      show s.sp + 160#64 - 40#64 = s.sp + 120#64 from by bv_omega,
      show s.sp + 160#64 - 32#64 = s.sp + 128#64 from by bv_omega,
      show s.sp + 160#64 - 24#64 = s.sp + 136#64 from by bv_omega,
      show s.sp + 160#64 - 16#64 = s.sp + 144#64 from by bv_omega,
      show s.sp + 160#64 - 8#64 = s.sp + 152#64 from by bv_omega]
  rw [hS]
  rcases hpc with hpc | hpc
  all_goals
    wp_sym_steps 6
    refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
    refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
    · rw [hS]; try ac_rfl
    all_goals first
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with h | h | h <;> subst h <;> simp [wp_norm])
      | simp [wp_norm, hrun]

theorem call_wots32 (h : subroutine_ok Harness.Text.textProg 0x231d5c#64 Wots32.wots32Spec)
    (s : State) (out skp seedp adrsp : BitVec 64) (sk seed : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (ty kp w2 w3 : BitVec 32) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231d5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : s.readReg64 (.gpr 2#5) = seedp)
    (hx3 : s.readReg64 (.gpr 3#5) = adrsp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Wots32.wotsPk seed sk layer tree ty kp) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
         Cells adrsp tree layer ty kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1856 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Cells adrsp tree layer ty kp w2 w3 ∗
        Tables ∗ rc ∗ stackFrameAt s.sp 1856 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3)) (F := F) hpc hrun hal
    hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Wots32.wots32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hseed, hsk⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Wots32.wots32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Wots32.wots32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Wots32.wots32Spec, sepConj_assoc]

theorem call_xmss32 (z : Nat) (h : subroutine_ok Harness.Text.textProg 0x231414#64 (xmss32Spec z))
    (s : State) (out skp seedp : BitVec 64) (sk seed : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (i : BitVec 32) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (hz : z < 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231414#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z)
    (hx4 : s.readReg64 (.gpr 4#5) = seedp) (hx5 : s.readReg64 (.gpr 5#5) = tree)
    (hx6 : (s.readReg64 (.gpr 6#5)).truncate 32 = layer)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ xmssH seed sk layer tree z i) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
         TreeTyp ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ TreeTyp ∗
        rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seedp, sk, seed, layer, tree, i)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [xmss32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hseed, hsk, hz⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [xmss32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [xmss32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [xmss32Spec, sepConj_assoc]

theorem call_pair32 (h : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (s : State) (out src a ap bp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (va vb : List (BitVec 8))
    (hva : va.length = 32) (hvb : vb.length = 32) (sp : BitVec 64)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hsp : s.sp = sp) (hpc : s.pc = 0x231b90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = ap) (hx4 : s.readReg64 (.gpr 4#5) = bp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ va ++ vb) 32) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (ap ↦ₛ va) ∗ (bp ↦ₛ vb) ∗ Tables ∗
         rc ∗ stackFrameAt sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (ap ↦ₛ va) ∗
        (bp ↦ₛ vb) ∗ Tables ∗ rc ∗ stackFrameAt sp 1024 ∗ F) post := by
  subst hsp
  refine SepWP.call_subroutine_frame h
    (x := (out, src, a, ap, bp, seed, layer, tree, typ, kp, w2, w3, va, vb)) (F := F) hpc hrun hal
    hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [ThashPair32.thashPair32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hseed, hva, hvb⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [ThashPair32.thashPair32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [ThashPair32.thashPair32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [ThashPair32.thashPair32Spec, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The leaf (`z = 0`): the address `(layer, tree, WOTS_HASH, i, 0, 0)` at `sp + 64`, then
`wots_pk_gen::<32>` into `out`. -/
theorem leafc (hw : subroutine_ok Harness.Text.textProg 0x231d5c#64 Wots32.wots32Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2314cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x2314e8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((s.readReg64 (.gpr 0#5) ↦ₛ Wots32.wotsPk seed sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) 0#32 ((s.readReg64 (.gpr 2#5)).truncate 32)) ∗
         (s.readReg64 (.gpr 4#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗
         Cells (s.sp + 64#64) (s.readReg64 (.gpr 5#5)) ((s.readReg64 (.gpr 6#5)).truncate 32) 0#32
           ((s.readReg64 (.gpr 2#5)).truncate 32) 0#32 0#32 ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 1856 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 0#5)) 32 ∗ (s.readReg64 (.gpr 4#5) ↦ₛ seed) ∗
       (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Cells (s.sp + 64#64) o0 o1 o2 o3 o4 o5 ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 1856 ∗ F) post := by
  have hcode := xmss32_hasCode
  simp only [Cells]
  wp_sym_steps 7
  refine sepWP_of_pre_eq ?_ (call_wots32 hw _ (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 4#5)) (s.sp + 64#64) sk seed ((s.readReg64 (.gpr 6#5)).truncate 32)
    (s.readReg64 (.gpr 5#5)) 0#32 ((s.readReg64 (.gpr 2#5)).truncate 32) 0#32 0#32 hseed hsk F
    0x2314e8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Cells]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm, hspf]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst h <;> simp [c26, c27, c28]
  · simp [cfp]
  · simp [cv]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The recursive case (`z + 1`): the two children into `sp` and `sp + 32`, then `thash_pair`
into `out` under `(layer, tree, TREE, 0, z + 1, i)` at `sp + 64`. -/
theorem xrec (z : Nat) (hz : z + 1 < 32)
    (ih : subroutine_ok Harness.Text.textProg 0x231414#64 (xmss32Spec z))
    (hp : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23142c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 (z + 1))
    (hnext : ∀ s' : State, s'.pc = 0x2314b4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((s.readReg64 (.gpr 0#5) ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) (z + 1) ((s.readReg64 (.gpr 2#5)).truncate 32)) ∗
         (s.sp ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) z ((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1)) ∗
         ((s.sp + 32#64) ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) z (((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1) ||| 1#32)) ∗
         At (s.sp + 64#64) ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) 2#32
           0#32 (BitVec.ofNat 32 (z + 1)) ((s.readReg64 (.gpr 2#5)).truncate 32) ∗
         (s.readReg64 (.gpr 4#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗
         TreeTyp ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 0#5)) 32 ∗ memRegion s.sp 32 ∗
       memRegion (s.sp + 32#64) 32 ∗ Cells (s.sp + 64#64) o0 o1 o2 o3 o4 o5 ∗
       (s.readReg64 (.gpr 4#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗
       TreeTyp ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post := by
  have hcode := xmss32_hasCode
  have hz3 : (s.readReg64 (.gpr 3#5)).toNat % 4294967296 = z + 1 := by
    have := congrArg BitVec.toNat hx3
    simp at this
    omega
  wp_sym_steps 12
  refine sepWP_of_pre_eq ?_ (call_xmss32 z ih _ s.sp (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 4#5)) sk seed ((s.readReg64 (.gpr 6#5)).truncate 32)
    (s.readReg64 (.gpr 5#5)) ((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1) hseed hsk (by omega)
    (memRegion (s.readReg64 (.gpr 0#5)) 32 ∗ memRegion (s.sp + 32#64) 32 ∗
      Cells (s.sp + 64#64) o0 o1 o2 o3 o4 o5 ∗ F)
    0x23145c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  refine sepWP_of_pre_eq ?_ (call_xmss32 z ih _ (s.sp + 32#64) (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 4#5)) sk seed ((s.readReg64 (.gpr 6#5)).truncate 32)
    (s.readReg64 (.gpr 5#5)) (((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1) ||| 1#32) hseed hsk
    (by omega)
    ((s.sp ↦ₛ xmssH seed sk ((s.readReg64 (.gpr 6#5)).truncate 32)
        (s.readReg64 (.gpr 5#5)) z ((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1)) ∗
      memRegion (s.readReg64 (.gpr 0#5)) 32 ∗ Cells (s.sp + 64#64) o0 o1 o2 o3 o4 o5 ∗ F)
    0x231480#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm]
  · simp [wp_norm, hsp1]
  · simp [wp_norm, c20]
  · simp only [wp_norm, c25]
    first | exact bfi_eq _ | (rw [bfi_eq]; simp)
  · simp only [wp_norm, c24]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · simp [wp_norm, c21]
  · simp [wp_norm, c22]
  · simp [wp_norm, c23]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  simp only [wp_norm]
  simp only [Cells, TreeTyp, hsp1]
  rw [show frameN z = 1024 + (160 * (z + 1) + 832) from by simp only [frameN]; omega,
    stackFrameAt_split s.sp 1024 _ (by omega)]
  wp_sym_steps 13
  refine sepWP_of_pre_eq ?_ (call_pair32 hp _ (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 4#5))
    (s.sp + 64#64) s.sp (s.sp + 32#64) seed hseed ((s.readReg64 (.gpr 6#5)).truncate 32)
    (s.readReg64 (.gpr 5#5)) 2#32 0#32 (BitVec.ofNat 32 (z + 1))
    ((s.readReg64 (.gpr 2#5)).truncate 32)
    (xmssH seed sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) z
      ((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1))
    (xmssH seed sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) z
      (((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1) ||| 1#32))
    (xmssH_length _ _ _ _ _ _) (xmssH_length _ _ _ _ _ _) s.sp
    ((s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ (0x2001c8#64 ↦₆₄ᵣ 2#64) ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 1024) (160 * (z + 1) + 832) ∗ F)
    0x2314b4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, d19, d21, d22, d23, d24, d25, c19, c21, c22, c23, c24, c25, At,
      BitVec.add_assoc, BitVec.reduceAdd]
    rw [show s.sp + 76#64 = s.sp + 72#64 + 4#64 from by bv_omega, merge32R]
    try simp only [hx3]
    ac_rfl
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm, hsp2, hsp1] using hal2
  · simp [wp_norm]
  · simp [wp_norm, d19, c19]
  · simp [wp_norm, d21, c21]
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, hsp2, hsp1]
  intro s3 hpc3 hrun3 hal3 hsp3 hcs3
  obtain ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, efp, ev⟩ := hcs3
  simp only [wp_norm] at hsp3 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 efp ev
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [xmssH, TreeTyp, At, BitVec.add_assoc, BitVec.reduceAdd]
    try simp only [BitVec.or_comm (1#32)]
    rw [show frameN z = 1024 + (160 * (z + 1) + 832) from by simp only [frameN]; omega,
      stackFrameAt_split s.sp 1024 _ (by omega)]
    ac_rfl
  · simpa [wp_norm] using hpc3
  · simpa [wp_norm] using hrun3
  · unfold State.spAligned at *; simpa [wp_norm, hsp3, hsp2, hsp1] using hal3
  · simp [wp_norm, hsp3, hsp2, hsp1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst h <;> simp [wp_norm, e26, e27, e28, d26, d27, d28, c26, c27, c28]
  · simp [wp_norm, efp, dfp, cfp]
  · simp [wp_norm, ev, dv, cv]

theorem keep_get {rs : List (BitVec 5)} {a b : State} (h : KeepRegs rs a b) (r : BitVec 5)
    (hr : r ∈ rs) : b.readReg64 (.gpr r) = a.readReg64 (.gpr r) := h.1 r hr

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem node_ok (hw : subroutine_ok Harness.Text.textProg 0x231d5c#64 Wots32.wots32Spec)
    (hp : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec) (z : Nat)
    (ih : ∀ z', z = z' + 1 → subroutine_ok Harness.Text.textProg 0x231414#64 (xmss32Spec z')) :
    subroutine_ok Harness.Text.textProg 0x231414#64 (xmss32Spec z) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seedp, sk, seed, layer, tree, i⟩ R s0 hpc hrun hpre hal
  simp only [xmss32Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hseed, hsk, hz⟩, hm⟩ := hpre
  rw [show frameN z = 64 + (96 + (160 * z + 1856)) by simp only [frameN]; omega,
    stackFrameAt_split s0.sp 64 _ (by omega), stackFrameAt_split _ 96 _ (by omega),
    show stackFrameAt s0.sp 64 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 8,
    stackFrameAt_eq_memRegion _ 96] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 8⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 8)) ↦₆₄* ws) ∗ memRegion out 32 ∗ (seedp ↦ₛ seed) ∗
      (skp ↦ₛ sk) ∗ Tables ∗ TreeTyp ∗ rc ∗
      memRegion (s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 96) 96 ∗
      stackFrameAt (s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 96) (160 * z + 1856) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  have e160 : s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 96 = s0.sp - 160#64 := by bv_omega
  rw [show s0.sp - BitVec.ofNat 64 (8 * 8) = s0.sp - 64#64 from rfl, e160] at hm
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hm
  rw [show s0.sp - 64#64 + 8#64 = s0.sp - 56#64 from by bv_omega,
    show s0.sp - 64#64 + 16#64 = s0.sp - 48#64 from by bv_omega,
    show s0.sp - 64#64 + 24#64 = s0.sp - 40#64 from by bv_omega,
    show s0.sp - 64#64 + 32#64 = s0.sp - 32#64 from by bv_omega,
    show s0.sp - 64#64 + 40#64 = s0.sp - 24#64 from by bv_omega,
    show s0.sp - 64#64 + 48#64 = s0.sp - 16#64 from by bv_omega,
    show s0.sp - 64#64 + 56#64 = s0.sp - 8#64 from by bv_omega] at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((((s0.sp - 64#64) ↦₆₄ w0) ∗
    ((s0.sp - 56#64) ↦₆₄ w1) ∗ ((s0.sp - 48#64) ↦₆₄ w2) ∗ ((s0.sp - 40#64) ↦₆₄ w3) ∗
    ((s0.sp - 32#64) ↦₆₄ w4) ∗ ((s0.sp - 24#64) ↦₆₄ w5) ∗ ((s0.sp - 16#64) ↦₆₄ w6) ∗
    ((s0.sp - 8#64) ↦₆₄ w7) ∗
    (memRegion (s0.sp - 160#64) 96 ∗ memRegion out 32 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
      Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 160#64) (160 * z + 1856))) ∗ R))) hm, ?_⟩
  clear hm
  simp only [sepConj_assoc]
  refine xpro s0 w0 w1 w2 w3 w4 w5 w6 w7 _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  have r0 : s1.readReg64 (.gpr 0#5) = out := by rw [keep_get hk1 0#5 (by simp), hx0]
  have r1 : s1.readReg64 (.gpr 1#5) = skp := by rw [keep_get hk1 1#5 (by simp), hx1]
  have r2 : (s1.readReg64 (.gpr 2#5)).truncate 32 = i := by rw [keep_get hk1 2#5 (by simp), hx2]
  have r3 : (s1.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z := by
    rw [keep_get hk1 3#5 (by simp), hx3]
  have r4 : s1.readReg64 (.gpr 4#5) = seedp := by rw [keep_get hk1 4#5 (by simp), hx4]
  have r5 : s1.readReg64 (.gpr 5#5) = tree := by rw [keep_get hk1 5#5 (by simp), hx5]
  have r6 : (s1.readReg64 (.gpr 6#5)).truncate 32 = layer := by rw [keep_get hk1 6#5 (by simp), hx6]
  have e : s1.sp + 160#64 = s0.sp := by rw [hsp1]; bv_omega
  rw [← hsp1, show memRegion s1.sp 96 = memRegion s1.sp (32 + (32 + (28 + 4))) from rfl,
    memRegion_split s1.sp 32 _ (by decide), memRegion_split (s1.sp + 32#64) 32 _ (by decide),
    memRegion_split (s1.sp + 32#64 + 32#64) 28 4 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_reframe [memRegion (s1.sp + 64#64) 28]
  try simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  generalize hSV : Sv s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
    (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
    (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 30#5)) = SV
  have hfin : ∀ (s3 : State), s3.sp = s0.sp → KeepRegs [26#5, 27#5, 28#5] s1 s3 →
      s3.readReg64 (.gpr 19#5) = s0.readReg64 (.gpr 19#5) →
      s3.readReg64 (.gpr 20#5) = s0.readReg64 (.gpr 20#5) →
      s3.readReg64 (.gpr 21#5) = s0.readReg64 (.gpr 21#5) →
      s3.readReg64 (.gpr 22#5) = s0.readReg64 (.gpr 22#5) →
      s3.readReg64 (.gpr 23#5) = s0.readReg64 (.gpr 23#5) →
      s3.readReg64 (.gpr 24#5) = s0.readReg64 (.gpr 24#5) →
      s3.readReg64 (.gpr 25#5) = s0.readReg64 (.gpr 25#5) → CalleeSavedPreserved s0 s3 := by
    intro s3 _ hk r19 r20 r21 r22 r23 r24 r25
    exact ⟨r19, r20, r21, r22, r23, r24, r25,
      by rw [keep_get hk 26#5 (by simp), keep_get hk1 26#5 (by simp)],
      by rw [keep_get hk 27#5 (by simp), keep_get hk1 27#5 (by simp)],
      by rw [keep_get hk 28#5 (by simp), keep_get hk1 28#5 (by simp)],
      by rw [hk.2.1, hk1.2.1], by rw [hk.2.2, hk1.2.2]⟩
  cases z with
  | zero =>
    have hpc1' : s1.pc = 0x2314cc#64 := by rw [hpc1, hx3]; simp
    refine SepWP.weaken_pre ?_ (leafc hw s1 seed sk hseed hsk o0 o1 o2 o3 o4 o5
      (SV ∗ memRegion s1.sp 32 ∗ memRegion (s1.sp + 32#64) 32 ∗ memRegion (s1.sp + 92#64) 4 ∗
        TreeTyp) _ _ hpc1' hrun1 hal1 ?_)
    · subst hSV; rw [r0, r1, r4]; simp only [Nat.mul_zero, Nat.zero_add, Tables, Sv, TreeTyp]; sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have e2 : s2.sp + 160#64 = s0.sp := by rw [hsp2, e]
    refine SepWP.weaken_pre ?_ (xepi s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
      (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 30#5))
      ((s1.readReg64 (.gpr 0#5) ↦ₛ Wots32.wotsPk seed sk ((s1.readReg64 (.gpr 6#5)).truncate 32) (s1.readReg64 (.gpr 5#5)) 0#32 ((s1.readReg64 (.gpr 2#5)).truncate 32)) ∗
        (s1.readReg64 (.gpr 4#5) ↦ₛ seed) ∗ (s1.readReg64 (.gpr 1#5) ↦ₛ sk) ∗
        Cells (s1.sp + 64#64) (s1.readReg64 (.gpr 5#5)) ((s1.readReg64 (.gpr 6#5)).truncate 32) 0#32 ((s1.readReg64 (.gpr 2#5)).truncate 32) 0#32 0#32 ∗ Tables ∗ rc ∗ stackFrameAt s1.sp 1856 ∗
        memRegion s1.sp 32 ∗ memRegion (s1.sp + 32#64) 32 ∗ memRegion (s1.sp + 92#64) 4 ∗ TreeTyp) _
      (Or.inr hpc2) hrun2 hal2 ?_)
    · rw [e2, hSV]; first | exact Entails.of_eq (by ac_rfl) | sep_entail
    intro s3 hpc3 hrun3 hsp3 r19 r20 r21 r22 r23 r24 r25 hk3
    refine ⟨fun hmf => ?_, by rw [hsp3, e2],
      hfin s3 (by rw [hsp3, e2]) (hk2.trans hk3) r19 r20 r21 r22 r23 r24 r25⟩
    simp only [xmss32Spec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e2]
    refine Entails.trans (sepConj_mono_left (sv_frame _ _ _ _ _ _ _ _ _)) ?_
    rw [show frameN 0 = 64 + (96 + 1856) from rfl,
      stackFrameAt_split s0.sp 64 _ (by omega), stackFrameAt_split _ 96 _ (by omega),
      stackFrameAt_eq_memRegion _ 96,
      show s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 96 = s1.sp from by rw [hsp1]; bv_omega,
      show memRegion s1.sp 96 = memRegion s1.sp (32 + (32 + (28 + 4))) from rfl,
      memRegion_split s1.sp 32 _ (by decide), memRegion_split (s1.sp + 32#64) 32 _ (by decide),
      memRegion_split (s1.sp + 32#64 + 32#64) 28 4 (by decide)]
    simp only [r0, r1, r2, r4, r5, r6, BitVec.add_assoc, BitVec.reduceAdd, cells_at]
    sep_frame_apply Wots32.entails_frame_left (at_mem _ _ _ _ _ _ _)
    simp only [xmssH]
    sep_entail
  | succ z' =>
    have hne : BitVec.ofNat 32 (z' + 1) ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hpc1' : s1.pc = 0x23142c#64 := by rw [hpc1, hx3, if_neg hne]
    refine SepWP.weaken_pre ?_ (xrec z' (by omega) (ih z' rfl) hp s1 seed sk hseed hsk
      o0 o1 o2 o3 o4 o5 (SV ∗ memRegion (s1.sp + 92#64) 4)
      _ _ hpc1' hrun1 hal1 r3 ?_)
    · subst hSV; rw [r0, r1, r4]; simp only [frameN, Tables, Sv, TreeTyp]; sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have e2 : s2.sp + 160#64 = s0.sp := by rw [hsp2, e]
    refine SepWP.weaken_pre ?_ (xepi s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
      (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 30#5))
      ((s1.readReg64 (.gpr 0#5) ↦ₛ xmssH seed sk ((s1.readReg64 (.gpr 6#5)).truncate 32) (s1.readReg64 (.gpr 5#5)) (z' + 1) ((s1.readReg64 (.gpr 2#5)).truncate 32)) ∗
        (s1.sp ↦ₛ xmssH seed sk ((s1.readReg64 (.gpr 6#5)).truncate 32) (s1.readReg64 (.gpr 5#5)) z' (((s1.readReg64 (.gpr 2#5)).truncate 32) <<< 1)) ∗
        ((s1.sp + 32#64) ↦ₛ xmssH seed sk ((s1.readReg64 (.gpr 6#5)).truncate 32) (s1.readReg64 (.gpr 5#5)) z' ((((s1.readReg64 (.gpr 2#5)).truncate 32) <<< 1) ||| 1#32)) ∗
        At (s1.sp + 64#64) ((s1.readReg64 (.gpr 6#5)).truncate 32) (s1.readReg64 (.gpr 5#5)) 2#32 0#32 (BitVec.ofNat 32 (z' + 1)) ((s1.readReg64 (.gpr 2#5)).truncate 32) ∗
        (s1.readReg64 (.gpr 4#5) ↦ₛ seed) ∗ (s1.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗ TreeTyp ∗ rc ∗
        stackFrameAt s1.sp (frameN z') ∗ memRegion (s1.sp + 92#64) 4) _
      (Or.inl hpc2) hrun2 hal2 ?_)
    · rw [e2, hSV]; first | exact Entails.of_eq (by ac_rfl) | sep_entail
    intro s3 hpc3 hrun3 hsp3 r19 r20 r21 r22 r23 r24 r25 hk3
    refine ⟨fun hmf => ?_, by rw [hsp3, e2],
      hfin s3 (by rw [hsp3, e2]) (hk2.trans hk3) r19 r20 r21 r22 r23 r24 r25⟩
    simp only [xmss32Spec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e2]
    refine Entails.trans (sepConj_mono_left (sv_frame _ _ _ _ _ _ _ _ _)) ?_
    rw [show frameN (z' + 1) = 64 + (96 + frameN z') from by simp only [frameN]; omega,
      stackFrameAt_split s0.sp 64 _ (by simp only [frameN]; omega), stackFrameAt_split _ 96 _ (by simp only [frameN]; omega),
      stackFrameAt_eq_memRegion _ 96,
      show s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 96 = s1.sp from by rw [hsp1]; bv_omega,
      show memRegion s1.sp 96 = memRegion s1.sp (32 + (32 + (28 + 4))) from rfl,
      memRegion_split s1.sp 32 _ (by decide), memRegion_split (s1.sp + 32#64) 32 _ (by decide),
      memRegion_split (s1.sp + 32#64 + 32#64) 28 4 (by decide)]
    simp only [r0, r1, r2, r4, r5, r6, BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame_apply Wots32.entails_frame_left (at_mem _ _ _ _ _ _ _)
    sep_frame_apply Wots32.entails_frame_left
      (pointsToBytes_entails_memRegion_of_length (xmssH_length seed sk layer tree z' (i <<< 1)))
    sep_frame_apply Wots32.entails_frame_left
      (pointsToBytes_entails_memRegion_of_length
        (xmssH_length seed sk layer tree z' ((i <<< 1) ||| 1#32)))
    sep_entail

/-- `xmss_node::<32>` meets `xmss32Spec z` at every height, given the `memset` and `memcpy`
contracts. -/
def Xmss32Ok : Prop :=
  MemsetOk → MemcpyOk → ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (xmss32Spec z)

theorem xmss32_ok : Xmss32Ok := by
  intro hms hmc z
  have hs32 := start32_ok hms hmc
  have ht32 := Thash32.thash32_ok hms hmc
  have hw := Wots32.wots_main hmc hs32 ht32
  have hp := ThashPair32.thashPair32_ok hms hmc
  induction z with
  | zero => exact node_ok hw hp 0 (fun _ h => absurd h (by omega))
  | succ n ih =>
    exact node_ok hw hp (n + 1) (fun z' h => by
      have : n = z' := Nat.succ.inj h
      subst this; exact ih)

end Harness.Shake.Xmss32
