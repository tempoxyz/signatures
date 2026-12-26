/-
`fors16_ok`: `fors_node::<16>` (`0x22b754`) at height `z` writes `forsH … z i` to `out`, by
induction on `z`. The 144-byte frame: the node address at `sp`, the left child (or the secret
value) at `sp + 32`, the right child (or the PRF address) at `sp + 48`, the saves at `sp + 80`.
The caller's address is read once, as `(layer, tree, type, key pair)`.
-/
import Harness.Shake.Xmss16Node
import Harness.Shake.Fors16Code
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  cbz_cond bfi_eq call_thash16 call_pair16)

namespace Harness.Shake.Fors16

arm64_proof_prelude

theorem keep_get {rs : List (BitVec 5)} {a b : State} (h : KeepRegs rs a b) (r : BitVec 5)
    (hr : r ∈ rs) : b.readReg64 (.gpr r) = a.readReg64 (.gpr r) := h.1 r hr

theorem entails_frame_left {A B F T : SepProp} (h : A ⊢ B) (h2 : B ∗ F ⊢ T) : A ∗ F ⊢ T :=
  Entails.trans (sepConj_mono_left h) h2

/-- The node `fors_node::<16>` computes at height `z`, index `i`, under `(layer, tree, ty, kp)`. -/
def forsH (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32) :
    Nat → BitVec 32 → List (BitVec 8)
  | 0, i => Spec.shake256 (seed ++ (toSpec layer tree ty kp 0#32 i).bytes ++
      Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32 i).bytes ++ sk) 16) 16
  | z + 1, i => Spec.shake256 (seed ++ (toSpec layer tree ty kp (BitVec.ofNat 32 (z + 1)) i).bytes ++
      forsH seed sk layer tree ty kp z (i <<< 1) ++
      forsH seed sk layer tree ty kp z ((i <<< 1) ||| 1#32)) 16

theorem forsH_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp : BitVec 32) (z : Nat) (i : BitVec 32) :
    (forsH seed sk layer tree ty kp z i).length = 16 := by
  cases z <;> simp only [forsH, Spec.shake256_length]

/-- The stack a call at height `z` uses below its entry `sp`. -/
abbrev frameN (z : Nat) : Nat := 144 * (z + 1) + 1008

/-- `fors_node::<16>(out, sk_seed, i, z, pk_seed, adrs)`. -/
def fors16Spec (z : Nat) : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 ×
    BitVec 32 × BitVec 32 × BitVec 32) where
  pre := fun (out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3, i) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = skp ∧
      (s0.readReg64 (.gpr 2#5)).truncate 32 = i ∧
      (s0.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z ∧
      s0.readReg64 (.gpr 4#5) = seedp ∧ s0.readReg64 (.gpr 5#5) = adrsp ∧
      seed.length = 16 ∧ sk.length = 16 ∧ z < 32⌝ ∗
    memRegion out 16 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗
    Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s0.sp (frameN z)
  post := fun (out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3, i) s0 _ =>
    (out ↦ₛ forsH seed sk layer tree ty kp z i) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
    At adrsp layer tree ty kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s0.sp (frameN z)

/-- The saves, below the caller's `sp`; `g` is the unused word after `x30`. -/
abbrev Sv (sp x19 x20 x21 x22 x23 x24 x30 g : BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ x30) ∗ ((sp - 56#64) ↦₆₄ g) ∗ ((sp - 48#64) ↦₆₄ x24) ∗
  ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗ ((sp - 24#64) ↦₆₄ x21) ∗
  ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

theorem sv_words (sp x19 x20 x21 x22 x23 x24 x30 g : BitVec 64) :
    ((sp - 64#64) ↦₆₄* [x30, g, x24, x23, x22, x21, x20, x19]) =
      Sv sp x19 x20 x21 x22 x23 x24 x30 g := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]
  rw [show sp - 64#64 + 8#64 = sp - 56#64 from by bv_omega,
    show sp - 64#64 + 16#64 = sp - 48#64 from by bv_omega,
    show sp - 64#64 + 24#64 = sp - 40#64 from by bv_omega,
    show sp - 64#64 + 32#64 = sp - 32#64 from by bv_omega,
    show sp - 64#64 + 40#64 = sp - 24#64 from by bv_omega,
    show sp - 64#64 + 48#64 = sp - 16#64 from by bv_omega,
    show sp - 64#64 + 56#64 = sp - 8#64 from by bv_omega]

theorem sv_frame (sp x19 x20 x21 x22 x23 x24 x30 g : BitVec 64) :
    Sv sp x19 x20 x21 x22 x23 x24 x30 g ⊢ stackFrameAt sp 64 := by
  rw [show stackFrameAt sp 64 = _ from stackFrameAt_eq_exists_pointsToWords64 sp 8]
  refine Entails.trans ?_ (Entails.sepExists_intro
    (P := fun ws => ⌜ws.length = 8⌝ ∗ ((sp - BitVec.ofNat 64 (8 * 8)) ↦₆₄* ws))
    [x30, g, x24, x23, x22, x21, x20, x19])
  refine Entails.pure_right rfl (Entails.of_eq ?_)
  rw [show sp - BitVec.ofNat 64 (8 * 8) = sp - 64#64 from rfl, sv_words]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The prologue: open the frame, save, read the caller's address, write the node's address
`(layer, tree, ty, kp, z, i)` at the new `sp`, branch on `w3`. -/
theorem xpro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (a5 : BitVec 64)
    (layer : BitVec 32) (tree : BitVec 64) (ty kp v2 v3 : BitVec 32)
    (ol : BitVec 32) (ot : BitVec 64) (oty okp o2 o3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b754#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h5 : s.readReg64 (.gpr 5#5) = a5)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 3#5)).truncate 32 = 0#32 then 0x22b810#64 else 0x22b798#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 144#64 →
      KeepRegs [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 25#5, 26#5, 27#5, 28#5] s s' →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 0#5) →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 8#5) = tree → (s'.readReg64 (.gpr 9#5)).truncate 32 = kp →
      (s'.readReg64 (.gpr 10#5)).truncate 32 = layer →
      SepWP Harness.Text.textProg target s'
        (Sv s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 30#5)) w1 ∗
         At (s.sp - 144#64) layer tree ty kp ((s.readReg64 (.gpr 3#5)).truncate 32)
           ((s.readReg64 (.gpr 2#5)).truncate 32) ∗
         At a5 layer tree ty kp v2 v3 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 64#64) ↦₆₄ w0) ∗ ((s.sp - 56#64) ↦₆₄ w1) ∗ ((s.sp - 48#64) ↦₆₄ w2) ∗
       ((s.sp - 40#64) ↦₆₄ w3) ∗ ((s.sp - 32#64) ↦₆₄ w4) ∗ ((s.sp - 24#64) ↦₆₄ w5) ∗
       ((s.sp - 16#64) ↦₆₄ w6) ∗ ((s.sp - 8#64) ↦₆₄ w7) ∗
       At (s.sp - 144#64) ol ot oty okp o2 o3 ∗ At a5 layer tree ty kp v2 v3 ∗ F) post := by
  have hcode := fors16_hasCode
  simp only [At]
  wp_sym_steps 7
  rw [← merge32 (a5 + 8#64) layer ty]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 10
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Sv, At, sepConj_assoc]
    rw [← merge32 (a5 + 8#64) layer ty]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    try ac_rfl
  · simp only [wp_norm, cbz_cond]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- The epilogue (at `0x22b7f8` or `0x22b84c`): restore, close the frame, return. -/
theorem xepi (s : State) (x19 x20 x21 x22 x23 x24 x30 g : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b7f8#64 ∨ s.pc = 0x22b84c#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 144#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      KeepRegs [25#5, 26#5, 27#5, 28#5] s s' →
      post s' (Sv (s.sp + 144#64) x19 x20 x21 x22 x23 x24 x30 g ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Sv (s.sp + 144#64) x19 x20 x21 x22 x23 x24 x30 g ∗ F) post := by
  have hcode := fors16_hasCode
  have hS : Sv (s.sp + 144#64) x19 x20 x21 x22 x23 x24 x30 g =
      (((s.sp + 80#64) ↦₆₄ x30) ∗ ((s.sp + 88#64) ↦₆₄ g) ∗ ((s.sp + 96#64) ↦₆₄ x24) ∗
       ((s.sp + 104#64) ↦₆₄ x23) ∗ ((s.sp + 112#64) ↦₆₄ x22) ∗ ((s.sp + 120#64) ↦₆₄ x21) ∗
       ((s.sp + 128#64) ↦₆₄ x20) ∗ ((s.sp + 136#64) ↦₆₄ x19)) := by
    simp only [Sv]
    rw [show s.sp + 144#64 - 64#64 = s.sp + 80#64 from by bv_omega,
      show s.sp + 144#64 - 56#64 = s.sp + 88#64 from by bv_omega,
      show s.sp + 144#64 - 48#64 = s.sp + 96#64 from by bv_omega,
      show s.sp + 144#64 - 40#64 = s.sp + 104#64 from by bv_omega,
      show s.sp + 144#64 - 32#64 = s.sp + 112#64 from by bv_omega,
      show s.sp + 144#64 - 24#64 = s.sp + 120#64 from by bv_omega,
      show s.sp + 144#64 - 16#64 = s.sp + 128#64 from by bv_omega,
      show s.sp + 144#64 - 8#64 = s.sp + 136#64 from by bv_omega]
  rw [hS]
  rcases hpc with hpc | hpc
  all_goals
    wp_sym_steps 6
    refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
    refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
    · rw [hS]; try ac_rfl
    all_goals first
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm])
      | simp [wp_norm, hrun]

theorem call_fors16 (z : Nat) (h : subroutine_ok Harness.Text.textProg 0x22b754#64 (fors16Spec z))
    (s : State) (out skp seedp adrsp : BitVec 64) (sk seed : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (ty kp w2 w3 i : BitVec 32) (hseed : seed.length = 16)
    (hsk : sk.length = 16) (hz : z < 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b754#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z)
    (hx4 : s.readReg64 (.gpr 4#5) = seedp) (hx5 : s.readReg64 (.gpr 5#5) = adrsp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ forsH seed sk layer tree ty kp z i) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗
         At adrsp layer tree ty kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp (frameN z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗
        Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3, i)) (F := F) hpc hrun
    hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [fors16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hseed, hsk, hz⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [fors16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [fors16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [fors16Spec, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The leaf (`z = 0`): `sk = PRF(PK.seed, SK.seed, (layer, tree, FORS_PRF, kp, 0, i))` into
`sp + 32`, then `F` of it under the node's address into `out`. -/
theorem leafc (ht : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (out skp seedp : BitVec 64) (seed sk : List (BitVec 8)) (hseed : seed.length = 16)
    (hsk : sk.length = 16) (layer : BitVec 32) (tree : BitVec 64) (ty kp i : BitVec 32)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b810#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = seedp) (h20 : s.readReg64 (.gpr 20#5) = out)
    (h21 : s.readReg64 (.gpr 21#5) = skp) (h8 : s.readReg64 (.gpr 8#5) = tree)
    (h9 : (s.readReg64 (.gpr 9#5)).truncate 32 = kp)
    (h10 : (s.readReg64 (.gpr 10#5)).truncate 32 = layer)
    (h2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hnext : ∀ s' : State, s'.pc = 0x22b84c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ forsH seed sk layer tree ty kp 0 i) ∗
         ((s.sp + 32#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32 i).bytes ++ sk) 16) ∗
         At (s.sp + 48#64) layer tree 6#32 kp 0#32 i ∗ At s.sp layer tree ty kp 0#32 i ∗
         (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ memRegion (s.sp + 32#64) 16 ∗ Cells (s.sp + 48#64) o0 o1 o2 o3 o4 o5 ∗
       At s.sp layer tree ty kp 0#32 i ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
       Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := fors16_hasCode
  simp only [Cells]
  rw [show (1008 : Nat) = 992 + 16 from rfl, stackFrameAt_split s.sp 992 16 (by omega)]
  wp_sym_steps 10
  refine sepWP_of_pre_eq ?_ (call_thash16 ht _ (s.sp + 32#64) seedp (s.sp + 48#64) skp seed hseed
    layer tree 6#32 kp 0#32 i sk hsk
    (memRegion out 16 ∗ At s.sp layer tree ty kp 0#32 i ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 992) 16 ∗ F)
    0x22b838#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, h8, h9, h10, h2, BitVec.add_assoc, BitVec.reduceAdd]
    rw [show s.sp + 60#64 = s.sp + 56#64 + 4#64 from by bv_omega, merge32R]
    try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h19]
  · simp [wp_norm]
  · simp [wp_norm, h21]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (call_thash16 ht _ out seedp s.sp (s.sp + 32#64) seed hseed
    layer tree ty kp 0#32 i
    (Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32 i).bytes ++ sk) 16)
    (Spec.shake256_length _ _)
    ((skp ↦ₛ sk) ∗ At (s.sp + 48#64) layer tree 6#32 kp 0#32 i ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 992) 16 ∗ F)
    0x22b84c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm]
  · simp [wp_norm, c20, h20]
  · simp [wp_norm, c19, h19]
  · simp [wp_norm, hsp1]
  · simp [wp_norm, hsp1]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (by rw [hsp2, hsp1])
    ⟨fun r hr => ?_, by rw [dfp, cfp], by rw [dv, cv]⟩)
  · rw [show (1008 : Nat) = 992 + 16 from rfl, stackFrameAt_split s.sp 992 16 (by omega)]
    simp only [forsH, wp_norm, hsp1]
    ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [d19, d20, d21, d22, d23, d24, d25, d26, d27, d28,
        c19, c20, c21, c22, c23, c24, c25, c26, c27, c28]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The recursive case (`z + 1`): the children into `sp + 32` and `sp + 48`, then `thash_pair`
under the node's address into `out`. -/
theorem xrec (z : Nat) (hz : z + 1 < 32)
    (ih : subroutine_ok Harness.Text.textProg 0x22b754#64 (fors16Spec z))
    (hp : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec)
    (s : State) (out skp seedp adrsp : BitVec 64) (seed sk : List (BitVec 8))
    (hseed : seed.length = 16) (hsk : sk.length = 16) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp w2 w3 i : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b798#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = seedp) (h20 : s.readReg64 (.gpr 20#5) = out)
    (h21 : s.readReg64 (.gpr 21#5) = skp) (h4 : s.readReg64 (.gpr 4#5) = seedp)
    (h5 : s.readReg64 (.gpr 5#5) = adrsp) (h2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 (z + 1))
    (hnext : ∀ s' : State, s'.pc = 0x22b7f8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ forsH seed sk layer tree ty kp (z + 1) i) ∗
         ((s.sp + 32#64) ↦ₛ forsH seed sk layer tree ty kp z (i <<< 1)) ∗
         ((s.sp + 48#64) ↦ₛ forsH seed sk layer tree ty kp z ((i <<< 1) ||| 1#32)) ∗
         At s.sp layer tree ty kp (BitVec.ofNat 32 (z + 1)) i ∗
         (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ memRegion (s.sp + 32#64) 16 ∗ memRegion (s.sp + 48#64) 16 ∗
       At s.sp layer tree ty kp (BitVec.ofNat 32 (z + 1)) i ∗
       (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗ Tables ∗
       Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post := by
  have hcode := fors16_hasCode
  have hz3 : (s.readReg64 (.gpr 3#5)).toNat % 4294967296 = z + 1 := by
    have := congrArg BitVec.toNat hx3
    simp at this
    omega
  wp_sym_steps 10
  refine sepWP_of_pre_eq ?_ (call_fors16 z ih _ (s.sp + 32#64) skp seedp adrsp sk seed layer tree
    ty kp w2 w3 (i <<< 1) hseed hsk (by omega)
    (memRegion out 16 ∗ memRegion (s.sp + 48#64) 16 ∗
      At s.sp layer tree ty kp (BitVec.ofNat 32 (z + 1)) i ∗ F)
    0x22b7c0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h21]
  · simp only [wp_norm, ← h2]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    all_goals omega
  · simp only [wp_norm]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · simp [wp_norm, h19]
  · simp [wp_norm, h5]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (call_fors16 z ih _ (s.sp + 48#64) skp seedp adrsp sk seed layer tree
    ty kp w2 w3 ((i <<< 1) ||| 1#32) hseed hsk (by omega)
    (((s.sp + 32#64) ↦ₛ forsH seed sk layer tree ty kp z (i <<< 1)) ∗ memRegion out 16 ∗
      At s.sp layer tree ty kp (BitVec.ofNat 32 (z + 1)) i ∗ F)
    0x22b7e0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm]
  · simp [wp_norm, hsp1]
  · simp [wp_norm, c21, h21]
  · simp only [wp_norm, c24, ← h2]
    first | exact bfi_eq _ | (rw [bfi_eq]; simp)
  · simp only [wp_norm, c22]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · simp [wp_norm, c19, h19]
  · simp [wp_norm, c23, h5]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  simp only [wp_norm]
  try simp only [hsp1]
  rw [show frameN z = 1008 + 144 * (z + 1) from by simp only [frameN]; omega,
    stackFrameAt_split s.sp 1008 _ (by omega)]
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (call_pair16 hp _ out seedp s.sp (s.sp + 32#64) (s.sp + 48#64) seed
    hseed layer tree ty kp (BitVec.ofNat 32 (z + 1)) i
    (forsH seed sk layer tree ty kp z (i <<< 1)) (forsH seed sk layer tree ty kp z ((i <<< 1) ||| 1#32))
    (forsH_length _ _ _ _ _ _ _ _) (forsH_length _ _ _ _ _ _ _ _) s.sp
    ((skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 1008) (144 * (z + 1)) ∗ F)
    0x22b7f8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hsp1]; ac_rfl
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm, hsp2, hsp1] using hal2
  · simp [wp_norm]
  · simp [wp_norm, d20, c20, h20]
  · simp [wp_norm, d19, c19, h19]
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, hsp2, hsp1]
  intro s3 hpc3 hrun3 hal3 hsp3 hcs3
  obtain ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, efp, ev⟩ := hcs3
  simp only [wp_norm] at hsp3 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 efp ev
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [forsH]
    try simp only [BitVec.or_comm (1#32)]
    rw [show frameN z = 1008 + 144 * (z + 1) from by simp only [frameN]; omega,
      stackFrameAt_split s.sp 1008 _ (by omega)]
    ac_rfl
  · simpa [wp_norm] using hpc3
  · simpa [wp_norm] using hrun3
  · unfold State.spAligned at *; simpa [wp_norm, hsp3, hsp2, hsp1] using hal3
  · simp [wp_norm, hsp3, hsp2, hsp1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h <;>
      simp [wp_norm, e25, e26, e27, e28, d25, d26, d27, d28, c25, c26, c27, c28]
  · simp [wp_norm, efp, dfp, cfp]
  · simp [wp_norm, ev, dv, cv]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem node_ok (ht : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hp : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec) (z : Nat)
    (ih : ∀ z', z = z' + 1 → subroutine_ok Harness.Text.textProg 0x22b754#64 (fors16Spec z')) :
    subroutine_ok Harness.Text.textProg 0x22b754#64 (fors16Spec z) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seedp, adrsp, sk, seed, layer, tree, ty, kp, w2, w3, i⟩ R s0 hpc hrun hpre hal
  simp only [fors16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hseed, hsk, hz⟩, hm⟩ := hpre
  rw [show frameN z = 64 + (80 + (144 * z + 1008)) by simp only [frameN]; omega,
    stackFrameAt_split s0.sp 64 _ (by omega), stackFrameAt_split _ 80 _ (by omega),
    show stackFrameAt s0.sp 64 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 8,
    stackFrameAt_eq_memRegion _ 80] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 8⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 8)) ↦₆₄* ws) ∗ memRegion out 16 ∗ (seedp ↦ₛ seed) ∗
      (skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
      memRegion (s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 80) 80 ∗
      stackFrameAt (s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 80) (144 * z + 1008) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨w0, w1, w2', w3', w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  have e144 : s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 80 = s0.sp - 144#64 := by bv_omega
  rw [show s0.sp - BitVec.ofNat 64 (8 * 8) = s0.sp - 64#64 from rfl, e144,
    show memRegion (s0.sp - 144#64) 80 = memRegion (s0.sp - 144#64) (28 + 52) from rfl,
    memRegion_split (s0.sp - 144#64) 28 52 (by decide)] at hm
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
    ((s0.sp - 56#64) ↦₆₄ w1) ∗ ((s0.sp - 48#64) ↦₆₄ w2') ∗ ((s0.sp - 40#64) ↦₆₄ w3') ∗
    ((s0.sp - 32#64) ↦₆₄ w4) ∗ ((s0.sp - 24#64) ↦₆₄ w5) ∗ ((s0.sp - 16#64) ↦₆₄ w6) ∗
    ((s0.sp - 8#64) ↦₆₄ w7) ∗
    (memRegion (s0.sp - 144#64) 28 ∗ memRegion (s0.sp - 144#64 + BitVec.ofNat 64 28) 52 ∗
      memRegion out 16 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗
      Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt (s0.sp - 144#64) (144 * z + 1008))) ∗ R)))
    hm, ?_⟩
  clear hm
  simp only [sepConj_assoc]
  wp_reframe [memRegion (s0.sp - 144#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [cells_at]
  refine SepWP.weaken_pre ?_ (xpro s0 w0 w1 w2' w3' w4 w5 w6 w7 adrsp layer tree ty kp w2 w3
    o1 o0 o2 o3 o4 o5
    (memRegion (s0.sp - 144#64 + BitVec.ofNat 64 28) 52 ∗ memRegion out 16 ∗ (seedp ↦ₛ seed) ∗
      (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt (s0.sp - 144#64) (144 * z + 1008))
    _ _ hpc hrun hal hx5 ?_)
  · sep_entail
  intro s1 hpc1 hrun1 hal1 hsp1 hk1 g19 g20 g21 h8 h9 h10
  have r0 : s1.readReg64 (.gpr 20#5) = out := by rw [g20, hx0]
  have r1 : s1.readReg64 (.gpr 21#5) = skp := by rw [g21, hx1]
  have r19 : s1.readReg64 (.gpr 19#5) = seedp := by rw [g19, hx4]
  have r2 : (s1.readReg64 (.gpr 2#5)).truncate 32 = i := by rw [keep_get hk1 2#5 (by simp), hx2]
  have r3 : (s1.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z := by
    rw [keep_get hk1 3#5 (by simp), hx3]
  have r4 : s1.readReg64 (.gpr 4#5) = seedp := by rw [keep_get hk1 4#5 (by simp), hx4]
  have r5 : s1.readReg64 (.gpr 5#5) = adrsp := by rw [keep_get hk1 5#5 (by simp), hx5]
  have e : s1.sp + 144#64 = s0.sp := by rw [hsp1]; bv_omega
  rw [← hsp1, hx3, hx2,
    show memRegion (s1.sp + BitVec.ofNat 64 28) 52 = memRegion (s1.sp + BitVec.ofNat 64 28) (4 + (16 + 32)) from rfl,
    memRegion_split (s1.sp + BitVec.ofNat 64 28) 4 _ (by decide),
    memRegion_split (s1.sp + BitVec.ofNat 64 28 + BitVec.ofNat 64 4) 16 32 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hSV : Sv s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
    (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
    (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 30#5)) w1 = SV
  have hfin : ∀ (s3 : State), KeepRegs [25#5, 26#5, 27#5, 28#5] s1 s3 →
      s3.readReg64 (.gpr 19#5) = s0.readReg64 (.gpr 19#5) →
      s3.readReg64 (.gpr 20#5) = s0.readReg64 (.gpr 20#5) →
      s3.readReg64 (.gpr 21#5) = s0.readReg64 (.gpr 21#5) →
      s3.readReg64 (.gpr 22#5) = s0.readReg64 (.gpr 22#5) →
      s3.readReg64 (.gpr 23#5) = s0.readReg64 (.gpr 23#5) →
      s3.readReg64 (.gpr 24#5) = s0.readReg64 (.gpr 24#5) → CalleeSavedPreserved s0 s3 := by
    intro s3 hk q19 q20 q21 q22 q23 q24
    exact ⟨q19, q20, q21, q22, q23, q24,
      by rw [keep_get hk 25#5 (by simp), keep_get hk1 25#5 (by simp)],
      by rw [keep_get hk 26#5 (by simp), keep_get hk1 26#5 (by simp)],
      by rw [keep_get hk 27#5 (by simp), keep_get hk1 27#5 (by simp)],
      by rw [keep_get hk 28#5 (by simp), keep_get hk1 28#5 (by simp)],
      by rw [hk.2.1, hk1.2.1], by rw [hk.2.2, hk1.2.2]⟩
  cases z with
  | zero =>
    have hpc1' : s1.pc = 0x22b810#64 := by rw [hpc1, hx3]; simp
    rw [show memRegion (s1.sp + 48#64) 32 = memRegion (s1.sp + 48#64) (28 + 4) from rfl,
      memRegion_split (s1.sp + 48#64) 28 4 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_reframe [memRegion (s1.sp + 48#64) 28]
    refine sepWP_mem28 fun q0 q1 q2 q3 q4 q5 => ?_
    refine SepWP.weaken_pre ?_ (leafc ht s1 out skp seedp seed sk hseed hsk layer tree ty kp i
      q0 q1 q2 q3 q4 q5
      (SV ∗ memRegion (s1.sp + 28#64) 4 ∗ memRegion (s1.sp + 76#64) 4 ∗
        At adrsp layer tree ty kp w2 w3)
      _ _ hpc1' hrun1 hal1 r19 r0 r1 h8 h9 h10 r2 ?_)
    · subst hSV; simp only [Nat.mul_zero, Nat.zero_add, Tables, Sv, At, Thash16.Tables2]
      sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have e2 : s2.sp + 144#64 = s0.sp := by rw [hsp2, e]
    refine SepWP.weaken_pre ?_ (xepi s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
      (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 30#5)) w1
      ((out ↦ₛ forsH seed sk layer tree ty kp 0 i) ∗
       ((s1.sp + 32#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32 i).bytes ++ sk) 16) ∗
       At (s1.sp + 48#64) layer tree 6#32 kp 0#32 i ∗ At s1.sp layer tree ty kp 0#32 i ∗
       (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s1.sp 1008 ∗ memRegion (s1.sp + 28#64) 4 ∗ memRegion (s1.sp + 76#64) 4 ∗
       At adrsp layer tree ty kp w2 w3) _
      (Or.inr hpc2) hrun2 hal2 ?_)
    · rw [e2, hSV]; first | exact Entails.of_eq (by ac_rfl) | sep_entail
    intro s3 hpc3 hrun3 hsp3 q19 q20 q21 q22 q23 q24 hk3
    refine ⟨fun hmf => ?_, by rw [hsp3, e2],
      hfin s3 ((KeepRegs.trans (rs := [25#5, 26#5, 27#5, 28#5])
        ⟨fun r hr => keep_get hk2 r (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> simp), hk2.2.1, hk2.2.2⟩ hk3))
        q19 q20 q21 q22 q23 q24⟩
    simp only [fors16Spec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e2]
    refine Entails.trans (sepConj_mono_left (sv_frame _ _ _ _ _ _ _ _ _)) ?_
    rw [show frameN 0 = 64 + (80 + 1008) from rfl,
      stackFrameAt_split s0.sp 64 _ (by omega), stackFrameAt_split _ 80 _ (by omega),
      stackFrameAt_eq_memRegion _ 80,
      show s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 80 = s1.sp from by rw [hsp1]; bv_omega,
      show memRegion s1.sp 80 = memRegion s1.sp (28 + (4 + (16 + (28 + 4)))) from rfl,
      memRegion_split s1.sp 28 _ (by decide),
      memRegion_split (s1.sp + BitVec.ofNat 64 28) 4 _ (by decide),
      memRegion_split (s1.sp + BitVec.ofNat 64 28 + BitVec.ofNat 64 4) 16 _ (by decide),
      memRegion_split (s1.sp + BitVec.ofNat 64 28 + BitVec.ofNat 64 4 + BitVec.ofNat 64 16) 28 4
        (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame_apply entails_frame_left (at_mem s1.sp tree layer ty kp 0#32 i)
    sep_frame_apply entails_frame_left (at_mem (s1.sp + 48#64) tree layer 6#32 kp 0#32 i)
    sep_frame_apply entails_frame_left
      (pointsToBytes_entails_memRegion_of_length (a := s1.sp + 32#64) (Spec.shake256_length _ 16))
    simp only [forsH]
    sep_entail
  | succ z' =>
    have hne : BitVec.ofNat 32 (z' + 1) ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hpc1' : s1.pc = 0x22b798#64 := by rw [hpc1, hx3, if_neg hne]
    rw [show memRegion (s1.sp + 48#64) 32 = memRegion (s1.sp + 48#64) (16 + 16) from rfl,
      memRegion_split (s1.sp + 48#64) 16 16 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine SepWP.weaken_pre ?_ (xrec z' (by omega) (ih z' rfl) hp s1 out skp seedp adrsp seed sk
      hseed hsk layer tree ty kp w2 w3 i
      (SV ∗ memRegion (s1.sp + 28#64) 4 ∗ memRegion (s1.sp + 64#64) 16)
      _ _ hpc1' hrun1 hal1 r19 r0 r1 r4 r5 r2 r3 ?_)
    · subst hSV; simp only [frameN, Tables, Sv, Thash16.Tables2]; sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have e2 : s2.sp + 144#64 = s0.sp := by rw [hsp2, e]
    refine SepWP.weaken_pre ?_ (xepi s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
      (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 30#5)) w1
      ((out ↦ₛ forsH seed sk layer tree ty kp (z' + 1) i) ∗
       ((s1.sp + 32#64) ↦ₛ forsH seed sk layer tree ty kp z' (i <<< 1)) ∗
       ((s1.sp + 48#64) ↦ₛ forsH seed sk layer tree ty kp z' ((i <<< 1) ||| 1#32)) ∗
       At s1.sp layer tree ty kp (BitVec.ofNat 32 (z' + 1)) i ∗
       (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ At adrsp layer tree ty kp w2 w3 ∗ Tables ∗
       Thash16.Tables2 ∗ rc ∗ stackFrameAt s1.sp (frameN z') ∗ memRegion (s1.sp + 28#64) 4 ∗
       memRegion (s1.sp + 64#64) 16) _
      (Or.inl hpc2) hrun2 hal2 ?_)
    · rw [e2, hSV]; first | exact Entails.of_eq (by ac_rfl) | sep_entail
    intro s3 hpc3 hrun3 hsp3 q19 q20 q21 q22 q23 q24 hk3
    refine ⟨fun hmf => ?_, by rw [hsp3, e2], hfin s3 (hk2.trans hk3) q19 q20 q21 q22 q23 q24⟩
    simp only [fors16Spec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e2]
    refine Entails.trans (sepConj_mono_left (sv_frame _ _ _ _ _ _ _ _ _)) ?_
    rw [show frameN (z' + 1) = 64 + (80 + frameN z') from by simp only [frameN]; omega,
      stackFrameAt_split s0.sp 64 _ (by simp only [frameN]; omega),
      stackFrameAt_split _ 80 _ (by simp only [frameN]; omega),
      stackFrameAt_eq_memRegion _ 80,
      show s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 80 = s1.sp from by rw [hsp1]; bv_omega,
      show memRegion s1.sp 80 = memRegion s1.sp (28 + (4 + (16 + (16 + 16)))) from rfl,
      memRegion_split s1.sp 28 _ (by decide),
      memRegion_split (s1.sp + BitVec.ofNat 64 28) 4 _ (by decide),
      memRegion_split (s1.sp + BitVec.ofNat 64 28 + BitVec.ofNat 64 4) 16 _ (by decide),
      memRegion_split (s1.sp + BitVec.ofNat 64 28 + BitVec.ofNat 64 4 + BitVec.ofNat 64 16) 16 16
        (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame_apply entails_frame_left (at_mem s1.sp tree layer ty kp (BitVec.ofNat 32 (z' + 1)) i)
    sep_frame_apply entails_frame_left
      (pointsToBytes_entails_memRegion_of_length (forsH_length seed sk layer tree ty kp z' (i <<< 1)))
    sep_frame_apply entails_frame_left
      (pointsToBytes_entails_memRegion_of_length
        (forsH_length seed sk layer tree ty kp z' ((i <<< 1) ||| 1#32)))
    sep_entail

/-- `fors_node::<16>` meets `fors16Spec z` at every height, given the `memset` and `memcpy`
contracts. -/
def Fors16Ok : Prop :=
  MemsetOk → MemcpyOk → ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (fors16Spec z)

theorem fors16_ok : Fors16Ok := by
  intro hms hmc z
  have ht := Thash16.thash16_ok hms hmc
  have hp := ThashPair16.thashPair16_ok hms hmc
  induction z with
  | zero => exact node_ok ht hp 0 (fun _ h => absurd h (by omega))
  | succ n ih =>
    exact node_ok ht hp (n + 1) (fun z' h => by
      have : n = z' := Nat.succ.inj h
      subst this; exact ih)

end Harness.Shake.Fors16
