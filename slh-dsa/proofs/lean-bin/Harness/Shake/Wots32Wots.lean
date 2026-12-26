/-
`wots_pk_gen::<32>`'s chains. `wchain` runs the chain loop (`j = 0 … 14`) on the value at
`sp + 240`; `cprf` starts a chain, `cpk` absorbs its end into the public-key sponge at `sp + 32`,
`cbody` is one chain and `cloop` all 67.
-/
import Harness.Shake.Wots32Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  beq_succ succ_ofNat)

namespace Harness.Shake.Wots32

arm64_proof_prelude

/-- `F` on the chain value, with the address the chain step writes. -/
abbrev Fh (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp c j : BitVec 32)
    (m : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree ty kp c j).bytes ++ m) 32

/-- `n` chain hashes from hash index `j`. -/
def chainH (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp c : BitVec 32) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | _, 0, m => m
  | j, n + 1, m =>
    chainH seed layer tree ty kp c (j + 1) n (Fh seed layer tree ty kp c (BitVec.ofNat 32 j) m)

theorem chainH_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp c : BitVec 32) (n : Nat) : ∀ (j : Nat) (m : List (BitVec 8)), m.length = 32 →
    (chainH seed layer tree ty kp c j n m).length = 32 := by
  induction n with
  | zero => intro j m hm; exact hm
  | succ n ih => intro j m _; exact ih _ _ (by simp [Fh])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem wchain (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 32) (seedp tree : BitVec 64)
    (layer ty kp c : BitVec 32) (n : Nat) :
    ∀ (s : State) (m : List (BitVec 8)) (j : Nat)
    (al : BitVec 32) (at' : BitVec 64) (aty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    m.length = 32 → j + n + 1 = 15 →
    s.pc = 0x231e48#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = s.sp + 240#64 → s.readReg64 (.gpr 21#5) = s.sp + 720#64 →
    s.readReg64 (.gpr 27#5) = s.sp + 512#64 → s.readReg64 (.gpr 29#5) = s.sp + 304#64 →
    s.readReg64 (.gpr 20#5) = seedp →
    (s.readReg64 (.gpr 25#5)).truncate 32 = layer → (s.readReg64 (.gpr 8#5)).truncate 32 = layer →
    s.readReg64 (.gpr 24#5) = tree → (s.readReg64 (.gpr 22#5)).truncate 32 = kp →
    (s.readReg64 (.gpr 28#5)).truncate 32 = c → s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j →
    (∀ s' : State, s'.pc = 0x231f80#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 20#5) = seedp →
      KeepRegs [19#5, 21#5, 22#5, 24#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ chainH seed layer tree ty kp c j (n + 1) m) ∗
         At (s.sp + 272#64) layer tree ty kp c 14#32 ∗ memRegion (s.sp + 304#64) 208 ∗
         memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 32 ∗
         ((s.sp + 28#64) ↦₃₂ ty) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
        post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ m) ∗ At (s.sp + 272#64) al at' aty ak aw2 aw3 ∗
       memRegion (s.sp + 304#64) 208 ∗ memRegion (s.sp + 512#64) 208 ∗
       memRegion (s.sp + 720#64) 32 ∗ ((s.sp + 28#64) ↦₃₂ ty) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  induction n with
  | zero =>
    intro s m j al at' aty ak aw2 aw3 F target post hm hjn hpc hrun hal h19 h21 h27 h29 h20 hl hl8
      ht hk hc hj hnext
    have hj14 : j = 14 := by omega
    subst hj14
    refine wstep hmc hs32 s seed m hseed hm seedp tree layer ty kp c 14#32 al at' aty ak aw2 aw3 F
      target post hpc hrun hal h19 h21 h27 h29 h20 hl hl8 ht hk hc (by rw [hj]; decide) ?_
    intro s' hpc' hrun' hal' hsp' _ h20' _ hk'
    exact hnext s' (by rw [hpc']; decide) hrun' hal' hsp' h20' hk'
  | succ n ih =>
    intro s m j al at' aty ak aw2 aw3 F target post hm hjn hpc hrun hal h19 h21 h27 h29 h20 hl hl8
      ht hk hc hj hnext
    have hj' : (s.readReg64 (.gpr 26#5)).truncate 32 = BitVec.ofNat 32 j := by
      rw [hj]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    refine wstep hmc hs32 s seed m hseed hm seedp tree layer ty kp c (BitVec.ofNat 32 j) al at' aty
      ak aw2 aw3 F target post hpc hrun hal h19 h21 h27 h29 h20 hl hl8 ht hk hc hj' ?_
    intro s' hpc' hrun' hal' hsp' hx26' h20' hl8' hk'
    have hne : ¬ (BitVec.ofNat 32 j + 1#32 = 15#32) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hne, ite_false] at hpc'
    have r := hk'.1
    have e19 := r 19#5 (by decide)
    have e21 := r 21#5 (by decide)
    have e22 := r 22#5 (by decide)
    have e24 := r 24#5 (by decide)
    have e25 := r 25#5 (by decide)
    have e27 := r 27#5 (by decide)
    have e28 := r 28#5 (by decide)
    have efp := hk'.2.1
    rw [← hsp']
    refine ih s' (Fh seed layer tree ty kp c (BitVec.ofNat 32 j) m) (j + 1) layer tree ty kp c
      (BitVec.ofNat 32 j) F target post (by simp) (by omega) hpc' hrun' hal'
      (by rw [e19, h19, hsp']) (by rw [e21, h21, hsp']) (by rw [e27, h27, hsp'])
      (by rw [efp, h29, hsp']) h20' (by rw [e25, hl]) hl8'
      (by rw [e24, ht]) (by rw [e22, hk]) (by rw [e28, hc])
      (by rw [hx26']; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 h202 hk2
    have := hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp') h202 (hk'.trans hk2)
    rw [hsp2, hsp'] at *
    exact this

/-! ## The PRF call -/

theorem call_thash32 (h : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (s : State) (out src a vp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (v : List (BitVec 8))
    (hv : v.length = 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2307a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 32) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
        rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, src, a, vp, seed, layer, tree, typ, kp, w2, w3, v)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Thash32.thash32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hseed, hv⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Thash32.thash32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Thash32.thash32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Thash32.thash32Spec, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `sk = PRF(PK.seed, SK.seed, ADRS)` for chain `c` into `sp + 240` (the address at `sp + 512`),
then `j = 0`. -/
theorem cprf (h : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (seedp skp tree : BitVec 64) (layer kp : BitVec 32) (c : Nat) (hc : c < 67)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231de8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h8 : (s.readReg64 (.gpr 8#5)).truncate 32 = 5#32)
    (h9 : (s.readReg64 (.gpr 9#5)).truncate 32 = layer)
    (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (h23 : s.readReg64 (.gpr 23#5) = skp)
    (h25 : (s.readReg64 (.gpr 25#5)).truncate 32 = kp)
    (h26 : s.readReg64 (.gpr 26#5) = tree)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = 0x231e48#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 26#5) = 0#64 →
      (s'.readReg64 (.gpr 8#5)).truncate 32 = layer →
      (s'.readReg64 (.gpr 25#5)).truncate 32 = layer →
      s'.readReg64 (.gpr 24#5) = tree →
      (s'.readReg64 (.gpr 22#5)).truncate 32 = kp →
      KeepRegs [19#5, 20#5, 21#5, 23#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ
            Spec.shake256 (seed ++ (toSpec layer tree 5#32 kp (BitVec.ofNat 32 c) 0#32).bytes ++ sk) 32) ∗
         At (s.sp + 512#64) layer tree 5#32 kp (BitVec.ofNat 32 c) 0#32 ∗
         (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 240#64) 32 ∗ Cells (s.sp + 512#64) o0 o1 o2 o3 o4 o5 ∗
       (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := wots32_hasCode
  simp only [Cells]
  wp_sym_steps 14
  have hC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [← h20, ← h23, ← h26, ← h9, ← h25]
  simp only [h28, h8, hC]
  rw [show s.sp + 512#64 + 12#64 = s.sp + 512#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (call_thash32 h _ (s.sp + 240#64) (s.readReg64 (.gpr 20#5))
    (s.sp + 512#64) (s.readReg64 (.gpr 23#5)) seed hseed ((s.readReg64 (.gpr 9#5)).truncate 32)
    (s.readReg64 (.gpr 26#5)) 5#32 ((s.readReg64 (.gpr 25#5)).truncate 32) (BitVec.ofNat 32 c) 0#32
    sk hsk F 0x231e20#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, h8]; ac_rfl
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
  simp only [wp_norm]
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm, h20, h23, h26, h9, h25]; ac_rfl
  · simp [wp_norm, hpcf]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · simp [wp_norm]
  · simp [wp_norm, c25, h9]
  · simp [wp_norm, c25, h9]
  · simp [wp_norm, c24, h26]
  · simp [wp_norm, c22, h25]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm, *]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

/-! ## Into the public-key sponge -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The chain's end, copied to `sp + 512`, absorbed into the public-key sponge at `sp + 32`. -/
theorem cpk (s : State) (v : List (BitVec 8)) (hv : v.length = 32) (A : Sponge.Lanes)
    (hA : A.length = 25) (k : Nat) (hk : k < 136) (d0 d1 d2 d3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231f80#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 512#64)
    (hnext : ∀ s' : State, s'.pc = 0x231ff0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 27#5) = s.sp + 512#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄* (Sponge.absorbL (A, k) v).1) ∗
         ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k) v).2) ∗
         ((s.sp + 240#64) ↦ₛ v) ∗ ((s.sp + 512#64) ↦ₛ v) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄* A) ∗ ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 240#64) ↦ₛ v) ∗ ((s.sp + 512#64) ↦₆₄ d0) ∗ ((s.sp + 520#64) ↦₆₄ d1) ∗
       ((s.sp + 528#64) ↦₆₄ d2) ∗ ((s.sp + 536#64) ↦₆₄ d3) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  obtain ⟨z0, z1, z2, z3, hz, hzm⟩ := exists_unpack64_of_length_32 hv
  rw [hzm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcode := wots32_hasCode
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (pk_loop v hv 31 _ (s.sp + 32#64) (s.sp + 512#64) A k 0
    (((s.sp + 240#64) ↦ₛ v) ∗ F) target post hA hk rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pk, wp_norm]
    rw [hzm, hzm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h27]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hx8f hx27f hx23f hkf
  simp only [wp_norm, List.drop_zero] at hspf hx27f hx23f
  obtain ⟨hr, hfp, hv'⟩ := hkf
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf (by rw [hx27f]) ⟨fun r hr' => ?_, ?_, ?_⟩)
  · simp only [Inv_pk, List.drop_zero, hspf]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hr _ (by decide)]; simp [wp_norm])
  · rw [hfp]; simp [wp_norm]
  · rw [hv']; simp [wp_norm]

/-! ## The chain loop body -/

theorem m512a (x : BitVec 64) :
    memRegion (x + 512#64) 208 = memRegion (x + 512#64) 28 ∗ memRegion (x + 540#64) 180 := by
  rw [show memRegion (x + 512#64) 208 = memRegion (x + 512#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

theorem m512b (x : BitVec 64) :
    memRegion (x + 512#64) 208 = memRegion (x + 512#64) 32 ∗ memRegion (x + 544#64) 176 := by
  rw [show memRegion (x + 512#64) 208 = memRegion (x + 512#64) (32 + 176) from rfl,
    memRegion_split _ 32 176 (by decide), BitVec.add_assoc]; rfl

theorem f1008 (x : BitVec 64) :
    stackFrameAt x 1008 = stackFrameAt x 512 ∗ stackFrameAt (x - 512#64) 496 := by
  rw [show (1008 : Nat) = 512 + 496 from rfl, stackFrameAt_split x 512 496]

/-- The PRF output: chain `c`'s start. -/
abbrev skC (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (c : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 5#32 kp (BitVec.ofNat 32 c) 0#32).bytes ++ sk) 32

/-- Chain `c`'s end. -/
abbrev vC (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (c : Nat) : List (BitVec 8) :=
  chainH seed layer tree ty kp (BitVec.ofNat 32 c) 0 15 (skC seed sk layer tree kp c)

/-- The first `n` chain ends, concatenated. -/
abbrev tmpL (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap (vC seed sk layer tree ty kp)

/-- The public-key sponge after `c` chains. -/
abbrev pkSt (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (c : Nat) : Sponge.Lanes × Nat :=
  Sponge.absorbL (result seed layer tree 1#32 kp 0#32 0#32) (tmpL seed sk layer tree ty kp c)

theorem pkSt_succ (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp : BitVec 32) (c : Nat) :
    Sponge.absorbL ((pkSt seed sk layer tree ty kp c).1, (pkSt seed sk layer tree ty kp c).2)
      (vC seed sk layer tree ty kp c) = pkSt seed sk layer tree ty kp (c + 1) := by
  simp only [pkSt, tmpL, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Sponge.absorbL_append]

/-- The chain loop's memory at chain `c`. -/
abbrev InvC (sp seedp skp : BitVec 64) (seed sk : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (ty kp : BitVec 32) (c : Nat) (F : SepProp) : SepProp :=
  ((sp + 32#64) ↦₆₄* (pkSt seed sk layer tree ty kp c).1) ∗
  ((sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree ty kp c).2) ∗
  memRegion (sp + 240#64) 32 ∗ memRegion (sp + 272#64) 28 ∗ memRegion (sp + 304#64) 208 ∗
  memRegion (sp + 512#64) 208 ∗ memRegion (sp + 720#64) 32 ∗ ((sp + 16#64) ↦₆₄ skp) ∗
  ((sp + 28#64) ↦₃₂ ty) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ rc ∗ stackFrameAt sp 1008 ∗ F

/-- The chain loop's registers. -/
structure RegsC (s : State) (seedp skp tree : BitVec 64) (layer kp : BitVec 32) : Prop where
  r8  : (s.readReg64 (.gpr 8#5)).truncate 32 = 5#32
  r9  : (s.readReg64 (.gpr 9#5)).truncate 32 = layer
  r19 : s.readReg64 (.gpr 19#5) = s.sp + 240#64
  r20 : s.readReg64 (.gpr 20#5) = seedp
  r21 : s.readReg64 (.gpr 21#5) = s.sp + 720#64
  r23 : s.readReg64 (.gpr 23#5) = skp
  r25 : (s.readReg64 (.gpr 25#5)).truncate 32 = kp
  r26 : s.readReg64 (.gpr 26#5) = tree
  r27 : s.readReg64 (.gpr 27#5) = s.sp + 512#64
  r29 : s.readReg64 (.gpr 29#5) = s.sp + 304#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One WOTS+ chain: `PRF`, fifteen `F`s, absorb into the public-key sponge, next `c`. -/
theorem cbody (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (ht32 : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (seedp skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (c : Nat) (hc : c < 67) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231de8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsC s seedp skp tree layer kp) (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 67 then 0x232010#64 else 0x231de8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      RegsC s' seedp skp tree layer kp → s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (c + 1) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvC s.sp seedp skp seed sk layer tree ty kp (c + 1) F) post) :
    SepWP Harness.Text.textProg target s (InvC s.sp seedp skp seed sk layer tree ty kp c F) post := by
  have hst := result_length seed layer tree 1#32 kp 0#32 0#32
  have hA : (pkSt seed sk layer tree ty kp c).1.length = 25 := Sponge.absorbL_length _ _ hst
  have hk : (pkSt seed sk layer tree ty kp c).2 < 136 :=
    Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))
  simp only [InvC]
  rw [m512a]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 512#64) 28 ∗
    (((s.sp + 32#64) ↦₆₄* (pkSt seed sk layer tree ty kp c).1) ∗
     ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree ty kp c).2) ∗
     memRegion (s.sp + 240#64) 32 ∗ memRegion (s.sp + 272#64) 28 ∗
     memRegion (s.sp + 304#64) 208 ∗ memRegion (s.sp + 540#64) 180 ∗
     memRegion (s.sp + 720#64) 32 ∗ ((s.sp + 16#64) ↦₆₄ skp) ∗ ((s.sp + 28#64) ↦₃₂ ty) ∗
     (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F)) (by ac_rfl) ?_
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine sepWP_of_pre_eq ?_ (cprf ht32 s seed sk hseed hsk seedp skp tree layer kp c hc
    o0 o1 o2 o3 o4 o5
    (((s.sp + 32#64) ↦₆₄* (pkSt seed sk layer tree ty kp c).1) ∗
     ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree ty kp c).2) ∗
     memRegion (s.sp + 272#64) 28 ∗ memRegion (s.sp + 304#64) 208 ∗
     memRegion (s.sp + 540#64) 180 ∗ memRegion (s.sp + 720#64) 32 ∗
     ((s.sp + 16#64) ↦₆₄ skp) ∗ ((s.sp + 28#64) ↦₃₂ ty) ∗ F)
    target post hpc hrun hal hR.r8 hR.r9 hR.r20 hR.r23 hR.r25 hR.r26 h28 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hx26 hl81 hl251 ht241 hkp221 hk1
  wp_reframe [memRegion (s.sp + 272#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [cells_at]
  have k19 := hk1.1 19#5 (by decide)
  have k20 := hk1.1 20#5 (by decide)
  have k21 := hk1.1 21#5 (by decide)
  have k27 := hk1.1 27#5 (by decide)
  have k28 := hk1.1 28#5 (by decide)
  have kfp := hk1.2.1
  have hcC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [f1008]
  refine SepWP.weaken_pre ?_ (wchain hmc hs32 seed hseed seedp tree layer ty kp (BitVec.ofNat 32 c)
    14 s1 (skC seed sk layer tree kp c) 0 o1 o0 o2 o3 o4 o5
    (((s.sp + 32#64) ↦₆₄* (pkSt seed sk layer tree ty kp c).1) ∗
     ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree ty kp c).2) ∗
     ((s.sp + 16#64) ↦₆₄ skp) ∗ (skp ↦ₛ sk) ∗ stackFrameAt (s.sp - 512#64) 496 ∗ F)
    target post (by simp) rfl hpc1 hrun1 hal1
    (by rw [k19, hR.r19, hsp1]) (by rw [k21, hR.r21, hsp1]) (by rw [k27, hR.r27, hsp1])
    (by rw [kfp, hR.r29, hsp1]) (by rw [k20, hR.r20]) hl251 hl81 ht241 hkp221
    (by rw [k28, h28, hcC]) (by rw [hx26]; try rfl) ?_)
  · simp only [hsp1]; sep_entail
  intro s2 hpc2 hrun2 hal2 hsp2 h202 hk2
  rw [hsp1, f512, m512b]
  wp_reframe [memRegion (s.sp + 512#64) 32]
  refine sepWP_mem32 fun d0 d1 d2 d3 => ?_
  have hv := chainH_length seed layer tree ty kp (BitVec.ofNat 32 c) 15 0 (skC seed sk layer tree kp c)
    (by simp)
  have l27 := hk2.1 27#5 (by decide)
  refine SepWP.weaken_pre ?_ (cpk s2 (vC seed sk layer tree ty kp c) hv
    (pkSt seed sk layer tree ty kp c).1 hA (pkSt seed sk layer tree ty kp c).2 hk d0 d1 d2 d3
    (At (s.sp + 272#64) layer tree ty kp (BitVec.ofNat 32 c) 14#32 ∗ memRegion (s.sp + 304#64) 208 ∗
     memRegion (s.sp + 544#64) 176 ∗ memRegion (s.sp + 720#64) 32 ∗ (seedp ↦ₛ seed) ∗ Tables ∗
     stackFrameAt (s.sp - 176#64) 336 ∗ ((s.sp + 16#64) ↦₆₄ skp) ∗ ((s.sp + 28#64) ↦₃₂ ty) ∗
     (skp ↦ₛ sk) ∗ stackFrameAt (s.sp - 512#64) 496 ∗ F)
    target post hpc2 hrun2 hal2 (by rw [l27, k27, hR.r27, hsp2, hsp1]) ?_)
  · rw [hsp2, hsp1]; sep_entail
  intro s3 hpc3 hrun3 hal3 hsp3 hx27 hk3
  have h28s3 : s3.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c := by
    rw [hk3.1 28#5 (by decide), hk2.1 28#5 (by decide), k28, h28]
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  have hs3 : s3.sp = s.sp := by rw [hsp3, hs2]
  rw [← hs3]
  have hcode := wots32_hasCode
  wp_sym_steps 8
  rw [pkSt_succ, hs3, hs2]
  wp_reframe [(s.sp + 240#64) ↦ₛ vC seed sk layer tree ty kp c]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  wp_reframe [(s.sp + 512#64) ↦ₛ vC seed sk layer tree ty kp c]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  wp_reframe [At (s.sp + 272#64) layer tree ty kp (BitVec.ofNat 32 c) 14#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [InvC]
    rw [f1008, f512, m512b]
    sep_entail
  · simp only [wp_norm, h28s3, bne, beq_succ c 67 hc (by decide)]
    by_cases h66 : c = 66 <;> simp [h66]
  · simp [wp_norm, hrun3]
  · unfold State.spAligned at *; simpa [wp_norm] using hal3
  · simp [wp_norm, hs3]
  · have k3 := hk3.1
    have k2 := hk2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [wp_norm]
    · simp only [wp_norm]; rw [k3 _ (by decide), k2 _ (by decide)]; simpa [BitVec.truncate_eq_setWidth] using hl251
    · simp only [wp_norm, hs3]; rw [k3 _ (by decide), k2 _ (by decide), k19, hR.r19]
    · simp only [wp_norm]; rw [k3 _ (by decide), h202]
    · simp only [wp_norm, hs3]; rw [k3 _ (by decide), k2 _ (by decide), k21, hR.r21]
    · simp [wp_norm]
    · simp only [wp_norm]; rw [k3 _ (by decide), k2 _ (by decide)]; simpa [BitVec.truncate_eq_setWidth] using hkp221
    · simp only [wp_norm]; rw [k3 _ (by decide), k2 _ (by decide), ht241]
    · simp only [wp_norm, hs3]; rw [hx27, hs2]
    · simp only [wp_norm, hs3]; rw [hk3.2.1, hk2.2.1, kfp, hR.r29]
  · simp only [wp_norm, h28s3]; exact succ_ofNat c (by omega)
  · simp only [wp_norm]; rw [hk3.2.2, hk2.2.2, hk1.2.2]

/-- The chain loop over the chains `c … 66`. -/
theorem cloop (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (ht32 : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (seedp skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32) (n : Nat) :
    ∀ (s : State) (c : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    c + n + 1 = 67 → s.pc = 0x231de8#64 → s.status = .Running → s.spAligned = true →
    RegsC s seedp skp tree layer kp → s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c →
    (∀ s' : State, s'.pc = 0x232010#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsC s' seedp skp tree layer kp →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvC s.sp seedp skp seed sk layer tree ty kp 67 F) post) →
    SepWP Harness.Text.textProg target s (InvC s.sp seedp skp seed sk layer tree ty kp c F) post := by
  induction n with
  | zero =>
    intro s c F target post hcn hpc hrun hal hR h28 hnext
    have hc : c = 66 := by omega
    subst hc
    refine cbody hmc hs32 ht32 s seed sk hseed hsk seedp skp layer tree ty kp 66 (by decide) F target
      post hpc hrun hal hR h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ hv'
    exact hnext s' (by simpa using hpc') hrun' hal' hsp' hR' hv'
  | succ n ih =>
    intro s c F target post hcn hpc hrun hal hR h28 hnext
    refine cbody hmc hs32 ht32 s seed sk hseed hsk seedp skp layer tree ty kp c (by omega) F target
      post hpc hrun hal hR h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' h28' hv'
    have hne : c + 1 ≠ 67 := by omega
    simp only [hne, ite_false] at hpc'
    have := ih s' (c + 1) F target post (by omega) hpc' hrun' hal' hR' h28' (fun s2 h1 h2 h3 h4 h5 h6 =>
      by rw [hsp']; exact hnext s2 h1 h2 h3 (h4.trans hsp') h5 (h6.trans hv'))
    rwa [hsp'] at this

end Harness.Shake.Wots32
