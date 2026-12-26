/-
`xmss_node::<24>`'s leaf: the WOTS+ chains. `fchain` runs the chain loop (`j = 0 … 14`) on the
value at `sp + 240`; `cprf` starts a chain, `cpk` absorbs its end into the public-key sponge at
`sp + 32`, `cbody` is one chain and `cloop` all 51.
-/
import Harness.Shake.Xmss24Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  beq_succ succ_ofNat)

namespace Harness.Shake.Xmss24

arm64_proof_prelude

/-- `F` on the chain value, with the address the chain step writes. -/
abbrev Fh (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (m : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24

/-- `n` chain hashes from hash index `j`. -/
def chainH (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | _, 0, m => m
  | j, n + 1, m => chainH seed layer tree i c (j + 1) n (Fh seed layer tree i c (BitVec.ofNat 32 j) m)

theorem chainH_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (i c : BitVec 32) (n : Nat) : ∀ (j : Nat) (m : List (BitVec 8)), m.length = 24 →
    (chainH seed layer tree i c j n m).length = 24 := by
  induction n with
  | zero => intro j m hm; exact hm
  | succ n ih => intro j m _; exact ih _ _ (by simp [Fh])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem fchain (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) (n : Nat) :
    ∀ (s : State) (m : List (BitVec 8)) (j : Nat)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    m.length = 24 → j + n + 1 = 15 →
    s.pc = 0x22ec84#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 28#5) = s.sp + 296#64 → s.readReg64 (.gpr 24#5) = s.sp + 712#64 →
    s.readReg64 (.gpr 26#5) = s.sp + 504#64 → s.readReg64 (.gpr 29#5) = s.sp + 240#64 →
    (s.readReg64 (.gpr 22#5)).truncate 32 = layer → s.readReg64 (.gpr 23#5) = tree →
    (s.readReg64 (.gpr 21#5)).truncate 32 = i → (s.readReg64 (.gpr 27#5)).truncate 32 = c →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j →
    (∀ s' : State, s'.pc = 0x22edb8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ chainH seed layer tree i c j (n + 1) m) ∗
         At (s.sp + 264#64) layer tree 0#32 i c 14#32 ∗ memRegion (s.sp + 296#64) 208 ∗
         memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 712#64) 24 ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ m) ∗ At (s.sp + 264#64) al at' ty ak aw2 aw3 ∗
       memRegion (s.sp + 296#64) 208 ∗ memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 712#64) 24 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
      post := by
  induction n with
  | zero =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h28 h24 h26 h29 hl ht hi hc hj
      hnext
    have hj14 : j = 14 := by omega
    subst hj14
    refine fstep hmc hs24 s seed m hseed hm layer tree i c 14#32 al at' ty ak aw2 aw3 F target post
      hpc hrun hal h28 h24 h26 h29 hl ht hi hc (by rw [hj]; decide) ?_
    intro s' hpc' hrun' hal' hsp' _ hk'
    exact hnext s' (by rw [hpc']; decide) hrun' hal' hsp' hk'
  | succ n ih =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h28 h24 h26 h29 hl ht hi hc hj
      hnext
    have hj' : (s.readReg64 (.gpr 19#5)).truncate 32 = BitVec.ofNat 32 j := by
      rw [hj]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    refine fstep hmc hs24 s seed m hseed hm layer tree i c (BitVec.ofNat 32 j) al at' ty ak aw2 aw3
      F target post hpc hrun hal h28 h24 h26 h29 hl ht hi hc hj' ?_
    intro s' hpc' hrun' hal' hsp' hx19' hk'
    have hne : ¬ (BitVec.ofNat 32 j + 1#32 = 15#32) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hne, ite_false] at hpc'
    have r := hk'.1
    have e20 := r 20#5 (by decide)
    have e21 := r 21#5 (by decide)
    have e22 := r 22#5 (by decide)
    have e23 := r 23#5 (by decide)
    have e24 := r 24#5 (by decide)
    have e26 := r 26#5 (by decide)
    have e27 := r 27#5 (by decide)
    have e28 := r 28#5 (by decide)
    have efp := hk'.2.1
    rw [← hsp', ← e20]
    refine ih s' (Fh seed layer tree i c (BitVec.ofNat 32 j) m) (j + 1) layer tree 0#32 i c
      (BitVec.ofNat 32 j) F target post (by simp) (by omega) hpc' hrun' hal'
      (by rw [e28, h28, hsp']) (by rw [e24, h24, hsp']) (by rw [e26, h26, hsp'])
      (by rw [efp, h29, hsp']) (by rw [e22, hl]) (by rw [e23, ht]) (by rw [e21, hi])
      (by rw [e27, hc]) (by rw [hx19']; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have := hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp') (hk'.trans hk2)
    rw [hsp2, hsp', e20] at *
    exact this

/-! ## The PRF call -/

theorem call_thash24 (h : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (out src a vp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (v : List (BitVec 8))
    (hv : v.length = 24)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22dec8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 24) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
        rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, src, a, vp, seed, layer, tree, typ, kp, w2, w3, v)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Thash24.thash24Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hseed, hv⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Thash24.thash24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Thash24.thash24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Thash24.thash24Spec, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `sk = PRF(PK.seed, SK.seed, ADRS)` for chain `c` into `sp + 240` (the address at `sp + 504`),
then `j = 0`. -/
theorem cprf (h : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) (c : Nat) (hc : c < 51)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ec30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h8 : (s.readReg64 (.gpr 8#5)).truncate 32 = 5#32)
    (hl : (s.readReg64 (.gpr 22#5)).truncate 32 = layer) (ht : s.readReg64 (.gpr 23#5) = tree)
    (hi : (s.readReg64 (.gpr 21#5)).truncate 32 = i) (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = 0x22ec84#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = 0#64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ
            Spec.shake256 (seed ++ (toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32).bytes ++ sk) 24) ∗
         At (s.sp + 504#64) layer tree 5#32 i (BitVec.ofNat 32 c) 0#32 ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 25#5) ↦ₛ sk) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 240#64) 24 ∗ Cells (s.sp + 504#64) o0 o1 o2 o3 o4 o5 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 25#5) ↦ₛ sk) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := xmss24_hasCode
  simp only [Cells]
  wp_sym_steps 11
  have hC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [hC, show s.sp + 504#64 + 12#64 = s.sp + 504#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (call_thash24 h _ (s.sp + 240#64) (s.readReg64 (.gpr 20#5))
    (s.sp + 504#64) (s.readReg64 (.gpr 25#5)) seed hseed layer tree 5#32 i (BitVec.ofNat 32 c) 0#32
    sk hsk F 0x22ec5c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At]; ac_rfl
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
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm, hpcf]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · simp [wp_norm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm, *]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

/-! ## Into the public-key sponge -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The chain's end, copied to `sp + 504`, absorbed into the public-key sponge at `sp + 32`. -/
theorem cpk (s : State) (v : List (BitVec 8)) (hv : v.length = 24) (A : Sponge.Lanes)
    (hA : A.length = 25) (k : Nat) (hk : k < 136) (skp d0 d1 d2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22edb8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h26 : s.readReg64 (.gpr 26#5) = s.sp + 504#64)
    (hnext : ∀ s' : State, s'.pc = 0x22ee34#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 25#5) = skp → s'.readReg64 (.gpr 26#5) = s.sp + 504#64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄* (Sponge.absorbL (A, k) v).1) ∗
         ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k) v).2) ∗
         ((s.sp + 240#64) ↦ₛ v) ∗ ((s.sp + 504#64) ↦ₛ v) ∗ ((s.sp + 24#64) ↦₆₄ skp) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄* A) ∗ ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 240#64) ↦ₛ v) ∗ ((s.sp + 504#64) ↦₆₄ d0) ∗ ((s.sp + 512#64) ↦₆₄ d1) ∗
       ((s.sp + 520#64) ↦₆₄ d2) ∗ ((s.sp + 24#64) ↦₆₄ skp) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  obtain ⟨z0, z1, z2, hz, hzm⟩ := exists_unpack64_of_length_24 hv
  rw [hzm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcode := xmss24_hasCode
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (pkl_loop v hv 23 _ (s.sp + 32#64) (s.sp + 504#64) A k 0
    (((s.sp + 240#64) ↦ₛ v) ∗ ((s.sp + 24#64) ↦₆₄ skp) ∗ F) target post hA hk rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pkl, wp_norm]
    rw [hzm, hzm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h26]
  intro sf hpcf hrunf half hspf hx8f hx26f hkf
  simp only [wp_norm, List.drop_zero] at hspf hx26f
  obtain ⟨hr, hfp, hv'⟩ := hkf
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ?_ (by rw [hx26f]) ⟨fun r hr' => ?_, ?_, ?_⟩)
  · simp only [Inv_pkl, List.drop_zero, hspf]; ac_rfl
  · rw [hr 25#5 (by decide)]; simp [wp_norm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hr _ (by decide)]; simp [wp_norm])
  · rw [hfp]; simp [wp_norm]
  · rw [hv']; simp [wp_norm]

/-! ## The chain loop body -/

theorem m504a (x : BitVec 64) :
    memRegion (x + 504#64) 208 = memRegion (x + 504#64) 28 ∗ memRegion (x + 532#64) 180 := by
  rw [show memRegion (x + 504#64) 208 = memRegion (x + 504#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

theorem m504b (x : BitVec 64) :
    memRegion (x + 504#64) 208 = memRegion (x + 504#64) 24 ∗ memRegion (x + 528#64) 184 := by
  rw [show memRegion (x + 504#64) 208 = memRegion (x + 504#64) (24 + 184) from rfl,
    memRegion_split _ 24 184 (by decide), BitVec.add_assoc]; rfl

theorem f1008 (x : BitVec 64) :
    stackFrameAt x 1008 = stackFrameAt x 512 ∗ stackFrameAt (x - 512#64) 496 := by
  rw [show (1008 : Nat) = 512 + 496 from rfl, stackFrameAt_split x 512 496]

/-- The PRF output: chain `c`'s start. -/
abbrev skC (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32).bytes ++ sk) 24

/-- Chain `c`'s end. -/
abbrev vC (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) : List (BitVec 8) :=
  chainH seed layer tree i (BitVec.ofNat 32 c) 0 15 (skC seed sk layer tree i c)

/-- The first `n` chain ends, concatenated. -/
abbrev tmpL (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap (vC seed sk layer tree i)

/-- The public-key sponge after `c` chains. -/
abbrev pkSt (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) : Sponge.Lanes × Nat :=
  Sponge.absorbL (result seed layer tree 1#32 i 0#32 0#32) (tmpL seed sk layer tree i c)

theorem pkSt_succ (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) :
    Sponge.absorbL ((pkSt seed sk layer tree i c).1, (pkSt seed sk layer tree i c).2)
      (vC seed sk layer tree i c) = pkSt seed sk layer tree i (c + 1) := by
  simp only [pkSt, tmpL, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Sponge.absorbL_append]

/-- The leaf loop's memory at chain `c`. -/
abbrev InvC (sp seedp skp : BitVec 64) (seed sk : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (i : BitVec 32) (c : Nat) (F : SepProp) : SepProp :=
  ((sp + 32#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
  ((sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
  memRegion (sp + 240#64) 24 ∗ memRegion (sp + 264#64) 28 ∗ memRegion (sp + 296#64) 208 ∗
  memRegion (sp + 504#64) 208 ∗ memRegion (sp + 712#64) 24 ∗ ((sp + 24#64) ↦₆₄ skp) ∗
  (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ rc ∗ stackFrameAt sp 1008 ∗ F

/-- The leaf loop's registers. -/
structure RegsC (s : State) (seedp skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (i : BitVec 32) : Prop where
  r8  : (s.readReg64 (.gpr 8#5)).truncate 32 = 5#32
  r20 : s.readReg64 (.gpr 20#5) = seedp
  r21 : (s.readReg64 (.gpr 21#5)).truncate 32 = i
  r22 : (s.readReg64 (.gpr 22#5)).truncate 32 = layer
  r23 : s.readReg64 (.gpr 23#5) = tree
  r24 : s.readReg64 (.gpr 24#5) = s.sp + 712#64
  r25 : s.readReg64 (.gpr 25#5) = skp
  r26 : s.readReg64 (.gpr 26#5) = s.sp + 504#64
  r28 : s.readReg64 (.gpr 28#5) = s.sp + 296#64
  r29 : s.readReg64 (.gpr 29#5) = s.sp + 240#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One WOTS+ chain: `PRF`, fifteen `F`s, absorb into the public-key sponge, next `c`. -/
theorem cbody (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (ht24 : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (seedp skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) (hc : c < 51) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ec30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsC s seedp skp layer tree i) (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 51 then 0x22ee44#64 else 0x22ec30#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      RegsC s' seedp skp layer tree i → s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (c + 1) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s' (InvC s.sp seedp skp seed sk layer tree i (c + 1) F) post) :
    SepWP Harness.Text.textProg target s (InvC s.sp seedp skp seed sk layer tree i c F) post := by
  have hst := result_length seed layer tree 1#32 i 0#32 0#32
  have hA : (pkSt seed sk layer tree i c).1.length = 25 := Sponge.absorbL_length _ _ hst
  have hk : (pkSt seed sk layer tree i c).2 < 136 := Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))
  simp only [InvC]
  rw [m504a]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 504#64) 28 ∗
    (((s.sp + 32#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
     ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
     memRegion (s.sp + 240#64) 24 ∗ memRegion (s.sp + 264#64) 28 ∗
     memRegion (s.sp + 296#64) 208 ∗ memRegion (s.sp + 532#64) 180 ∗
     memRegion (s.sp + 712#64) 24 ∗ ((s.sp + 24#64) ↦₆₄ skp) ∗
     (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F)) (by ac_rfl) ?_
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine sepWP_of_pre_eq ?_ (cprf ht24 s seed sk hseed hsk layer tree i c hc o0 o1 o2 o3 o4 o5
    (((s.sp + 32#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
     ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
     memRegion (s.sp + 264#64) 28 ∗ memRegion (s.sp + 296#64) 208 ∗
     memRegion (s.sp + 532#64) 180 ∗ memRegion (s.sp + 712#64) 24 ∗ ((s.sp + 24#64) ↦₆₄ skp) ∗ F)
    target post hpc hrun hal hR.r8 hR.r22 hR.r23 hR.r21 h27 ?_)
  · rw [hR.r20, hR.r25]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hx19 hk1
  rw [hR.r20, hR.r25]
  wp_reframe [memRegion (s.sp + 264#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [cells_at]
  have k20 := hk1.1 20#5 (by decide)
  have k21 := hk1.1 21#5 (by decide)
  have k22 := hk1.1 22#5 (by decide)
  have k23 := hk1.1 23#5 (by decide)
  have k24 := hk1.1 24#5 (by decide)
  have k26 := hk1.1 26#5 (by decide)
  have k27 := hk1.1 27#5 (by decide)
  have k28 := hk1.1 28#5 (by decide)
  have kfp := hk1.2.1
  have hcC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [f1008]
  refine SepWP.weaken_pre ?_ (fchain hmc hs24 seed hseed layer tree i (BitVec.ofNat 32 c) 14 s1
    (skC seed sk layer tree i c) 0 o1 o0 o2 o3 o4 o5
    (((s.sp + 32#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
     ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
     ((s.sp + 24#64) ↦₆₄ skp) ∗ (skp ↦ₛ sk) ∗ stackFrameAt (s.sp - 512#64) 496 ∗ F)
    target post (by simp) rfl hpc1 hrun1 hal1
    (by rw [k28, hR.r28, hsp1]) (by rw [k24, hR.r24, hsp1]) (by rw [k26, hR.r26, hsp1])
    (by rw [kfp, hR.r29, hsp1])
    (by rw [k22, hR.r22]) (by rw [k23, hR.r23]) (by rw [k21, hR.r21]) (by rw [k27, h27, hcC])
    (by rw [hx19]) ?_)
  · simp only [hsp1, k20, hR.r20]; sep_entail
  intro s2 hpc2 hrun2 hal2 hsp2 hk2
  rw [hsp1, k20, hR.r20, f512, m504b]
  wp_reframe [memRegion (s.sp + 504#64) 24]
  refine sepWP_mem24 fun d0 d1 d2 => ?_
  have hv := chainH_length seed layer tree i (BitVec.ofNat 32 c) 15 0 (skC seed sk layer tree i c)
    (by simp)
  have l26 := hk2.1 26#5 (by decide)
  refine SepWP.weaken_pre ?_ (cpk s2 (vC seed sk layer tree i c) hv (pkSt seed sk layer tree i c).1
    hA (pkSt seed sk layer tree i c).2 hk skp d0 d1 d2
    (At (s.sp + 264#64) layer tree 0#32 i (BitVec.ofNat 32 c) 14#32 ∗ memRegion (s.sp + 296#64) 208 ∗
     memRegion (s.sp + 528#64) 184 ∗ memRegion (s.sp + 712#64) 24 ∗ (seedp ↦ₛ seed) ∗ Tables ∗
     stackFrameAt (s.sp - 176#64) 336 ∗ (skp ↦ₛ sk) ∗
     stackFrameAt (s.sp - 512#64) 496 ∗ F)
    target post hpc2 hrun2 hal2 (by rw [l26, k26, hR.r26, hsp2, hsp1]) ?_)
  · rw [hsp2, hsp1]; sep_entail
  intro s3 hpc3 hrun3 hal3 hsp3 hx25 hx26 hk3
  have h27s3 : s3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c := by
    rw [hk3.1 27#5 (by decide), hk2.1 27#5 (by decide), k27, h27]
  have hcode := xmss24_hasCode
  wp_sym_steps 4
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  have hs3 : s3.sp = s.sp := by rw [hsp3, hs2]
  rw [pkSt_succ, hs2]
  wp_reframe [(s.sp + 240#64) ↦ₛ vC seed sk layer tree i c]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  wp_reframe [(s.sp + 504#64) ↦ₛ vC seed sk layer tree i c]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  wp_reframe [At (s.sp + 264#64) layer tree 0#32 i (BitVec.ofNat 32 c) 14#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [InvC]
    rw [f1008, f512, m504b]
    sep_entail
  · simp only [wp_norm, h27s3, bne, beq_succ c 51 hc (by decide)]
    by_cases h50 : c = 50 <;> simp [h50]
  · simp [wp_norm, hrun3]
  · unfold State.spAligned at *; simpa [wp_norm] using hal3
  · simp [wp_norm, hs3]
  · have k3 := hk3.1
    have k2 := hk2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [wp_norm]
    · simp only [wp_norm]; rw [k3 _ (by decide), k2 _ (by decide), k20, hR.r20]
    · simp only [wp_norm]; rw [k3 _ (by decide), k2 _ (by decide), k21, hR.r21]
    · simp only [wp_norm]; rw [k3 _ (by decide), k2 _ (by decide), k22, hR.r22]
    · simp only [wp_norm]; rw [k3 _ (by decide), k2 _ (by decide), k23, hR.r23]
    · simp only [wp_norm, hs3]; rw [k3 _ (by decide), k2 _ (by decide), k24, hR.r24]
    · simp only [wp_norm]; exact hx25
    · simp only [wp_norm, hs3]; rw [hx26, hs2]
    · simp only [wp_norm, hs3]; rw [k3 _ (by decide), k2 _ (by decide), k28, hR.r28]
    · simp only [wp_norm, hs3]; rw [hk3.2.1, hk2.2.1, kfp, hR.r29]
  · simp only [wp_norm, h27s3]; exact succ_ofNat c (by omega)
  · simp only [wp_norm]; rw [hk3.2.2, hk2.2.2, hk1.2.2]

/-- The leaf loop over the chains `c … 50`. -/
theorem cloop (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (ht24 : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (seedp skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) (n : Nat) :
    ∀ (s : State) (c : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    c + n + 1 = 51 → s.pc = 0x22ec30#64 → s.status = .Running → s.spAligned = true →
    RegsC s seedp skp layer tree i → s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c →
    (∀ s' : State, s'.pc = 0x22ee44#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsC s' seedp skp layer tree i →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s' (InvC s.sp seedp skp seed sk layer tree i 51 F) post) →
    SepWP Harness.Text.textProg target s (InvC s.sp seedp skp seed sk layer tree i c F) post := by
  induction n with
  | zero =>
    intro s c F target post hcn hpc hrun hal hR h27 hnext
    have hc : c = 50 := by omega
    subst hc
    refine cbody hmc hs24 ht24 s seed sk hseed hsk seedp skp layer tree i 50 (by decide) F target post
      hpc hrun hal hR h27 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ hv'
    exact hnext s' (by simpa using hpc') hrun' hal' hsp' hR' hv'
  | succ n ih =>
    intro s c F target post hcn hpc hrun hal hR h27 hnext
    refine cbody hmc hs24 ht24 s seed sk hseed hsk seedp skp layer tree i c (by omega) F target post
      hpc hrun hal hR h27 ?_
    intro s' hpc' hrun' hal' hsp' hR' h27' hv'
    have hne : c + 1 ≠ 51 := by omega
    simp only [hne, ite_false] at hpc'
    have := ih s' (c + 1) F target post (by omega) hpc' hrun' hal' hR' h27' (fun s2 h1 h2 h3 h4 h5 h6 =>
      by rw [hsp']; exact hnext s2 h1 h2 h3 (h4.trans hsp') h5 (h6.trans hv'))
    rwa [hsp'] at this

end Harness.Shake.Xmss24
