/-
`xmss_node::<16>`'s leaf: the WOTS+ chains. `fchain` runs the chain loop (`j = 0 … 14`) on the
value at `sp + 320`.
-/
import Harness.Shake.Xmss16Chain
import Harness.Shake.Thash16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16

namespace Harness.Shake.Xmss16

arm64_proof_prelude

/-- `F` on the chain value, with the address the chain step writes. -/
abbrev Fh (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (m : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 16

/-- `n` chain hashes from hash index `j`. -/
def chainH (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | _, 0, m => m
  | j, n + 1, m => chainH seed layer tree i c (j + 1) n (Fh seed layer tree i c (BitVec.ofNat 32 j) m)

theorem chainH_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (i c : BitVec 32) (n : Nat) : ∀ (j : Nat) (m : List (BitVec 8)), m.length = 16 →
    (chainH seed layer tree i c j n m).length = 16 := by
  induction n with
  | zero => intro j m hm; exact hm
  | succ n ih => intro j m _; exact ih _ _ (by simp [Fh])

/-- The registers the chain loop keeps. -/
abbrev KL : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem fchain (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) (n : Nat) :
    ∀ (s : State) (m : List (BitVec 8)) (j : Nat)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    m.length = 16 → j + n + 1 = 15 →
    s.pc = 0x22c36c#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 28#5) = s.sp + 368#64 → s.readReg64 (.gpr 26#5) = s.sp + 576#64 →
    s.readReg64 (.gpr 29#5) = s.sp + 320#64 →
    (s.readReg64 (.gpr 22#5)).truncate 32 = layer → s.readReg64 (.gpr 23#5) = tree →
    (s.readReg64 (.gpr 21#5)).truncate 32 = i → (s.readReg64 (.gpr 27#5)).truncate 32 = c →
    s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 j →
    (∀ s' : State, s'.pc = 0x22c4a4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KL s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ chainH seed layer tree i c j (n + 1) m) ∗
         At (s.sp + 336#64) layer tree 0#32 i c 14#32 ∗ memRegion (s.sp + 368#64) 208 ∗
         memRegion (s.sp + 576#64) 208 ∗ (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ TabS s.sp ∗
         rc ∗ stackFrameAt s.sp 512 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦ₛ m) ∗ At (s.sp + 336#64) al at' ty ak aw2 aw3 ∗
       memRegion (s.sp + 368#64) 208 ∗ memRegion (s.sp + 576#64) 208 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ TabS s.sp ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
      post := by
  induction n with
  | zero =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h28 h26 h29 hl ht hi hc hj
      hnext
    have hj14 : j = 14 := by omega
    subst hj14
    refine fstep hmc h16 s seed m hseed hm layer tree i c 14#32 al at' ty ak aw2 aw3 F target post
      hpc hrun hal h28 h26 h29 hl ht hi hc (by rw [hj]; decide) ?_
    intro s' hpc' hrun' hal' hsp' _ hk'
    exact hnext s' (by rw [hpc']; decide) hrun' hal' hsp' hk'
  | succ n ih =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h28 h26 h29 hl ht hi hc hj
      hnext
    have hj' : (s.readReg64 (.gpr 24#5)).truncate 32 = BitVec.ofNat 32 j := by
      rw [hj]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    refine fstep hmc h16 s seed m hseed hm layer tree i c (BitVec.ofNat 32 j) al at' ty ak aw2 aw3
      F target post hpc hrun hal h28 h26 h29 hl ht hi hc hj' ?_
    intro s' hpc' hrun' hal' hsp' hx24' hk'
    have hne : ¬ (BitVec.ofNat 32 j + 1#32 = 15#32) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hne, ite_false] at hpc'
    have r : ∀ r ∈ KL, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r) := hk'.1
    have e28 := r 28#5 (by decide)
    have e20 := r 20#5 (by decide)
    have e21 := r 21#5 (by decide)
    have e22 := r 22#5 (by decide)
    have e23 := r 23#5 (by decide)
    have e26 := r 26#5 (by decide)
    have e27 := r 27#5 (by decide)
    have efp := hk'.2.1
    rw [← hsp', ← e20]
    refine ih s' (Fh seed layer tree i c (BitVec.ofNat 32 j) m) (j + 1) layer tree 0#32 i c
      (BitVec.ofNat 32 j) F target post (by simp) (by omega) hpc' hrun' hal'
      (by rw [e28, h28, hsp']) (by rw [e26, h26, hsp']) (by rw [efp, h29, hsp'])
      (by rw [e22, hl]) (by rw [e23, ht]) (by rw [e21, hi]) (by rw [e27, hc])
      (by rw [hx24']; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have := hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp') (hk'.trans hk2)
    rw [hsp2, hsp', e20] at *
    exact this

/-! ## Addresses in memory -/

/-- An address's 28 bytes as the cells the code stores: the tree, then five 32-bit words. -/
abbrev Cells (a o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) : SepProp :=
  (a ↦₆₄ o0) ∗ ((a + 8#64) ↦₃₂ o1) ∗ ((a + 12#64) ↦₃₂ o2) ∗ ((a + 16#64) ↦₃₂ o3) ∗
  ((a + 20#64) ↦₃₂ o4) ∗ ((a + 24#64) ↦₃₂ o5)

theorem cells_at (a tree : BitVec 64) (layer typ kp w2 w3 : BitVec 32) :
    Cells a tree layer typ kp w2 w3 = At a layer tree typ kp w2 w3 := by
  simp only [Cells, At]
  rw [show a + 12#64 = a + 8#64 + 4#64 from by rw [BitVec.add_assoc]; rfl, merge32R]

theorem mem28 (a : BitVec 64) :
    memRegion a 28 = ∃∗ o5 : BitVec 32, ∃∗ o4 : BitVec 32, ∃∗ o3 : BitVec 32, ∃∗ o2 : BitVec 32,
      ∃∗ o1 : BitVec 32, ∃∗ o0 : BitVec 64, Cells a o0 o1 o2 o3 o4 o5 := by
  rw [show memRegion a 28 = memRegion a (8 + (4 + (4 + (4 + (4 + 4))))) from rfl,
    memRegion_split a 8 (4 + (4 + (4 + (4 + 4)))) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8) 4 (4 + (4 + (4 + 4))) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 4 (4 + (4 + 4)) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 4 (4 + 4)
      (by decide),
    memRegion_split (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 +
      BitVec.ofNat 64 4) 4 4 (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right,
    Cells, BitVec.add_assoc, BitVec.reduceAdd]

theorem at_mem (a tree : BitVec 64) (layer typ kp w2 w3 : BitVec 32) :
    At a layer tree typ kp w2 w3 ⊢ memRegion a 28 := by
  rw [← cells_at, mem28]
  exact Entails.trans (Entails.trans (Entails.trans (Entails.trans (Entails.trans
    (Entails.sepExists_intro (P := fun o0 => Cells a o0 layer typ kp w2 w3) tree)
    (Entails.sepExists_intro (P := fun o1 => ∃∗ o0, Cells a o0 o1 typ kp w2 w3) layer))
    (Entails.sepExists_intro (P := fun o2 => ∃∗ o1, ∃∗ o0, Cells a o0 o1 o2 kp w2 w3) typ))
    (Entails.sepExists_intro (P := fun o3 => ∃∗ o2, ∃∗ o1, ∃∗ o0, Cells a o0 o1 o2 o3 w2 w3) kp))
    (Entails.sepExists_intro (P := fun o4 => ∃∗ o3, ∃∗ o2, ∃∗ o1, ∃∗ o0, Cells a o0 o1 o2 o3 o4 w3)
      w2))
    (Entails.sepExists_intro
      (P := fun o5 => ∃∗ o4, ∃∗ o3, ∃∗ o2, ∃∗ o1, ∃∗ o0, Cells a o0 o1 o2 o3 o4 o5) w3)

/-! ## The PRF call -/

theorem call_thash16 (h : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (out src a vp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (v : List (BitVec 8))
    (hv : v.length = 16)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b568#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 16) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 992 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
        Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 992 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, src, a, vp, seed, layer, tree, typ, kp, w2, w3, v)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Thash16.thash16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hseed, hv⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Thash16.thash16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Thash16.thash16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Thash16.thash16Spec, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `sk = PRF(PK.seed, SK.seed, ADRS)` for chain `c` into `sp + 320`, then `j = 0`. -/
theorem cprf (h : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) (c : Nat) (hc : c < 35)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c33c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h11 : (s.readReg64 (.gpr 11#5)).truncate 32 = 5#32)
    (hl : (s.readReg64 (.gpr 22#5)).truncate 32 = layer) (ht : s.readReg64 (.gpr 23#5) = tree)
    (hi : (s.readReg64 (.gpr 21#5)).truncate 32 = i) (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = 0x22c36c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 24#5) = 0#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ
            Spec.shake256 (seed ++ (toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32).bytes ++ sk) 16) ∗
         At (s.sp + 576#64) layer tree 5#32 i (BitVec.ofNat 32 c) 0#32 ∗
         ((s.sp + 24#64) ↦₆₄ skp) ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 992 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 320#64) 16 ∗ Cells (s.sp + 576#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 24#64) ↦₆₄ skp) ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
       Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 992 ∗ F) post := by
  have hcode := xmss16_hasCode
  simp only [Cells]
  wp_sym_steps 11
  have hC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [hC, show s.sp + 576#64 + 12#64 = s.sp + 576#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (call_thash16 h _ (s.sp + 320#64) (s.readReg64 (.gpr 20#5))
    (s.sp + 576#64) skp seed hseed layer tree 5#32 i (BitVec.ofNat 32 c) 0#32
    sk hsk (((s.sp + 24#64) ↦₆₄ skp) ∗ F) 0x22c368#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  wp_sym_steps 1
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
/-- The chain's end, copied to `sp + 576`, absorbed into the public-key sponge at `sp + 112`. -/
theorem cpk (s : State) (v : List (BitVec 8)) (hv : v.length = 16) (A : Sponge.Lanes)
    (hA : A.length = 25) (k : Nat) (hk : k < 136) (d0 d1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c4a4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = s.sp + 112#64) (h26 : s.readReg64 (.gpr 26#5) = s.sp + 576#64)
    (hnext : ∀ s' : State, s'.pc = 0x22c32c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = s.sp + 112#64 → s'.readReg64 (.gpr 26#5) = s.sp + 576#64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 112#64) ↦₆₄* (Sponge.absorbL (A, k) v).1) ∗
         ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k) v).2) ∗
         ((s.sp + 320#64) ↦ₛ v) ∗ ((s.sp + 576#64) ↦ₛ v) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 320#64) ↦ₛ v) ∗ ((s.sp + 576#64) ↦₆₄ d0) ∗ ((s.sp + 584#64) ↦₆₄ d1) ∗
       rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  obtain ⟨z0, z1, hz, hzm⟩ := exists_unpack64_of_length_16 hv
  rw [hzm, show s.sp + 320#64 + 8#64 = s.sp + 328#64 from by rw [BitVec.add_assoc]; rfl]
  have hcode := xmss16_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (pkl_loop v hv 15 _ (s.sp + 112#64) (s.sp + 576#64) A k 0
    (((s.sp + 320#64) ↦ₛ v) ∗ F) target post hA hk rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  · simp [wp_norm, h25]
  intro sf hpcf hrunf half hspf hx8f hx26f hx25f hkf
  simp only [wp_norm, List.drop_zero] at hspf hx26f hx25f
  have hk := hkf
  obtain ⟨hr, hfp, hv'⟩ := hk
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf hx25f hx26f ⟨fun r hr' => ?_, ?_, ?_⟩)
  · simp only [Inv_pkl, List.drop_zero, hspf]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with h | h | h | h | h | h <;> subst h <;>
      (rw [hr _ (by decide)]; simp [wp_norm])
  · rw [hfp]; simp [wp_norm]
  · rw [hv']; simp [wp_norm]

/-! ## The chain loop body -/

theorem sepWP_mem28 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32),
      SepWP Harness.Text.textProg target s (Cells a o0 o1 o2 o3 o4 o5 ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 28 ∗ R) post := by
  rw [mem28]
  simp only [sepExists_sepConj_left]
  exact SepWP.exists_elim fun o5 => SepWP.exists_elim fun o4 => SepWP.exists_elim fun o3 =>
    SepWP.exists_elim fun o2 => SepWP.exists_elim fun o1 => SepWP.exists_elim fun o0 =>
      h o0 o1 o2 o3 o4 o5

theorem sepWP_mem16 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ d0 d1 : BitVec 64,
      SepWP Harness.Text.textProg target s ((a ↦₆₄ d0) ∗ ((a + 8#64) ↦₆₄ d1) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 16 ∗ R) post := by
  rw [show memRegion a 16 = memRegion a (8 + 8) from rfl, memRegion_split a 8 8 (by decide),
    memRegion_eight a, memRegion_eight (a + BitVec.ofNat 64 8)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  exact SepWP.exists_elim fun x => SepWP.exists_elim fun y => by
    first | exact h x y | exact h y x

theorem m576a (x : BitVec 64) :
    memRegion (x + 576#64) 208 = memRegion (x + 576#64) 28 ∗ memRegion (x + 604#64) 180 := by
  rw [show memRegion (x + 576#64) 208 = memRegion (x + 576#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

theorem m576b (x : BitVec 64) :
    memRegion (x + 576#64) 208 =
      memRegion (x + 576#64) 16 ∗ memRegion (x + 592#64) 192 := by
  rw [show memRegion (x + 576#64) 208 = memRegion (x + 576#64) (16 + 192) from rfl,
    memRegion_split _ 16 192 (by decide), BitVec.add_assoc]; rfl

theorem f992 (x : BitVec 64) :
    stackFrameAt x 992 = stackFrameAt x 512 ∗ stackFrameAt (x - 512#64) 480 := by
  rw [show (992 : Nat) = 512 + 480 from rfl, stackFrameAt_split x 512 480]

theorem f512 (x : BitVec 64) :
    stackFrameAt x 512 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 := by
  rw [show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split x 176 336]

/-- The PRF output: chain `c`'s start. -/
abbrev skC (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32).bytes ++ sk) 16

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

theorem atom_weaken {target : BitVec 64} {s : State} {P P' R : SepProp}
    {post : State → SepProp → Prop} (h : P ⊢ P')
    (k : SepWP Harness.Text.textProg target s (P' ∗ R) post) :
    SepWP Harness.Text.textProg target s (P ∗ R) post :=
  SepWP.weaken_pre (sepConj_mono_left h) k

theorem pkSt_succ (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) :
    Sponge.absorbL ((pkSt seed sk layer tree i c).1, (pkSt seed sk layer tree i c).2)
      (vC seed sk layer tree i c) = pkSt seed sk layer tree i (c + 1) := by
  simp only [pkSt, tmpL, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Sponge.absorbL_append]

theorem beq_succ (c n : Nat) (hc : c < n) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 c + 1#64 == BitVec.ofNat 64 n) = decide (c + 1 = n) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem succ_ofNat (c : Nat) (hc : c + 1 < 2 ^ 64) :
    BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

/-- The leaf loop's memory at chain `c`. -/
abbrev InvC (sp seedp skp : BitVec 64) (seed sk : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (i : BitVec 32) (c : Nat) (F : SepProp) : SepProp :=
  ((sp + 112#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
  ((sp + 312#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
  memRegion (sp + 320#64) 16 ∗ memRegion (sp + 336#64) 28 ∗ memRegion (sp + 368#64) 208 ∗
  memRegion (sp + 576#64) 208 ∗ ((sp + 24#64) ↦₆₄ skp) ∗ TabS sp ∗ (seedp ↦ₛ seed) ∗
  (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt sp 992 ∗ F

/-- The leaf loop's registers. -/
structure RegsC (s : State) (seedp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (i : BitVec 32) : Prop where
  r11 : (s.readReg64 (.gpr 11#5)).truncate 32 = 5#32
  r20 : s.readReg64 (.gpr 20#5) = seedp
  r21 : (s.readReg64 (.gpr 21#5)).truncate 32 = i
  r22 : (s.readReg64 (.gpr 22#5)).truncate 32 = layer
  r23 : s.readReg64 (.gpr 23#5) = tree
  r25 : s.readReg64 (.gpr 25#5) = s.sp + 112#64
  r26 : s.readReg64 (.gpr 26#5) = s.sp + 576#64
  r28 : s.readReg64 (.gpr 28#5) = s.sp + 368#64
  r29 : s.readReg64 (.gpr 29#5) = s.sp + 320#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- One WOTS+ chain: `PRF`, fifteen `F`s, absorb into the public-key sponge, next `c`. -/
theorem cbody (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (ht16 : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (seedp skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) (hc : c < 35) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c33c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsC s seedp layer tree i) (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 35 then 0x22c510#64 else 0x22c33c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      RegsC s' seedp layer tree i → s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (c + 1) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s' (InvC s.sp seedp skp seed sk layer tree i (c + 1) F) post) :
    SepWP Harness.Text.textProg target s (InvC s.sp seedp skp seed sk layer tree i c F) post := by
  have hst := result_length seed layer tree 1#32 i 0#32 0#32
  have hA : (pkSt seed sk layer tree i c).1.length = 25 := Sponge.absorbL_length _ _ hst
  have hk : (pkSt seed sk layer tree i c).2 < 136 := Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))
  simp only [InvC]
  rw [m576a]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 576#64) 28 ∗
    (((s.sp + 112#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
     ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
     memRegion (s.sp + 320#64) 16 ∗ memRegion (s.sp + 336#64) 28 ∗
     memRegion (s.sp + 368#64) 208 ∗ memRegion (s.sp + 604#64) 180 ∗ ((s.sp + 24#64) ↦₆₄ skp) ∗
     TabS s.sp ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
     stackFrameAt s.sp 992 ∗ F)) (by ac_rfl) ?_
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine sepWP_of_pre_eq ?_ (cprf ht16 s seed sk hseed hsk skp layer tree i c hc o0 o1 o2 o3 o4 o5
    (((s.sp + 112#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
     ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
     memRegion (s.sp + 336#64) 28 ∗ memRegion (s.sp + 368#64) 208 ∗
     memRegion (s.sp + 604#64) 180 ∗ TabS s.sp ∗ F)
    target post hpc hrun hal hR.r11 hR.r22 hR.r23 hR.r21 h27 ?_)
  · rw [hR.r20]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hx24 hk1
  rw [hR.r20]
  wp_reframe [memRegion (s.sp + 336#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [cells_at]
  have k20 := hk1.1 20#5 (by decide)
  have k21 := hk1.1 21#5 (by decide)
  have k22 := hk1.1 22#5 (by decide)
  have k23 := hk1.1 23#5 (by decide)
  have k25 := hk1.1 25#5 (by decide)
  have k26 := hk1.1 26#5 (by decide)
  have k27 := hk1.1 27#5 (by decide)
  have k28 := hk1.1 28#5 (by decide)
  have kfp := hk1.2.1
  have hcC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [f992]
  refine SepWP.weaken_pre ?_ (fchain hmc h16 seed hseed layer tree i (BitVec.ofNat 32 c) 14 s1
    (skC seed sk layer tree i c) 0 o1 o0 o2 o3 o4 o5
    (((s.sp + 112#64) ↦₆₄* (pkSt seed sk layer tree i c).1) ∗
     ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk layer tree i c).2) ∗
     ((s.sp + 24#64) ↦₆₄ skp) ∗ (skp ↦ₛ sk) ∗ Thash16.Tables2 ∗
     stackFrameAt (s.sp - 512#64) 480 ∗ F)
    target post (by simp) rfl hpc1 hrun1 hal1
    (by rw [k28, hR.r28, hsp1]) (by rw [k26, hR.r26, hsp1]) (by rw [kfp, hR.r29, hsp1])
    (by rw [k22, hR.r22]) (by rw [k23, hR.r23]) (by rw [k21, hR.r21]) (by rw [k27, h27, hcC])
    (by rw [hx24]) ?_)
  · simp only [hsp1, k20, hR.r20]; sep_entail
  intro s2 hpc2 hrun2 hal2 hsp2 hk2
  rw [hsp1, k20, hR.r20, f512, m576b]
  wp_reframe [memRegion (s.sp + 576#64) 16]
  refine sepWP_mem16 fun d0 d1 => ?_
  have hv := chainH_length seed layer tree i (BitVec.ofNat 32 c) 15 0 (skC seed sk layer tree i c)
    (by simp)
  have l25 := hk2.1 25#5 (by decide)
  have l26 := hk2.1 26#5 (by decide)
  refine SepWP.weaken_pre ?_ (cpk s2 (vC seed sk layer tree i c) hv (pkSt seed sk layer tree i c).1
    hA (pkSt seed sk layer tree i c).2 hk d0 d1
    (At (s.sp + 336#64) layer tree 0#32 i (BitVec.ofNat 32 c) 14#32 ∗ memRegion (s.sp + 368#64) 208 ∗
     memRegion (s.sp + 592#64) 192 ∗ (seedp ↦ₛ seed) ∗ Tables ∗ TabS s.sp ∗
     stackFrameAt (s.sp - 176#64) 336 ∗ ((s.sp + 24#64) ↦₆₄ skp) ∗ (skp ↦ₛ sk) ∗ Thash16.Tables2 ∗
     stackFrameAt (s.sp - 512#64) 480 ∗ F)
    target post hpc2 hrun2 hal2 (by rw [l25, k25, hR.r25, hsp2, hsp1])
    (by rw [l26, k26, hR.r26, hsp2, hsp1]) ?_)
  · rw [hsp2, hsp1]; sep_entail
  intro s3 hpc3 hrun3 hal3 hsp3 hx25 hx26 hk3
  have h27s3 : s3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c := by
    rw [hk3.1 27#5 (by decide), hk2.1 27#5 (by decide), k27, h27]
  have hcode := xmss16_hasCode
  wp_sym_steps 4
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  have hs3 : s3.sp = s.sp := by rw [hsp3, hs2]
  rw [pkSt_succ, hs2]
  wp_reframe [(s.sp + 320#64) ↦ₛ vC seed sk layer tree i c]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  wp_reframe [(s.sp + 576#64) ↦ₛ vC seed sk layer tree i c]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  wp_reframe [At (s.sp + 336#64) layer tree 0#32 i (BitVec.ofNat 32 c) 14#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [InvC]
    rw [f992, f512, m576b]
    sep_entail
  · simp only [wp_norm]
    rw [beq_succ c 35 hc (by decide)]
    simp only [decide_eq_true_eq]
    by_cases h34 : c = 34 <;> simp [h34]
  · simp [wp_norm, hrun3]
  · unfold State.spAligned at *; simpa [wp_norm] using hal3
  · simp [wp_norm, hs3]
  · have k3 := hk3.1
    have k2 := hk2.1
    constructor <;> simp only [wp_norm, hs3]
    · rw [k3 _ (by decide), k2 _ (by decide), k20, hR.r20]
    · rw [k3 _ (by decide), k2 _ (by decide), k21, hR.r21]
    · rw [k3 _ (by decide), k2 _ (by decide), k22, hR.r22]
    · rw [k3 _ (by decide), k2 _ (by decide), k23, hR.r23]
    · rw [hx25, hs2]
    · rw [hx26, hs2]
    · rw [k3 _ (by decide), k2 _ (by decide), k28, hR.r28]
    · rw [hk3.2.1, hk2.2.1, kfp, hR.r29]
  · simp only [wp_norm]; exact succ_ofNat c (by omega)
  · simp only [wp_norm]; rw [hk3.2.2, hk2.2.2, hk1.2.2]

/-- The leaf loop over the chains `c … 34`. -/
theorem cloop (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (ht16 : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (seedp skp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) (n : Nat) :
    ∀ (s : State) (c : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    c + n + 1 = 35 → s.pc = 0x22c33c#64 → s.status = .Running → s.spAligned = true →
    RegsC s seedp layer tree i → s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c →
    (∀ s' : State, s'.pc = 0x22c510#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsC s' seedp layer tree i →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s' (InvC s.sp seedp skp seed sk layer tree i 35 F) post) →
    SepWP Harness.Text.textProg target s (InvC s.sp seedp skp seed sk layer tree i c F) post := by
  induction n with
  | zero =>
    intro s c F target post hcn hpc hrun hal hR h27 hnext
    have hc : c = 34 := by omega
    subst hc
    refine cbody hmc h16 ht16 s seed sk hseed hsk seedp skp layer tree i 34 (by decide) F target post
      hpc hrun hal hR h27 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ hv'
    exact hnext s' (by simpa using hpc') hrun' hal' hsp' hR' hv'
  | succ n ih =>
    intro s c F target post hcn hpc hrun hal hR h27 hnext
    refine cbody hmc h16 ht16 s seed sk hseed hsk seedp skp layer tree i c (by omega) F target post
      hpc hrun hal hR h27 ?_
    intro s' hpc' hrun' hal' hsp' hR' h27' hv'
    have hne : c + 1 ≠ 35 := by omega
    simp only [hne, ite_false] at hpc'
    have := ih s' (c + 1) F target post (by omega) hpc' hrun' hal' hR' h27' (fun s2 h1 h2 h3 h4 h5 h6 =>
      by rw [hsp']; exact hnext s2 h1 h2 h3 (h4.trans hsp') h5 (h6.trans hv'))
    rwa [hsp'] at this

/-! ## The leaf's public key -/

set_option maxHeartbeats 16000000 in
/-- The inlined `finish` of the public-key sponge: copy it to `sp + 576`, pad, permute. -/
theorem lfin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c510#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22c560#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 576#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 776#64) ↦₆₄ pos) ∗ ((s.sp + 112#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 576#64) 208 ∗ ((s.sp + 112#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xmss16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 576#64) (s.sp + 112#64) _ (by omega) _ 0x22c524#64 target post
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
    (((sf.sp + 776#64) ↦₆₄ pos) ∗ ((sf.sp + 112#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) 0x22c560#64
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

open Harness.Shake.Thash16 in
set_option maxHeartbeats 80000000 in
/-- The SIMD extraction of the root's two lanes into `sp + 96` and the sixteen byte stores to
`out = [sp + 16]`. -/
theorem lout (s : State) (out l0 l1 z0 z1 : BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c560#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ (s' : State) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8)
      (z0' z1' : BitVec 64),
      d0 = l0.extractLsb' 0 8 →
      d1 = l0.extractLsb' 8 8 →
      d2 = l0.extractLsb' 16 8 →
      d3 = l0.extractLsb' 24 8 →
      d4 = l0.extractLsb' 32 8 →
      d5 = l0.extractLsb' 40 8 →
      d6 = l0.extractLsb' 48 8 →
      d7 = l0.extractLsb' 56 8 →
      d8 = l1.extractLsb' 0 8 →
      d9 = l1.extractLsb' 8 8 →
      d10 = l1.extractLsb' 16 8 →
      d11 = l1.extractLsb' 24 8 →
      d12 = l1.extractLsb' 32 8 →
      d13 = l1.extractLsb' 40 8 →
      d14 = l1.extractLsb' 48 8 →
      d15 = l1.extractLsb' 56 8 →
      s'.pc = 0x22c290#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
      (((s.sp + 576#64) ↦₆₄ l0) ∗ ((s.sp + 584#64) ↦₆₄ l1) ∗ TabS s.sp ∗ ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 96#64) ↦₆₄ z0') ∗ ((s.sp + 104#64) ↦₆₄ z1') ∗
       (out ↦₈ d0) ∗
       ((out + 1#64) ↦₈ d1) ∗
       ((out + 2#64) ↦₈ d2) ∗
       ((out + 3#64) ↦₈ d3) ∗
       ((out + 4#64) ↦₈ d4) ∗
       ((out + 5#64) ↦₈ d5) ∗
       ((out + 6#64) ↦₈ d6) ∗
       ((out + 7#64) ↦₈ d7) ∗
       ((out + 8#64) ↦₈ d8) ∗
       ((out + 9#64) ↦₈ d9) ∗
       ((out + 10#64) ↦₈ d10) ∗
       ((out + 11#64) ↦₈ d11) ∗
       ((out + 12#64) ↦₈ d12) ∗
       ((out + 13#64) ↦₈ d13) ∗
       ((out + 14#64) ↦₈ d14) ∗
       ((out + 15#64) ↦₈ d15) ∗
       F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 576#64) ↦₆₄ l0) ∗ ((s.sp + 584#64) ↦₆₄ l1) ∗ TabS s.sp ∗ ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 96#64) ↦₆₄ z0) ∗ ((s.sp + 104#64) ↦₆₄ z1) ∗
       (out ↦₈ c0) ∗
       ((out + 1#64) ↦₈ c1) ∗
       ((out + 2#64) ↦₈ c2) ∗
       ((out + 3#64) ↦₈ c3) ∗
       ((out + 4#64) ↦₈ c4) ∗
       ((out + 5#64) ↦₈ c5) ∗
       ((out + 6#64) ↦₈ c6) ∗
       ((out + 7#64) ↦₈ c7) ∗
       ((out + 8#64) ↦₈ c8) ∗
       ((out + 9#64) ↦₈ c9) ∗
       ((out + 10#64) ↦₈ c10) ∗
       ((out + 11#64) ↦₈ c11) ∗
       ((out + 12#64) ↦₈ c12) ∗
       ((out + 13#64) ↦₈ c13) ∗
       ((out + 14#64) ↦₈ c14) ∗
       ((out + 15#64) ↦₈ c15) ∗
       F) post := by
  have hcode := xmss16_hasCode
  simp only [TabS] at hnext ⊢
  wp_sym_steps 58
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  iterate 16 (· neon_byte)
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The leaf's setup: `start::<16>` of the public-key sponge at `sp + 112` with
`ADRS = (layer, tree, WOTS_PK, i, 0, 0)` at `sp + 576`, the shift tables copied to `sp + 32`,
`out` and `SK.seed` saved, and the chain registers set. -/
theorem lset (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) (u0 u1 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c2b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22c33c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      RegsC s' (s.readReg64 (.gpr 20#5))
        ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
        ((s.readReg64 (.gpr 21#5)).truncate 32) →
      s'.readReg64 (.gpr 27#5) = 0#64 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 112#64) ↦₆₄* (result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) 1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32).1) ∗
         ((s.sp + 112#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed
            ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
            ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32).2) ∗
         At (s.sp + 576#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
           ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32 ∗
         ((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 1#5)) ∗
         TabS s.sp ∗ (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 112#64) 208 ∗ Cells (s.sp + 576#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 16#64) ↦₆₄ u0) ∗ ((s.sp + 24#64) ↦₆₄ u1) ∗
       ((s.sp + 32#64) ↦₆₄ t0) ∗ ((s.sp + 40#64) ↦₆₄ t1) ∗ ((s.sp + 48#64) ↦₆₄ t2) ∗
       ((s.sp + 56#64) ↦₆₄ t3) ∗ ((s.sp + 64#64) ↦₆₄ t4) ∗ ((s.sp + 72#64) ↦₆₄ t5) ∗
       ((s.sp + 80#64) ↦₆₄ t6) ∗ ((s.sp + 88#64) ↦₆₄ t7) ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xmss16_hasCode
  simp only [Cells]
  wp_sym_steps 14
  rw [show s.sp + 576#64 + 12#64 = s.sp + 576#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 112#64)
    (s.readReg64 (.gpr 20#5)) (s.sp + 576#64) seed hseed
    ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
    ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32
    (((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 1#5)) ∗
     ((s.sp + 32#64) ↦₆₄ t0) ∗ ((s.sp + 40#64) ↦₆₄ t1) ∗ ((s.sp + 48#64) ↦₆₄ t2) ∗
     ((s.sp + 56#64) ↦₆₄ t3) ∗ ((s.sp + 64#64) ↦₆₄ t4) ∗ ((s.sp + 72#64) ↦₆₄ t5) ∗
     ((s.sp + 80#64) ↦₆₄ t6) ∗ ((s.sp + 88#64) ↦₆₄ t7) ∗ Thash16.Tables2 ∗ F)
    0x22c2e8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  simp only [wp_norm, Thash16.Tables2]
  rw [← hspf]
  simp only [TabS] at hnext
  wp_sym_steps 17
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf, Thash16.Tables2, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, cv]

end Harness.Shake.Xmss16
