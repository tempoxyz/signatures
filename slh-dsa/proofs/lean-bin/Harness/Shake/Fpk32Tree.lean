/-
`fors_pk_from_sig::<32>`'s tree body (`0x230b94` to `0x230b80`): the leaf `thash` over the
secret-key block, the climb, and the root absorbed into the roots sponge at `sp + 0x70`.
-/
import Harness.Shake.Fpk32Climb
import Harness.Shake.Fpk32Push
import Harness.Shake.Fpk16Tree
import Harness.Shake.Wots32Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk32

arm64_proof_prelude

/-- The `i`-th digit of the encoded `Vec<u32>` as its own cell. -/
theorem enc_focus (dp : BitVec 64) (ds : List Nat) (i : Nat) (h : i < ds.length) :
    (dp ↦ₛ enc ds) =
      ((dp + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗
      ((dp ↦ₛ enc (ds.take i)) ∗ ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ enc (ds.drop (i + 1)))) := by
  have hds : ds = ds.take i ++ ds[i] :: ds.drop (i + 1) := by
    simp
  have he : enc ds = enc (ds.take i) ++ (unpack32 (BitVec.ofNat 32 ds[i]) ++ enc (ds.drop (i + 1))) := by
    calc enc ds = enc (ds.take i ++ ds[i] :: ds.drop (i + 1)) := congrArg enc hds
      _ = _ := by simp only [enc, List.flatMap_append, List.flatMap_cons]
  have hti : (ds.take i).length = i := List.length_take_of_le (by omega)
  rw [he, pointsToBytes_append, pointsToBytes_append, enc_length, hti, unpack32_length,
    ← pointsTo32_eq_pointsToBytes, BitVec.add_assoc,
    show BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * i + 4) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  ac_rfl

/-- The leaf node of tree `i`: `thash` over the secret-key block at `32·x`. -/
def leafN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp 0#32 (BitVec.ofNat 32 ti)).bytes ++
    ProofLib.ByteSlice.slice sig (32 * x) 32) 32

theorem leafN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : (leafN seed layer tree typ kp sig x ti).length = 32 := by
  simp [leafN, Spec.shake256_length]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x230b94` to the climb: the leaf index, the leaf address at `sp + 0x270`, the bounds check
on the secret-key block, the leaf `thash` into `sp + 0x140`, then the climb registers. -/
theorem tleaf (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (s : State) (sigp seedp dp tree z o0 : BitVec 64) (sig seed : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 32) (layer typ kp : BitVec 32)
    (o1 o2 o3 o4 o5 : BitVec 32) (i a b0 : Nat)
    (ha32 : a < 32) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32) (ha0 : 0 < a)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 32 * (i * (a + 1)) + 32 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230b94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 i)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hnext : ∀ s' : State, s'.pc = 0x230c30#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ds[i] + i * 2 ^ a) →
      KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsH s.sp (i * (a + 1) + 1) sig.length sigp tree layer typ kp ∗
         ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
         ((s.sp + 104#64) ↦₆₄ seedp) ∗
         At (s.sp + 624#64) layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
         ((s.sp + 320#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
         (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsH s.sp b0 sig.length sigp tree layer typ kp ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 40#64) ↦₆₄ z) ∗
       ((s.sp + 104#64) ↦₆₄ seedp) ∗ Cells (s.sp + 624#64) o0 o1 o2 o3 o4 o5 ∗
       memRegion (s.sp + 320#64) 32 ∗
       (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := fpk32_hasCode
  have hsk : (ProofLib.ByteSlice.slice sig (32 * (i * (a + 1))) 32).length = 32 :=
    ProofLib.ByteSlice.slice_length sig _ 32 hsig
  rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 32 hsig]
  simp only [Cells, SlotsH]
  have hsh : i * 2 ^ a < 2 ^ 32 := by omega
  wp_sym_steps 3
  rw [Fpk16.sw_ze, Fpk16.lsl_val i a (by omega) hsh, Fpk16.add32_val _ _ (by omega)]
  wp_sym_steps 1
  rw [Fpk16.add_ult _ _ (by omega)]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 14
  have hlo : (BitVec.ofNat 64 sig.length).ule (BitVec.ofNat 64 (32 * (i * (a + 1)) + 31)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [Fpk16.mul_val i (a + 1) (by omega), bfi_val _ (by omega)]
  wp_sym_steps 10
  simp only [Fpk16.tr64]
  rw [shl5_val _ (by omega)]
  refine sepWP_of_pre_eq ?_ (Wots32.call_thash32 hth _ (s.sp + 320#64) seedp (s.sp + 624#64)
    (sigp + BitVec.ofNat 64 (32 * (i * (a + 1)))) seed hseed layer tree typ kp 0#32
    (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) _ hsk
    (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 b0) ∗ ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
     ((s.sp + 88#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗
     ((s.sp + 68#64) ↦₃₂ typ) ∗ ((s.sp + 72#64) ↦₃₂ kp) ∗
     ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 104#64) ↦₆₄ seedp) ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ enc (ds.drop (i + 1))) ∗
     (sigp ↦ₛ List.take (32 * (i * (a + 1))) sig) ∗
     ((sigp + BitVec.ofNat 64 (32 * (i * (a + 1)) + 32)) ↦ₛ List.drop (32 * (i * (a + 1)) + 32) sig) ∗ F)
    0x230c04#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [← cells_at]
    simp only [wp_norm, Cells, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [hx23] at c23
  wp_sym_steps 5
  have h1 : BitVec.ofNat 64 (i * (a + 1)) + 1#64 = BitVec.ofNat 64 (i * (a + 1) + 1) := add1 _
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm, cfp]) ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, leafN, SlotsH, h1]
    rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 32 hsig]
    ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm, *]
  · simp [wp_norm, cv]

/-- Tree `i`'s root: the leaf at block `x` climbed with the `a` auth blocks after it. -/
abbrev rootN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : List (BitVec 8) × Nat :=
  Climb32.climbR seed layer tree typ kp sig (32 * (x + 1)) 0 a (leafN seed layer tree typ kp sig x ti) ti

theorem rootN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : (rootN seed layer tree typ kp sig a x ti).1.length = 32 :=
  Climb32.climbF_length seed layer tree typ kp sig _ (leafN seed layer tree typ kp sig x ti, ti) _
    (leafN_length seed layer tree typ kp sig x ti)

theorem f1008 (x : BitVec 64) :
    stackFrameAt x 1008 = stackFrameAt x 512 ∗ stackFrameAt (x - 512#64) 496 := by
  rw [show (1008 : Nat) = 512 + 496 from rfl, stackFrameAt_split x 512 496]

theorem m624 (x : BitVec 64) :
    memRegion (x + 624#64) 208 = memRegion (x + 624#64) 28 ∗ memRegion (x + 652#64) 180 := by
  rw [show memRegion (x + 624#64) 208 = memRegion (x + 624#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

/-- The tree loop's invariant at `0x230b80`. -/
abbrev TB (sp sigp seedp dp : BitVec 64) (sig seed : List (BitVec 8)) (tree : BitVec 64)
    (layer typ kp : BitVec 32) (ds : List Nat) (a : Nat) (w40 : BitVec 64) (b0 : Nat)
    (node junk ob : List (BitVec 8)) (A : Sponge.Lanes) (k : Nat)
    (l : BitVec 32) (t : BitVec 64) (ty kk w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 24#64) ↦₆₄ dp) ∗ ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((sp + 40#64) ↦₆₄ w40) ∗
  (dp ↦ₛ enc ds) ∗ ((sp + 112#64) ↦₆₄* A) ∗ ((sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
  stackFrameAt (sp - 512#64) 496 ∗
  CInv sp sigp seedp (BitVec.ofNat 64 a) sig seed b0 tree layer typ kp node junk ob l t ty kk w2 w3 F

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One pass of the tree loop, `0x230b94` to `0x230b80`: tree `i`'s root absorbed at `sp + 0x70`. -/
theorem tree_body (hmc : MemcpyOk) (h32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 Start32.start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (s : State) (sigp seedp dp tree z : BitVec 64) (sig seed node junk ob : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 32) (hnode : node.length = 32) (hjunk : junk.length = 32)
    (hob : ob.length = 32)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32) (i a b0 : Nat)
    (ha0 : 0 < a) (ha32 : a < 32) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 32 * (i * (a + 1)) + 32 + 32 * a ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230b94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 i)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 112#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 352#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 320#64) (h24 : s.readReg64 (.gpr 24#5) = s.sp + 416#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ (s' : State) (junk' : List (BitVec 8)), junk'.length = 32 →
      s'.pc = 0x230b80#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = dp →
      KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a (BitVec.ofNat 64 i) (i * (a + 1) + 1)
          (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 junk'
          (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1
          (Sponge.absorbL (A, k) (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).1
          (Sponge.absorbL (A, k) (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).2
          layer tree typ kp (BitVec.ofNat 32 a)
          (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) F) post) :
    SepWP Harness.Text.textProg target s
      (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a z b0 node junk ob A k l0 t0 ty0 k0 h0 i0 F) post := by
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  wp_reframe [(s.sp + 320#64) ↦ₛ node]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hnode) ?_
  rw [m624]
  wp_reframe [memRegion (s.sp + 624#64) 28]
  try simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine SepWP.weaken_pre ?_ (tleaf hth s sigp seedp dp tree z o0 sig seed ds hseed layer typ kp
    o1 o2 o3 o4 o5 i a b0 ha32 hi hds hi32 ha0 hti (by omega) hsl
    (((s.sp + 24#64) ↦₆₄ dp) ∗ ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
     ((s.sp + 352#64) ↦ₛ junk) ∗ At (s.sp + 384#64) l0 t0 ty0 k0 h0 i0 ∗ memRegion (s.sp + 416#64) 208 ∗
     memRegion (s.sp + 652#64) 180 ∗ ((s.sp + 832#64) ↦ₛ ob) ∗
     ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 a) ∗ F)
    target post hpc hrun hal hx9 hx10 hx29 hx23 ?_)
  · rw [f1008]; simp only [SlotsH, At, Tables, -reduceStackFrameAt]; sep_entail
  intro s1 hpc1 hrun1 hal1 hsp1 h25a h29a hk1
  wp_reframe [At (s.sp + 624#64) layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a))]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (cloop hmc h32 s1 sigp seedp (BitVec.ofNat 64 a) tree sig seed _ junk ob hseed
    (leafN_length seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) hjunk hob layer typ kp
    l0 t0 ty0 k0 h0 i0 (i * (a + 1) + 1) 0 a (ds[i] + i * 2 ^ a) ha0 (by simp) (by omega) (by omega) hsl hti
    (((s.sp + 24#64) ↦₆₄ dp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ (dp ↦ₛ enc ds) ∗
     ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
     stackFrameAt (s.sp - 512#64) 496 ∗ F)
    target post hpc1 hrun1 hal1 h25a h29a
    (by rw [hk1.1 20#5 (by decide), h20, hsp1])
    (by rw [hk1.1 21#5 (by decide), h21, hsp1])
    (by rw [hk1.1 22#5 (by decide), h22, hsp1])
    (by rw [hk1.1 24#5 (by decide), h24, hsp1])
    (by rw [hk1.1 28#5 (by decide), h28, hsp1]) ?_)
  · rw [hsp1, f1008]; simp only [CInv, PairF, SlotsH, At, Tables, -reduceStackFrameAt]; rw [m624]
    sep_entail
  intro s2 junk' hj' hpc2 hrun2 hal2 hsp2 h25b h29b hk2
  have hk12 : KeepRegsV KS s s2 := hk1.trans hk2
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  rw [hsp1]
  have hcode := fpk32_hasCode
  wp_reframe [(s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k, (s.sp + 24#64) ↦₆₄ dp, stackFrameAt s.sp 512]
  wp_sym_steps 4
  rw [f512]
  refine SepWP.weaken_pre ?_ (rl_loop (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1
    hroot 31 _ (s.sp + 112#64) (s.sp + 320#64) A k 0
    (((s.sp + 24#64) ↦₆₄ dp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ (dp ↦ₛ enc ds) ∗
     stackFrameAt (s.sp - 512#64) 496 ∗ stackFrameAt (s.sp - 176#64) 336 ∗
     SlotsH s.sp (i * (a + 1) + 1) sig.length sigp tree layer typ kp ∗ ((s.sp + 352#64) ↦ₛ junk') ∗
     (sigp ↦ₛ sig) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗
     At (s.sp + 384#64) layer tree typ kp (BitVec.ofNat 32 (0 + a))
       (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     memRegion (s.sp + 416#64) 208 ∗ memRegion (s.sp + 624#64) 208 ∗
     ((s.sp + 832#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 a) ∗ Tables ∗ F)
    target post hA hk (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hs2]; sep_entail
  · simp [wp_norm, hs2]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hk12.1 22#5 (by decide), h22]
  · simp [wp_norm, hk12.1 19#5 (by decide), h19]
  intro sf hpcf hrunf half hspf hx8f hx22f hx19f hkf
  have hspf' : sf.sp = s.sp := by rw [hspf]; simp [wp_norm, hs2]
  have hkf' : KeepRegsV KS s sf := by
    refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [hkf.1 _ (by decide)]; simpa [wp_norm] using hk12.1 _ (by decide))
        | (rw [hx22f, h22])
        | (rw [hx19f, h19])
    · rw [hkf.2.2]; simpa [wp_norm] using hk12.2.2
  refine SepWP.weaken_pre ?_ (hnext sf junk' hj' hpcf hrunf half hspf' ?_ hkf')
  · unfold TB CInv PairF
    simp only [wp_norm, -reduceStackFrameAt, hs2, Nat.zero_add]
    rw [f512]
    sep_entail
  · rw [show sf.readReg64 (.gpr 29#5) = sf.readReg64 Reg.fp from rfl, hkf.2.1]; simp [wp_norm]

end Harness.Shake.Fpk32
