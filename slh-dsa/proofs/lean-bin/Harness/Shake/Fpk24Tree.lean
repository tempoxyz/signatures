/-
`fors_pk_from_sig::<24>`'s tree body (`0x22e2b4` to `0x22e2a0`): the leaf `thash` over the
secret-key block, the climb, and the root absorbed into the roots sponge at `sp + 104`.
-/
import Harness.Shake.Fpk24Climb
import Harness.Shake.Fpk24Push
import Harness.Shake.Fpk16Tree
import Harness.Shake.Xmss24Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start24 Harness.Alloc
open Harness.Shake.Xmss16 (Cells cells_at at_mem sepWP_mem28 atom_weaken f512)
open Harness.Shake.Fpk16 (sw_ze lsl_val add_ult tr64 add32_val mul_val)

namespace Harness.Shake.Fpk24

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

/-- The leaf node of tree `i`: `thash` over the secret-key block at `24·x`. -/
def leafN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp 0#32 (BitVec.ofNat 32 ti)).bytes ++
    ProofLib.ByteSlice.slice sig (24 * x) 24) 24

theorem leafN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : (leafN seed layer tree typ kp sig x ti).length = 24 := by
  simp [leafN, Spec.shake256_length]

theorem off24f (x : Nat) (h : 24 * x < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 x <<< 1) <<< 3 = BitVec.ofNat 64 (24 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem ls_ok (n : Nat) (h : n + 25 < 2 ^ 64) :
    ConditionHolds CondCode.LS (addsPState64 (BitVec.ofNat 64 n) 25#64) = true := by
  simp only [ConditionHolds, addsPState64, AddWithCarry64]
  simp
  left
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  omega

/-- `thash::<24>`'s contract. -/
theorem call_thash24b (h : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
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
        rc ∗ stackFrameAt s.sp 1008 ∗ F) post :=
  Xmss24.call_thash24 h s out src a vp seed hseed layer tree typ kp w2 w3 v hv F ret target post
      hpc hrun hal hlr hx0 hx1 hx2 hx3 hnext

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22e2b4` to the climb: the leaf index, the leaf address at `sp + 600`, the bounds check
on the secret-key block, the leaf `thash` into `sp + 312`, then the climb registers. -/
theorem tleaf (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (sigp seedp dp tree z w48 o0 : BitVec 64) (sig seed : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 24) (layer typ kp : BitVec 32)
    (o1 o2 o3 o4 o5 : BitVec 32) (i a : Nat)
    (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32) (ha0 : 0 < a)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 24 * (i * (a + 1)) + 24 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e2b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 a)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 i)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hnext : ∀ s' : State, s'.pc = 0x22e360#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ds[i] + i * 2 ^ a) →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 i) ∗
         ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (i * (a + 1) + 1)) ∗
         ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
         ((s.sp + 72#64) ↦₆₄ tree) ∗
         ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s.sp + 96#64) ↦₆₄ seedp) ∗
         At (s.sp + 600#64) layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
         ((s.sp + 312#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
         (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 32#64) ↦₆₄ z) ∗
       ((s.sp + 48#64) ↦₆₄ w48) ∗
       ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
       ((s.sp + 72#64) ↦₆₄ tree) ∗
       ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 96#64) ↦₆₄ seedp) ∗ Cells (s.sp + 600#64) o0 o1 o2 o3 o4 o5 ∗
       memRegion (s.sp + 312#64) 24 ∗
       (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := fpk24_hasCode
  have hsk : (ProofLib.ByteSlice.slice sig (24 * (i * (a + 1))) 24).length = 24 :=
    ProofLib.ByteSlice.slice_length sig _ 24 hsig
  rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 24 hsig]
  simp only [Cells]
  have hsh : i * 2 ^ a < 2 ^ 32 := by omega
  wp_sym_steps 3
  rw [sw_ze, lsl_val i a (by omega) hsh, add32_val _ _ (by omega)]
  wp_sym_steps 1
  rw [add_ult _ _ (by omega)]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 17
  rw [mul_val i (a + 1) (by omega), off24f _ (by omega), ls_ok _ (by omega)]
  simp only [ite_true]
  wp_sym_steps 1
  have hlo : (BitVec.ofNat 64 sig.length).ult (BitVec.ofNat 64 (24 * (i * (a + 1))) + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [hlo, Bool.false_eq_true, ite_false]
  wp_sym_steps 7
  simp only [tr64]
  refine sepWP_of_pre_eq ?_ (call_thash24b hth _ (s.sp + 312#64) seedp (s.sp + 600#64)
    (sigp + BitVec.ofNat 64 (24 * (i * (a + 1)))) seed hseed layer tree typ kp 0#32
    (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) _ hsk
    (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 48#64) ↦₆₄ w48) ∗
     ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
     ((s.sp + 72#64) ↦₆₄ tree) ∗
     ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
     ((s.sp + 96#64) ↦₆₄ seedp) ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ enc (ds.drop (i + 1))) ∗
     (sigp ↦ₛ List.take (24 * (i * (a + 1))) sig) ∗
     ((sigp + BitVec.ofNat 64 (24 * (i * (a + 1)) + 24)) ↦ₛ List.drop (24 * (i * (a + 1)) + 24) sig) ∗ F)
    0x22e328#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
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
  have h1 : BitVec.ofNat 64 (i * (a + 1)) + 1#64 = BitVec.ofNat 64 (i * (a + 1) + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm, cfp]) ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, leafN, h1]
    rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 24 hsig]
    ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm, *]
  · simp [wp_norm, cv]

theorem f1008 (x : BitVec 64) :
    stackFrameAt x 1008 = stackFrameAt x 512 ∗ stackFrameAt (x - 512#64) 496 := by
  rw [show (1008 : Nat) = 512 + 496 from rfl, stackFrameAt_split x 512 496]

/-- Tree `i`'s root: the leaf at block `x` climbed with the `a` auth blocks after it. -/
abbrev rootN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : List (BitVec 8) × Nat :=
  Climb24.climbR seed layer tree typ kp sig (24 * (x + 1)) 0 a (leafN seed layer tree typ kp sig x ti) ti

theorem rootN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : (rootN seed layer tree typ kp sig a x ti).1.length = 24 :=
  climbR_len seed layer tree typ kp sig _ _ _ _ _ (leafN_length seed layer tree typ kp sig x ti)

/-- The tree loop's invariant at `0x22e2a0`. -/
abbrev TB (sp sigp seedp dp : BitVec 64) (sig seed : List (BitVec 8)) (tree : BitVec 64)
    (layer typ kp : BitVec 32) (ds : List Nat) (a : Nat) (w32 : BitVec 64) (b : Nat)
    (node junk : List (BitVec 8)) (A : Sponge.Lanes) (k : Nat)
    (l : BitVec 32) (t : BitVec 64) (ty kk w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 16#64) ↦₆₄ dp) ∗ ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((sp + 32#64) ↦₆₄ w32) ∗
  (dp ↦ₛ enc ds) ∗ ((sp + 104#64) ↦₆₄* A) ∗ ((sp + 304#64) ↦₆₄ BitVec.ofNat 64 k) ∗
  stackFrameAt (sp - 512#64) 496 ∗
  CInv sp sigp seedp (BitVec.ofNat 64 a) sig seed b tree layer typ kp node junk l t ty kk w2 w3 F

/-- The registers a pass of the tree loop keeps. -/
abbrev KT : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One pass of the tree loop, `0x22e2b4` to `0x22e2a0`: tree `i`'s root absorbed at `sp + 104`. -/
theorem tree_body (hmc : MemcpyOk) (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (sigp seedp dp tree z : BitVec 64) (sig seed node junk : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 24) (hnode : node.length = 24) (hjunk : junk.length = 24)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b0 i a : Nat)
    (ha0 : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 24 * (i * (a + 1)) + 24 + 24 * a ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e2b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 a)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 i)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 104#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 336#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 312#64)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 392#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ (s' : State) (junk' : List (BitVec 8)) (l : BitVec 32) (t : BitVec 64)
        (ty kk w2 w3 : BitVec 32), junk'.length = 24 →
      s'.pc = 0x22e2a0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = dp →
      KeepRegsV KT s s' →
      SepWP Harness.Text.textProg target s'
        (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a (BitVec.ofNat 64 i) (i * (a + 1) + 1)
          (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 junk'
          (Sponge.absorbL (A, k) (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).1
          (Sponge.absorbL (A, k) (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).2
          l t ty kk w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a z b0 node junk A k l0 t0 ty0 k0 h0 i0 F) post := by
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  wp_reframe [(s.sp + 312#64) ↦ₛ node]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hnode) ?_
  wp_reframe [memRegion (s.sp + 600#64) 28]
  try simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine SepWP.weaken_pre ?_ (tleaf hth s sigp seedp dp tree z (BitVec.ofNat 64 b0) o0 sig seed ds hseed
    layer typ kp o1 o2 o3 o4 o5 i a ha24 hi hds hi32 ha0 hti (by omega) hsl
    (((s.sp + 16#64) ↦₆₄ dp) ∗ ((s.sp + 104#64) ↦₆₄* A) ∗ ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 k) ∗
     ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 a) ∗
     ((s.sp + 336#64) ↦ₛ junk) ∗ memRegion (s.sp + 808#64) 24 ∗
     At (s.sp + 360#64) l0 t0 ty0 k0 h0 i0 ∗ memRegion (s.sp + 392#64) 208 ∗
     memRegion (s.sp + 628#64) 180 ∗ F)
    target post hpc hrun hal hx8 hx11 hx29 hx23 ?_)
  · rw [f1008]; sep_entail
  intro s1 hpc1 hrun1 hal1 hsp1 h25a h29a hk1
  wp_reframe [At (s.sp + 600#64) layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a))]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (cloop hmc hst s1 sigp seedp (BitVec.ofNat 64 a) tree sig seed _ junk hseed
    (leafN_length seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) hjunk layer typ kp
    l0 t0 ty0 k0 h0 i0 (i * (a + 1) + 1) 0 a (ds[i] + i * 2 ^ a) ha0 (by simp) (by omega) (by omega) hsl hti
    (((s.sp + 16#64) ↦₆₄ dp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 i) ∗ (dp ↦ₛ enc ds) ∗
     ((s.sp + 104#64) ↦₆₄* A) ∗ ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 k) ∗
     stackFrameAt (s.sp - 512#64) 496 ∗ F)
    target post hpc1 hrun1 hal1 h25a h29a
    (by rw [hk1.1 20#5 (by decide), h20, hsp1])
    (by rw [hk1.1 22#5 (by decide), h22, hsp1])
    (by rw [hk1.1 24#5 (by decide), h24, hsp1])
    (by rw [hk1.1 21#5 (by decide), h21, hsp1])
    (by rw [hk1.1 28#5 (by decide), h28, hsp1]) ?_)
  · rw [hsp1, f1008]; sep_entail
  intro s2 junk' hj' hpc2 hrun2 hal2 hsp2 h25b h29b hk2
  have hk12 : KeepRegsV KT s s2 := (KeepRegsV.trans hk1 hk2)
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  rw [hsp1]
  have hcode := fpk24_hasCode
  unfold CInv PairG
  wp_reframe [(s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 k, (s.sp + 16#64) ↦₆₄ dp, stackFrameAt s.sp 512]
  wp_sym_steps 4
  rw [f512]
  refine SepWP.weaken_pre ?_ (rl_loop (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1
    hroot 23 _ (s.sp + 104#64) (s.sp + 312#64) A k 0
    (((s.sp + 16#64) ↦₆₄ dp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 i) ∗ (dp ↦ₛ enc ds) ∗
     stackFrameAt (s.sp - 512#64) 496 ∗ stackFrameAt (s.sp - 176#64) 336 ∗
     ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (i * (a + 1) + 1)) ∗
     ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s.sp + 80#64) ↦₆₄ sigp) ∗
     ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗ ((s.sp + 60#64) ↦₃₂ typ) ∗
     ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 a) ∗
     ((s.sp + 336#64) ↦ₛ junk') ∗ memRegion (s.sp + 808#64) 24 ∗
     (sigp ↦ₛ sig) ∗ ((s.sp + 96#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗
     At (s.sp + 360#64) layer tree typ kp (BitVec.ofNat 32 (0 + a))
       (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     memRegion (s.sp + 392#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗ Tables ∗ F)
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
  have hkf' : KeepRegsV KT s sf := by
    refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [hx19f, h19])
        | (rw [hx22f, h22])
        | (rw [hkf.1 _ (by decide)]; simpa [wp_norm] using hk12.1 _ (by decide))
    · rw [hkf.2.2]; simpa [wp_norm] using hk12.2.2
  have h29f : sf.readReg64 (.gpr 29#5) = dp := by
    have := hkf.2.1; simp [wp_norm] at this; simpa [wp_norm] using this
  refine SepWP.weaken_pre ?_ (hnext sf junk' layer tree typ kp (BitVec.ofNat 32 (0 + a))
    (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2)
    hj' hpcf hrunf half hspf' h29f hkf')
  unfold TB CInv PairG
  simp only [wp_norm, -reduceStackFrameAt, hs2, List.drop_zero]
  rw [f512]
  sep_entail

end Harness.Shake.Fpk24
