/-
`fors_pk_from_sig::<16>`'s tree body (`0x22ba18` to `0x22ba00`): the leaf `thash` over the
secret-key block, the climb, and the root absorbed into the roots sponge at `sp + 0xc0`.
-/
import Harness.Shake.Fpk16Climb
import Harness.Shake.Fpk16Push
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Fpk16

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

/-- The leaf node of tree `i`: `thash` over the secret-key block at `16·x`. -/
def leafN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp 0#32 (BitVec.ofNat 32 ti)).bytes ++
    ProofLib.ByteSlice.slice sig (16 * x) 16) 16

theorem leafN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : (leafN seed layer tree typ kp sig x ti).length = 16 := by
  simp [leafN, Spec.shake256_length]

theorem sw_ze (d : BitVec 32) : BitVec.setWidth 32 (BitVec.zeroExtend 64 d) = d := by
  apply BitVec.eq_of_toNat_eq; simp

theorem tr_sw (x : BitVec 32) : BitVec.truncate 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem lsl_val (i a : Nat) (ha : a < 32) (hi : i * 2 ^ a < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 i) <<< ((BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat % 32) =
      BitVec.ofNat 32 (i * 2 ^ a) := by
  have hi' : i < 2 ^ 32 := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    calc i = i * 1 := by omega
      _ ≤ i * 2 ^ a := Nat.mul_le_mul_left _ this
      _ < _ := hi
  rw [w32_of a (by omega), w32_of i hi']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := a) (by omega),
    Nat.mod_eq_of_lt (a := i) (by omega)]

theorem adds_c (d m : Nat) (h : d + m < 2 ^ 32) :
    (AddWithCarry32 (BitVec.ofNat 32 d) (BitVec.ofNat 32 m) false).2.c = false := by
  simp only [AddWithCarry32, Bool.false_eq_true, ite_false, BitVec.msb_eq_decide,
    decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem add_ult (d m : Nat) (h : d + m < 2 ^ 32) :
    (BitVec.ofNat 32 d + BitVec.ofNat 32 m).ult (BitVec.ofNat 32 d) = false := by
  unfold BitVec.ult
  simp only [decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem tr64 (n : Nat) : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

theorem add32_val (d m : Nat) (h : d + m < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 d + BitVec.ofNat 32 m) = BitVec.ofNat 64 (d + m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22ba18` to the climb: the leaf index, the leaf address at `sp + 0x2a0`, the bounds check
on the secret-key block, the leaf `thash` into `sp + 0x190`, then the climb registers. -/
theorem tleaf (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (sigp seedp dp tree z o0 : BitVec 64) (sig seed : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 16) (layer typ kp : BitVec 32)
    (o1 o2 o3 o4 o5 : BitVec 32) (i a : Nat)
    (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32) (ha0 : 0 < a)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 16 * (i * (a + 1)) + 16 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ba18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 21#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (h25 : (s.readReg64 (.gpr 25#5)).truncate 32 = layer)
    (h29 : (s.readReg64 (.gpr 29#5)).truncate 32 = kp)
    (hnext : ∀ s' : State, s'.pc = 0x22ba90#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (i * (a + 1) + 1) →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (ds[i] + i * 2 ^ a) →
      KeepRegs [20#5, 22#5, 23#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
         ((s.sp + 132#64) ↦₃₂ typ) ∗ ((s.sp + 136#64) ↦₆₄ tree) ∗
         ((s.sp + 144#64) ↦₆₄ sigp) ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s.sp + 168#64) ↦₆₄ seedp) ∗
         At (s.sp + 672#64) layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
         ((s.sp + 400#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
         (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 992 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 40#64) ↦₆₄ z) ∗
       ((s.sp + 132#64) ↦₃₂ typ) ∗ ((s.sp + 136#64) ↦₆₄ tree) ∗
       ((s.sp + 144#64) ↦₆₄ sigp) ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 168#64) ↦₆₄ seedp) ∗ Cells (s.sp + 672#64) o0 o1 o2 o3 o4 o5 ∗
       memRegion (s.sp + 400#64) 16 ∗
       (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp 992 ∗ F) post := by
  have hcode := fpk16_hasCode
  have hsk : (ProofLib.ByteSlice.slice sig (16 * (i * (a + 1))) 16).length = 16 :=
    ProofLib.ByteSlice.slice_length sig _ 16 hsig
  rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 16 hsig]
  simp only [Cells]
  have hsh : i * 2 ^ a < 2 ^ 32 := by omega
  wp_sym_steps 3
  rw [sw_ze, lsl_val i a (by omega) hsh, add32_val _ _ (by omega)]
  wp_sym_steps 1
  rw [add_ult _ _ (by omega)]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 14
  have hlo : (BitVec.ofNat 64 sig.length).ule (BitVec.ofNat 64 (16 * (i * (a + 1)) + 15)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [mul_val i (a + 1) (by omega), bfi_val _ (by omega)]
  wp_sym_steps 9
  simp only [tr64]
  rw [shl4_val _ (by omega)]
  refine sepWP_of_pre_eq ?_ (call_thash16 hth _ (s.sp + 400#64) seedp (s.sp + 672#64)
    (sigp + BitVec.ofNat 64 (16 * (i * (a + 1)))) seed hseed layer tree typ kp 0#32
    (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) _ hsk
    (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 132#64) ↦₃₂ typ) ∗ ((s.sp + 136#64) ↦₆₄ tree) ∗
     ((s.sp + 144#64) ↦₆₄ sigp) ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
     ((s.sp + 168#64) ↦₆₄ seedp) ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ enc (ds.drop (i + 1))) ∗
     (sigp ↦ₛ List.take (16 * (i * (a + 1))) sig) ∗
     ((sigp + BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ↦ₛ List.drop (16 * (i * (a + 1)) + 16) sig) ∗ F)
    0x22ba84#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [← cells_at]
    simp only [wp_norm, Cells, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [hx23] at c23
  wp_sym_steps 3
  have h1 : BitVec.ofNat 64 (i * (a + 1)) + 1#64 = BitVec.ofNat 64 (i * (a + 1) + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm, h1]) (by simp [wp_norm, c26])
    ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, leafN]
    rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 16 hsig]
    ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm, *]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

/-- Tree `i`'s root: the leaf at block `x` climbed with the `a` auth blocks after it. -/
abbrev rootN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : List (BitVec 8) × Nat :=
  Climb16.climbR seed layer tree typ kp sig (16 * (x + 1)) 0 a (leafN seed layer tree typ kp sig x ti) ti

theorem rootN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : (rootN seed layer tree typ kp sig a x ti).1.length = 16 :=
  Climb16.climbF_length seed layer tree typ kp sig _ _ _ _ (leafN_length seed layer tree typ kp sig x ti) _

/-- The tree loop's invariant at `0x22ba00`. -/
abbrev TB (sp sigp seedp dp : BitVec 64) (sig seed : List (BitVec 8)) (tree : BitVec 64) (typ : BitVec 32)
    (ds : List Nat) (a : Nat) (w40 : BitVec 64) (node junk : List (BitVec 8)) (A : Sponge.Lanes) (k : Nat)
    (l : BitVec 32) (t : BitVec 64) (ty kk w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 24#64) ↦₆₄ dp) ∗ ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((sp + 40#64) ↦₆₄ w40) ∗
  (dp ↦ₛ enc ds) ∗ Thash16.Tables2 ∗ ((sp + 192#64) ↦₆₄* A) ∗ ((sp + 392#64) ↦₆₄ BitVec.ofNat 64 k) ∗
  stackFrameAt (sp - 512#64) 480 ∗
  CInv sp sigp seedp (BitVec.ofNat 64 a) sig seed tree typ node junk l t ty kk w2 w3 F

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One pass of the tree loop, `0x22ba18` to `0x22ba00`: tree `i`'s root absorbed at `sp + 0xc0`. -/
theorem tree_body (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (sigp seedp dp tree z : BitVec 64) (sig seed node junk : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 16) (hnode : node.length = 16) (hjunk : junk.length = 16)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32) (i a : Nat)
    (ha0 : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 16 * (i * (a + 1)) + 16 + 16 * a ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ba18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 21#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (h25 : (s.readReg64 (.gpr 25#5)).truncate 32 = layer)
    (h29 : (s.readReg64 (.gpr 29#5)).truncate 32 = kp)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 416#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 400#64)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 464#64) (h28 : s.readReg64 (.gpr 28#5) = s.sp + 192#64)
    (hnext : ∀ (s' : State) (junk' : List (BitVec 8)) (l : BitVec 32) (t : BitVec 64)
        (ty kk w2 w3 : BitVec 32), junk'.length = 16 →
      s'.pc = 0x22ba00#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = dp →
      KeepRegs [20#5, 22#5, 23#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (TB s.sp sigp seedp dp sig seed tree typ ds a (BitVec.ofNat 64 i)
          (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 junk'
          (Sponge.absorbL (A, k) (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).1
          (Sponge.absorbL (A, k) (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).2
          l t ty kk w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (TB s.sp sigp seedp dp sig seed tree typ ds a z node junk A k l0 t0 ty0 k0 h0 i0 F) post := by
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  wp_reframe [(s.sp + 400#64) ↦ₛ node]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hnode) ?_
  wp_reframe [memRegion (s.sp + 672#64) 28]
  try simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine SepWP.weaken_pre ?_ (tleaf hth s sigp seedp dp tree z o0 sig seed ds hseed layer typ kp
    o1 o2 o3 o4 o5 i a ha24 hi hds hi32 ha0 hti (by omega) hsl
    (((s.sp + 24#64) ↦₆₄ dp) ∗ ((s.sp + 192#64) ↦₆₄* A) ∗ ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 k) ∗
     ((s.sp + 416#64) ↦ₛ junk) ∗ At (s.sp + 432#64) l0 t0 ty0 k0 h0 i0 ∗ memRegion (s.sp + 464#64) 208 ∗
     memRegion (s.sp + 700#64) 180 ∗ TabF s.sp ∗ ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 a) ∗ F)
    target post hpc hrun hal hx9 hx10 hx21 hx23 h25 h29 ?_)
  · rw [f992]; sep_entail
  intro s1 hpc1 hrun1 hal1 hsp1 h19a h24a h26a hk1
  wp_reframe [At (s.sp + 672#64) layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a))]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  have e29 : s1.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) := by simpa [wp_norm] using hk1.2.1
  refine SepWP.weaken_pre ?_ (cloop hmc h16 s1 sigp seedp (BitVec.ofNat 64 a) tree sig seed _ junk hseed
    (leafN_length seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) hjunk layer typ kp
    l0 t0 ty0 k0 h0 i0 (i * (a + 1) + 1) 0 a (ds[i] + i * 2 ^ a) ha0 (by simp) (by omega) (by omega) hsl hti
    (((s.sp + 24#64) ↦₆₄ dp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ (dp ↦ₛ enc ds) ∗ Thash16.Tables2 ∗
     ((s.sp + 192#64) ↦₆₄* A) ∗ ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 k) ∗
     stackFrameAt (s.sp - 512#64) 480 ∗ F)
    target post hpc1 hrun1 hal1 h19a h24a h26a
    (by rw [hk1.1 20#5 (by decide), h20, hsp1])
    (by rw [hk1.1 22#5 (by decide), h22, hsp1])
    (by rw [hk1.1 27#5 (by decide), h27, hsp1])
    (by rw [hk1.1 25#5 (by decide), h25])
    (by rw [e29, h29]) ?_)
  · rw [hsp1, f992]; sep_entail
  intro s2 junk' hj' hpc2 hrun2 hal2 hsp2 h19b h26b hk2
  have hk12 : KeepRegs [20#5, 22#5, 23#5, 25#5, 27#5, 28#5] s s2 :=
    hk1.trans (KeepRegs.mono (by decide) hk2)
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  rw [hsp1]
  have hcode := fpk16_hasCode
  wp_reframe [(s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 k, (s.sp + 24#64) ↦₆₄ dp, stackFrameAt s.sp 512]
  wp_sym_steps 4
  rw [f512]
  refine SepWP.weaken_pre ?_ (rl_loop (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1
    hroot 15 _ (s.sp + 192#64) (s.sp + 400#64) A k 0
    (((s.sp + 24#64) ↦₆₄ dp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ (dp ↦ₛ enc ds) ∗ Thash16.Tables2 ∗
     stackFrameAt (s.sp - 512#64) 480 ∗ stackFrameAt (s.sp - 176#64) 336 ∗
     ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s.sp + 144#64) ↦₆₄ sigp) ∗
     ((s.sp + 136#64) ↦₆₄ tree) ∗ ((s.sp + 132#64) ↦₃₂ typ) ∗ ((s.sp + 416#64) ↦ₛ junk') ∗
     (sigp ↦ₛ sig) ∗ ((s.sp + 168#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗
     At (s.sp + 432#64) layer tree typ kp (BitVec.ofNat 32 (0 + a))
       (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     memRegion (s.sp + 464#64) 208 ∗ memRegion (s.sp + 672#64) 208 ∗ TabF s.sp ∗
     ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 a) ∗ Tables ∗ F)
    target post hA hk (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hs2]; sep_entail
  · simp [wp_norm, hs2]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hk12.1 22#5 (by decide), h22]
  · simp [wp_norm, hk12.1 28#5 (by decide), h28]
  intro sf hpcf hrunf half hspf hx8f hx22f hx28f hkf
  have hspf' : sf.sp = s.sp := by rw [hspf]; simp [wp_norm, hs2]
  have hkf' : KeepRegs [20#5, 22#5, 23#5, 25#5, 27#5, 28#5] s sf := by
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [hkf.1 _ (by decide)]; simpa [wp_norm] using hk12.1 _ (by decide))
        | (rw [hx22f, h22])
        | (rw [hx28f, h28])
    · rw [hkf.2.1]; simpa [wp_norm] using hk12.2.1
    · rw [hkf.2.2]; simpa [wp_norm] using hk12.2.2
  refine SepWP.weaken_pre ?_ (hnext sf junk' layer tree typ kp (BitVec.ofNat 32 (0 + a))
    (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2)
    hj' hpcf hrunf half hspf' ?_ hkf')
  · unfold TB CInv PairF
    simp only [wp_norm, -reduceStackFrameAt, hs2, List.drop_zero]
    rw [f512]
    sep_entail
  · rw [hkf.1 21#5 (by decide)]; simp [wp_norm]

end Harness.Shake.Fpk16
