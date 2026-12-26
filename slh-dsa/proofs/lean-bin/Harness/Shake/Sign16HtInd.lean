/-
slh_sign_internal_with::<Shake, 16>: one whole hypertree layer (0x22a794 back to 0x22a794, or out
to 0x22aeb4 after the last), composed from the layer head (lhead), the WOTS+ chains (wloop), the
copy of the WOTS+ signature Vec (lmid), the authentication path (xloop) and the tail (lxa / lxb);
then the hypertree loop by induction on the layers left (Sig16.htStepS).
-/
import Harness.Shake.Sign16HtLoop
import Harness.Shake.Sign16LMid
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc Harness.Sponge.Finish
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-! ## Addresses, regions and small facts -/

theorem e384 (sp : BitVec 64) : sp + 376#64 + 8#64 = sp + 384#64 := by rw [BitVec.add_assoc]; rfl
theorem e672 (sp : BitVec 64) : sp + 664#64 + 8#64 = sp + 672#64 := by rw [BitVec.add_assoc]; rfl
theorem e680 (sp : BitVec 64) : sp + 672#64 + 8#64 = sp + 680#64 := by rw [BitVec.add_assoc]; rfl
theorem e360 (sp : BitVec 64) : sp + 352#64 + 8#64 = sp + 360#64 := by rw [BitVec.add_assoc]; rfl
theorem e368 (sp : BitVec 64) : sp + 360#64 + 8#64 = sp + 368#64 := by rw [BitVec.add_assoc]; rfl

theorem m448_split (sp : BitVec 64) :
    memRegion (sp + 448#64) 208 = (memRegion (sp + 448#64) 16 ∗ memRegion (sp + 464#64) 192) :=
  memRegion_split' (by omega) (by rw [BitVec.add_assoc]; rfl) (by omega)

theorem m448_back (sp : BitVec 64) :
    (memRegion (sp + 448#64) 16 ∗ memRegion (sp + 464#64) 192) ⊢ memRegion (sp + 448#64) 208 := by
  rw [m448_split]; exact Entails.refl _

/-- The 208 bytes at sp + 0x290 as the three words the copy writes and the rest. -/
theorem sepWP_m656 {target : BitVec 64} {s : State} (sp : BitVec 64) (P : SepProp)
    {post : State → SepProp → Prop}
    (h : ∀ a b c : BitVec 64, SepWP Harness.Text.textProg target s
      (((sp + 656#64) ↦₆₄ a) ∗ ((sp + 664#64) ↦₆₄ b) ∗ ((sp + 672#64) ↦₆₄ c) ∗
        memRegion (sp + 680#64) 184 ∗ P) post) :
    SepWP Harness.Text.textProg target s (memRegion (sp + 656#64) 208 ∗ P) post := by
  rw [memRegion_uncons (sp + 656#64) (by decide) (by decide), sepExists_sepConj_left]
  refine SepWP.exists_elim fun a => ?_
  rw [sepConj_assoc, e664, show (208 - 8 : Nat) = 200 from rfl,
    memRegion_uncons (sp + 664#64) (by decide) (by decide), sepExists_sepConj_left,
    sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_assoc, e672, show (200 - 8 : Nat) = 192 from rfl,
    memRegion_uncons (sp + 672#64) (by decide) (by decide), sepExists_sepConj_left,
    sepExists_sepConj_right, sepExists_sepConj_right]
  refine SepWP.exists_elim fun c => ?_
  rw [sepConj_assoc, e680, show (192 - 8 : Nat) = 184 from rfl]
  exact h a b c

theorem back656 (sp : BitVec 64) (r : List (BitVec 8)) (hr : r.length = 16) (c : BitVec 64) :
    (((sp + 656#64) ↦ₛ r) ∗ ((sp + 672#64) ↦₆₄ c) ∗ memRegion (sp + 680#64) 184) ⊢
      memRegion (sp + 656#64) 208 := by
  rw [memRegion_split' (b := sp + 656#64) (n := 16) (k := 192) (b' := sp + 672#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := sp + 672#64) (n := 8) (k := 184) (b' := sp + 680#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega)]
  exact sepConj_mono (pointsToBytes_entails_memRegion_of_length hr)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (Entails.refl _))

theorem back352 (sp a b c : BitVec 64) :
    (((sp + 352#64) ↦₆₄ a) ∗ ((sp + 360#64) ↦₆₄ b) ∗ ((sp + 368#64) ↦₆₄ c)) ⊢
      memRegion (sp + 352#64) 24 := by
  rw [memRegion_split' (b := sp + 352#64) (n := 8) (k := 16) (b' := sp + 360#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := sp + 360#64) (n := 8) (k := 8) (b' := sp + 368#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega)]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))

theorem tr64_32 (n : Nat) : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

/-- The rest of a VMo past its two cells. -/
def VR (off0 cap : Nat) (ptr : BitVec 64) (off : Nat) (data : List (BitVec 8)) : SepProp :=
  (ptr ↦ₛ data) ∗ memRegion (ptr + BitVec.ofNat 64 data.length) (cap - data.length) ∗
  memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off

theorem vmo_cells (vp : BitVec 64) (off0 cap : Nat) (ptr : BitVec 64) (off : Nat)
    (data : List (BitVec 8)) :
    VMo vp off0 cap ptr off data =
      ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ VR off0 cap ptr off data) := rfl

theorem vr_def (off0 cap : Nat) (ptr : BitVec 64) (off : Nat) (data : List (BitVec 8)) :
    VR off0 cap ptr off data =
      ((ptr ↦ₛ data) ∗ memRegion (ptr + BitVec.ofNat 64 data.length) (cap - data.length) ∗
        memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off) := rfl

theorem xsigB_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (leaf hp : Nat) (msg : List (BitVec 8)) :
    (Sig16.xsigB seed sk layer tree leaf hp msg).length = 560 + 16 * hp := by
  unfold Sig16.xsigB
  rw [List.length_append, Sig16.wsigB_length, ← xauthF_eq, xauthF_length]

/-! ## The layer invariant -/

/-- What the hypertree loop holds at the head of every layer (0x22a794) and after the last
(0x22aeb4): the hypertree signature so far in the Vec at sp + 0x138, the current root at
sp + 0x150, the tree index at sp + 0x98, scratch words of any value. -/
abbrev LInv (sp : BitVec 64) (d t : Nat) (root sigJ seed sk : List (BitVec 8)) (capJ : Nat)
    (ptrJ : BitVec 64) (hp : Nat) (mask : BitVec 64) (off N : Nat) (l0 : BitVec 32)
    (z0 z1 z2 z3 z4 z5 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) (F : SepProp) : SepProp :=
  (sp ↦₃₂ l0) ∗ ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((sp + 32#64) ↦₆₄ mask) ∗
  ((sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((sp + 56#64) ↦₆₄ z5) ∗ ((sp + 64#64) ↦₆₄ z3) ∗
  ((sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ TabG sp ∗ ((sp + 152#64) ↦₆₄ BitVec.ofNat 64 t) ∗
  ((sp + 160#64) ↦₆₄ z4) ∗ ((sp + 168#64) ↦₆₄ w) ∗ ((sp + 176#64) ↦ₛ sk) ∗
  ((sp + 280#64) ↦ₛ seed) ∗ VJ (sp + 312#64) capJ ptrJ sigJ ∗
  ((sp + 328#64) ↦₆₄ BitVec.ofNat 64 sigJ.length) ∗ ((sp + 336#64) ↦ₛ root) ∗
  memRegion (sp + 352#64) 24 ∗ ((sp + 376#64) ↦₆₄ z0) ∗ ((sp + 384#64) ↦₆₄ z1) ∗
  ((sp + 392#64) ↦₆₄ z2) ∗ memRegion (sp + 400#64) 16 ∗
  Xmss16.Cells (sp + 416#64) o0 o1 o2 o3 o4 o5 ∗ memRegion (sp + 448#64) 208 ∗
  memRegion (sp + 656#64) 208 ∗ Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ HeapAt off ∗
  stackFrameAt sp N ∗ F

/-! ## Rearrangements (abstract) -/

theorem acA (x0 x24 x32 x48 x56 x64 x72 tg x152 x160 x168 sk seed vj x328 root m352 x376 x384
    x392 m400 cells m448 m656 T T2 TT rc heap sfa sfb F : SepProp) :
    (x0 ∗ x24 ∗ x32 ∗ x48 ∗ x56 ∗ x64 ∗ x72 ∗ tg ∗ x152 ∗ x160 ∗ x168 ∗ sk ∗ seed ∗ vj ∗ x328 ∗
      root ∗ m352 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ m448 ∗ m656 ∗ T ∗ T2 ∗ TT ∗ rc ∗ heap ∗
      (sfa ∗ sfb) ∗ F) =
    (m352 ∗ root ∗ heap ∗ sfa ∗ (x376 ∗ x384 ∗ x392 ∗ x64 ∗ x160 ∗ x56 ∗
      (sfb ∗ x0 ∗ x24 ∗ x32 ∗ x48 ∗ x72 ∗ tg ∗ x152 ∗ x168 ∗ sk ∗ seed ∗ vj ∗ x328 ∗ m400 ∗
        cells ∗ m448 ∗ m656 ∗ T ∗ T2 ∗ TT ∗ rc ∗ F))) := by
  ac_rfl

theorem acB (x360 x368 x376 x384 x392 x64 x160 x56 x352 mj1 enc mj2 heap root sf5 sfr x0 x24 x32
    x48 x72 tg x152 x168 sk seed vj x328 m400 cells m448 m656 T T2 TT rc F : SepProp) :
    (x360 ∗ x368 ∗ x376 ∗ x384 ∗ x392 ∗ x64 ∗ x160 ∗ x56 ∗ x352 ∗ mj1 ∗ enc ∗ mj2 ∗ heap ∗ root ∗
      (sf5 ∗ sfr) ∗ x0 ∗ x24 ∗ x32 ∗ x48 ∗ x72 ∗ tg ∗ x152 ∗ x168 ∗ sk ∗ seed ∗ vj ∗ x328 ∗ m400 ∗
      cells ∗ m448 ∗ m656 ∗ T ∗ T2 ∗ TT ∗ rc ∗ F) =
    (m400 ∗ m448 ∗ m656 ∗ cells ∗ x152 ∗ seed ∗ sk ∗ x168 ∗ tg ∗ x160 ∗ enc ∗ T ∗ rc ∗ sf5 ∗
      ((x376 ∗ x384 ∗ heap) ∗ x392 ∗ x56 ∗ x72 ∗ x64 ∗
        (x0 ∗ x24 ∗ x32 ∗ x48 ∗ vj ∗ x328 ∗ root ∗ T2 ∗ TT ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗ mj2 ∗
          sfr ∗ F))) := by
  ac_rfl

theorem acC1 (m400 m448a m464 m656 cells x152 seed sk x168 tg x160 enc T rc sf5 x376 x384 VR'
    x392 x56 x72 x64 x0 x24 x32 x48 vj x328 root T2 TT x352 x360 x368 mj1 mj2 sfr F : SepProp) :
    (m400 ∗ (m448a ∗ m464) ∗ m656 ∗ cells ∗ x152 ∗ seed ∗ sk ∗ x168 ∗ tg ∗ x160 ∗ enc ∗ T ∗ rc ∗
      sf5 ∗ ((x376 ∗ x384 ∗ VR') ∗ x392 ∗ x56 ∗ x72 ∗ x64 ∗
        (x0 ∗ x24 ∗ x32 ∗ x48 ∗ vj ∗ x328 ∗ root ∗ T2 ∗ TT ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗ mj2 ∗
          sfr ∗ F))) =
    (m656 ∗ (x376 ∗ x384 ∗ x392 ∗ VR' ∗ m448a ∗ m400 ∗ m464 ∗ cells ∗ x152 ∗ seed ∗ sk ∗ x168 ∗
      tg ∗ x160 ∗ enc ∗ T ∗ rc ∗ sf5 ∗ x56 ∗ x72 ∗ x64 ∗ x0 ∗ x24 ∗ x32 ∗ x48 ∗ vj ∗ x328 ∗
      root ∗ T2 ∗ TT ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗ mj2 ∗ sfr ∗ F)) := by
  ac_rfl

theorem acC2 (a b c m p q r G : SepProp) :
    (a ∗ b ∗ c ∗ m ∗ (p ∗ q ∗ r ∗ G)) = (p ∗ q ∗ r ∗ a ∗ b ∗ c ∗ (m ∗ G)) := by
  ac_rfl

theorem acC3 (x376 x384 x392 x656 x664 x672 m680 VR' m448a m400 m464 cells x152 seed sk x168 tg
    x160 enc T rc sf5 x56 x72 x64 x0 x24 x32 x48 vj x328 root T2 TT x352 x360 x368 mj1 mj2 sfr
    F : SepProp) :
    (x376 ∗ x384 ∗ x392 ∗ x656 ∗ x664 ∗ x672 ∗ (m680 ∗ (VR' ∗ m448a ∗ m400 ∗ m464 ∗ cells ∗ x152 ∗
      seed ∗ sk ∗ x168 ∗ tg ∗ x160 ∗ enc ∗ T ∗ rc ∗ sf5 ∗ x56 ∗ x72 ∗ x64 ∗ x0 ∗ x24 ∗ x32 ∗ x48 ∗
      vj ∗ x328 ∗ root ∗ T2 ∗ TT ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗ mj2 ∗ sfr ∗ F))) =
    ((x656 ∗ x664 ∗ VR') ∗ x672 ∗ m448a ∗ seed ∗ sk ∗ x152 ∗ T ∗ T2 ∗ TT ∗ rc ∗ sf5 ∗ sfr ∗
      (m680 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ m464 ∗ cells ∗ x168 ∗ tg ∗ x160 ∗ enc ∗ x56 ∗ x72 ∗
        x64 ∗ x0 ∗ x24 ∗ x32 ∗ x48 ∗ vj ∗ x328 ∗ root ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗ mj2 ∗ F)) := by
  ac_rfl

theorem acD (x656 x664 xsbuf mspare marena heap4 x672 m448a seed sk x152 T T2 TT rc sfN m680 x376
    x384 x392 m400 m464 cells x168 tg x160 enc x56 x72 x64 x0 x24 x32 x48 vj x328 root x352 x360
    x368 mj1 mj2 F : SepProp) :
    ((x656 ∗ x664 ∗ (xsbuf ∗ mspare ∗ marena ∗ heap4)) ∗ x672 ∗ m448a ∗ seed ∗ sk ∗ x152 ∗ T ∗
      T2 ∗ TT ∗ rc ∗ sfN ∗ (m680 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ m464 ∗ cells ∗ x168 ∗ tg ∗ x160 ∗
      enc ∗ x56 ∗ x72 ∗ x64 ∗ x0 ∗ x24 ∗ x32 ∗ x48 ∗ vj ∗ x328 ∗ root ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗
      mj2 ∗ F)) =
    (x0 ∗ x48 ∗ x152 ∗ x656 ∗ x664 ∗ xsbuf ∗ heap4 ∗ root ∗ vj ∗ x328 ∗ x24 ∗ x32 ∗ seed ∗ T ∗
      T2 ∗ TT ∗ rc ∗ sfN ∗ (mspare ∗ marena ∗ x672 ∗ m448a ∗ sk ∗ m680 ∗ x376 ∗ x384 ∗ x392 ∗
      m400 ∗ m464 ∗ cells ∗ x168 ∗ tg ∗ x160 ∗ enc ∗ x56 ∗ x72 ∗ x64 ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗
      mj2 ∗ F)) := by
  ac_rfl

theorem acE1 (r656 xsbuf r336 x0 vj x328 x24 x32 x48 x152 seed T T2 TT rc sfN heapB J mspare
    marena x672 m448a sk m680 x376 x384 x392 m400 m464 cells x168 tg x160 enc x56 x72 x64 x352
    x360 x368 mj1 mj2 F : SepProp) :
    (r656 ∗ xsbuf ∗ r336 ∗ x0 ∗ vj ∗ x328 ∗ x24 ∗ x32 ∗ x48 ∗ x152 ∗ seed ∗ T ∗ T2 ∗ TT ∗ rc ∗ sfN ∗
      heapB ∗ J ∗ (mspare ∗ marena ∗ x672 ∗ m448a ∗ sk ∗ m680 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ m464 ∗
      cells ∗ x168 ∗ tg ∗ x160 ∗ enc ∗ x56 ∗ x72 ∗ x64 ∗ x352 ∗ x360 ∗ x368 ∗ mj1 ∗ mj2 ∗ F)) =
    ((r656 ∗ x672 ∗ m680) ∗ (m448a ∗ m464) ∗ (x352 ∗ x360 ∗ x368) ∗
      (x0 ∗ x24 ∗ x32 ∗ x48 ∗ x56 ∗ x64 ∗ x72 ∗ tg ∗ x152 ∗ x160 ∗ x168 ∗ sk ∗ seed ∗ vj ∗ x328 ∗
        r336 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ T ∗ T2 ∗ TT ∗ rc ∗ heapB ∗ sfN ∗
        ((xsbuf ∗ mspare ∗ marena ∗ enc ∗ mj1 ∗ mj2 ∗ J) ∗ F))) := by
  ac_rfl

theorem acE2 (m656 m448 m352 x0 x24 x32 x48 x56 x64 x72 tg x152 x160 x168 sk seed vj x328 r336
    x376 x384 x392 m400 cells T T2 TT rc heapB sfN G : SepProp) :
    (m656 ∗ m448 ∗ m352 ∗ (x0 ∗ x24 ∗ x32 ∗ x48 ∗ x56 ∗ x64 ∗ x72 ∗ tg ∗ x152 ∗ x160 ∗ x168 ∗ sk ∗
      seed ∗ vj ∗ x328 ∗ r336 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ T ∗ T2 ∗ TT ∗ rc ∗ heapB ∗
      sfN ∗ G)) =
    (x0 ∗ x24 ∗ x32 ∗ x48 ∗ x56 ∗ x64 ∗ x72 ∗ tg ∗ x152 ∗ x160 ∗ x168 ∗ sk ∗ seed ∗ vj ∗ x328 ∗
      r336 ∗ m352 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ m448 ∗ m656 ∗ T ∗ T2 ∗ TT ∗ rc ∗ heapB ∗
      sfN ∗ G) := by
  ac_rfl


/-! ## A layer -/

theorem xs_eq (seed sk : List (BitVec 8)) (L : BitVec 32) (t : BitVec 64) (leaf hp : Nat)
    (root : List (BitVec 8)) :
    (Sig16.wsigB seed sk L t (BitVec.ofNat 32 leaf) (WDig16.wdig root) ++
      Sig16.xauthB seed sk L t leaf hp) = Sig16.xsigB seed sk L t leaf hp root := rfl

/-- The tail of either kind of layer. -/
theorem lxab (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (L d hp t N off4 capJ : Nat) (l0 kp : BitVec 32)
    (c0 c1 ptr4 ptrJ mask : BitVec 64) (xsig root sigJ seed : List (BitVec 8))
    (hLd : L < d) (hd : d < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32) (ht : t < 2 ^ 64)
    (hN : 1936 ≤ N) (hN64 : N < 2 ^ 64) (hroot : root.length = 16) (hseed : seed.length = 16)
    (hg : xsig.length = 560 + 16 * hp) (hv : VJg (560 + 16 * hp) capJ sigJ.length)
    (hfit : off4 + 1200 + 2 * (sigJ.length + (560 + 16 * hp)) ≤ 0x1000000)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : (s.readReg64 (.gpr 25#5)).truncate 32 = kp)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx27 : s.readReg64 (.gpr 27#5) = ptr4)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ (s' : State) (root' : List (BitVec 8)) (l' : BitVec 32) (capJ' : Nat)
      (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp),
      root'.length = 16 →
      (L + 1 < d → root' = Xpk16.rootP seed (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) kp xsig
          (WDig16.wdig root) hp) →
      VJg (560 + 16 * hp) capJ' (sigJ ++ xsig).length → off4 ≤ offB →
      offB ≤ off4 + 1200 + 2 * (sigJ.length + (560 + 16 * hp)) →
      s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (TPost s.sp root' ptr4 xsig l' capJ' ptrJ' (sigJ ++ xsig) hp mask d t seed N offB J F) post) :
    SepWP Harness.Text.textProg target s
      (TPre s.sp l0 d t c0 c1 ptr4 xsig off4 root capJ ptrJ sigJ hp mask seed N F) post := by
  by_cases h : L + 1 < d
  · exact lxa hdr hmc hxpk s L d hp t N off4 capJ l0 kp c0 c1 ptr4 ptrJ mask xsig root sigJ seed h
      (by omega) hd hp0 hp32 ht hN hN64 hroot hseed hg hv hfit hmask F target post hpc hrun hal
      hx23 hx25 hx26 hx27 hx29 (fun s' capJ' ptrJ' offB J => hnext s' _ _ capJ' ptrJ' offB J
        (Xpk16.rootP_length _ _ _ _ _ _ _) (fun _ => rfl))
  · exact lxb hdr hmc s L d hp t N off4 capJ l0 c0 c1 ptr4 ptrJ mask xsig root sigJ seed
      (by omega) (by omega) hd hp32 ht hN hN64 hroot hg hv (by omega) hmask F target post hpc
      hrun hal hx23 hx26 hx27 (fun s' root' l' capJ' ptrJ' offB J hr =>
        hnext s' root' l' capJ' ptrJ' offB J hr (fun h' => absurd h' h))


set_option maxHeartbeats 32000000 in
/-- One hypertree layer, 0x22a794 to the next layer's head (or 0x22aeb4 after the last). -/
theorem layer (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L d hp t leaf N off capJ : Nat) (l0 : BitVec 32)
    (ptrJ mask z0 z1 z2 z3 z4 z5 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (root sigJ : List (BitVec 8))
    (hLd : L < d) (hd : d < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32) (ht : t < 2 ^ 64)
    (hleaf : leaf < 2 ^ 32) (hN : 1936 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hroot : root.length = 16) (hv : VJg (560 + 16 * hp) capJ sigJ.length)
    (hfit : off + 2500 + 6 * (560 + 16 * hp) + 2 * sigJ.length ≤ 0x1000000)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a794#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 176#64)
    (hx21 : s.readReg64 (.gpr 21#5) = s.sp + 400#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx27 : s.readReg64 (.gpr 27#5) = 1#64)
    (hnext : ∀ (s' : State) (root' : List (BitVec 8)) (l' : BitVec 32) (capJ' : Nat)
      (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp) (y0 y1 y2 y3 y4 y5 w' q0 : BitVec 64)
      (q1 q2 q3 q4 q5 : BitVec 32),
      root'.length = 16 →
      (L + 1 < d → root' = Xpk16.rootP seed (BitVec.ofNat 32 L) (BitVec.ofNat 64 t)
        (BitVec.ofNat 32 leaf)
        (Sig16.xsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) leaf hp root)
        (WDig16.wdig root) hp) →
      VJg (560 + 16 * hp) capJ'
        (sigJ ++ Sig16.xsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) leaf hp root).length →
      off ≤ offB → offB ≤ off + 2500 + 6 * (560 + 16 * hp) + 2 * sigJ.length →
      s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (LInv s.sp d (t >>> hp) root'
          (sigJ ++ Sig16.xsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) leaf hp root)
          seed sk capJ' ptrJ' hp mask offB N l' y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 (J ∗ F))
        post) :
    SepWP Harness.Text.textProg target s
      (LInv s.sp d t root sigJ seed sk capJ ptrJ hp mask off N l0 z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3
        o4 o5 F) post := by
  have hwl : (WDig16.wdig root).length = 35 := Xpk16.wdig_length root hroot
  have hwsl : (Sig16.wsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf)
      (WDig16.wdig root)).length = 560 := Sig16.wsigB_length _ _ _ _ _ _
  have hws : wsigF seed sk L leaf (BitVec.ofNat 64 t) (WDig16.wdig root) 0 35 =
      Sig16.wsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf)
        (WDig16.wdig root) :=
    wsigF_eq seed sk L leaf _ _ (by omega) (fun j h => by
      have := Xpk16.wdig_lt root j h; omega)
  simp only [LInv] at hnext ⊢
  -- the layer head
  rw [sfN_split s.sp N 224 (by omega) hN64, acA]
  refine lhead hwd s root hroot off (by omega) z0 z1 z2 z3 z4 z5 _ target post hpc hrun hal hx27 ?_
  intro s1 capF pOff off1 g1 g2 g3 g4 hpc1 hrun1 hal1 hsp1 h27a h28a k1
  rw [sfN_split' s.sp N 224 (by omega) hN64, sfN_split s.sp N 512 (by omega) hN64, acB, ← e384,
    ← (vmo_empty (s.sp + 376#64) off1 g3).2, ← hsp1]
  -- the WOTS+ chains
  refine wloop hdr hmc h16 seed sk hseed hsk L leaf 35 (by decide) (BitVec.ofNat 64 t)
    (BitVec.ofNat 64 hp) (0x244638#64 + BitVec.ofNat 64 pOff) (WDig16.wdig root) (by omega) _
    target post 34 0 s1 1#64 off1 0 off1 [] w o0 o1 o2 o3 o4 o5 (vmo_empty (s1.sp + 376#64) off1 g3).1
    (by simp only [List.length_nil]; omega) rfl hpc1 hrun1 hal1
    (by rw [k1.1 19#5 (by decide), hx19, hsp1]) (by rw [k1.1 20#5 (by decide), hx20, hsp1])
    (by rw [k1.1 21#5 (by decide), hx21, hsp1]) (by rw [k1.1 23#5 (by decide), hx23])
    (by rw [k1.1 25#5 (by decide), hx25]) (by rw [h27a]; rfl) (by rw [h28a]) ?_
  intro s2 cap2 ptr2 off2 w2 q0 q1 q2 q3 q4 q5 hv2 hpc2 hrun2 hal2 hsp2 h27b h28b h29b k2
  rw [List.nil_append, hws]
  unfold WInv
  rw [vmo_cells, e384, m448_split, acC1]
  refine sepWP_m656 s1.sp _ fun a b c => ?_
  rw [acC2, ← hsp2]
  -- the copy of the WOTS+ signature Vec
  refine lmid s2 (BitVec.ofNat 64 cap2) ptr2 _ a b c hp hp0 (by omega) _ target post hpc2 hrun2
    hal2 h29b ?_
  intro s3 hpc3 hrun3 hal3 hsp3 h26c h28c k3
  rw [acC3, sfN_split' s2.sp N 512 (by omega) hN64, ← e664,
    ← vmo_cells (s2.sp + 656#64) off1 cap2 ptr2 off2, ← hsp3]
  -- the authentication path
  refine xloop hdr hmc hxn seed sk hseed hsk L leaf hp N (by omega) hleaf hp32 hNf hN64
    (BitVec.ofNat 64 t) _ target post (hp - 1) 0 s3 ptr2 off1 cap2 off2 _ (by rw [hwsl]; exact hv2)
    (by obtain ⟨_, _, _, _, _, _, _, _⟩ := hv2; rw [hwsl]; omega) (by omega) hpc3 hrun3 hal3
    (by rw [k3.1 23#5 (by decide), k2.1 23#5 (by decide), k1.1 23#5 (by decide), hx23])
    (by rw [k3.1 25#5 (by decide), k2.1 25#5 (by decide), k1.1 25#5 (by decide), hx25])
    h26c (by rw [h28c]) (by rw [k3.1 29#5 (by decide), h29b]) ?_
  intro s4 cap4 ptr4 off4 hv4 hpc4 hrun4 hal4 hsp4 h26d h27d h29d k4
  rw [Nat.sub_add_cancel hp0] at hv4 h26d ⊢
  rw [xauthF_eq, xs_eq, vmo_cells, vr_def, e664, acD, ← hsp4]
  -- the tail
  obtain ⟨_, _, _, v4a, v4b, v4c, _, _⟩ := hv4
  obtain ⟨_, _, _, _, v2b, _, _, _⟩ := hv2
  rw [hwsl] at v4a
  refine lxab hdr hmc hxpk s4 L d hp t N off4 capJ l0 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 64 cap4) ptr4 ptr4 ptrJ mask _ root sigJ seed hLd hd hp0 hp32 ht hN hN64 hroot
    hseed (xsigB_length _ _ _ _ _ _ _) hv (by omega) hmask _ target post hpc4 hrun4 hal4
    (by rw [k4.1 23#5 (by decide), k3.1 23#5 (by decide), k2.1 23#5 (by decide),
      k1.1 23#5 (by decide), hx23])
    (by rw [k4.1 25#5 (by decide), k3.1 25#5 (by decide), k2.1 25#5 (by decide),
      k1.1 25#5 (by decide), hx25, tr64_32])
    (by rw [h26d, hwsl]) h27d h29d ?_
  intro s5 root' l' capJ' ptrJ' offB J hr' hrp hvj ho1 ho2 hpc5 hrun5 hal5 hsp5 h23e h25e h27e k5
  unfold TPost
  rw [acE1]
  refine SepWP.weaken_pre (sepConj_mono (back656 _ root' hr' _)
    (sepConj_mono (m448_back _)
      (sepConj_mono_left (back352 _ _ _ _)))) ?_
  rw [acE2, hsp4, hsp3, hsp2, hsp1]
  exact hnext s5 root' l' capJ' ptrJ' offB _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr' hrp hvj (by omega)
    (by omega) hpc5 hrun5 hal5 (by rw [hsp5, hsp4, hsp3, hsp2, hsp1]) h23e h25e h27e
    (KeepRegsV.trans (KeepRegsV.mono (by decide) k1) (KeepRegsV.trans
      (KeepRegsV.mono (by decide) k2) (KeepRegsV.trans (KeepRegsV.mono (by decide) k3)
        (KeepRegsV.trans (KeepRegsV.mono (by decide) k4) k5))))


/-! ## The hypertree loop -/

theorem htStepS_mk (seed sk : List (BitVec 8)) (hp : Nat) (sig root : List (BitVec 8))
    (tree leaf j : Nat) :
    Sig16.htStepS seed sk hp (sig, root, tree, leaf) j =
      (sig ++ Sig16.xsigB seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) leaf hp root,
       Xpk16.rootP seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf)
         (Sig16.xsigB seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) leaf hp root)
         (WDig16.wdig root) hp,
       tree >>> hp, tree % 2 ^ hp) := rfl

/-- The hypertree loop from layer L with k + 1 layers left (0x22a794 to 0x22aeb4): the
signature Vec gains the layers' XMSS signatures as Sig16.htStepS folds them. -/
theorem htLoop (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (d hp N M W : Nat) (mask : BitVec 64) (hd : d < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hN : 1936 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (hW : 2500 + 6 * (560 + 16 * hp) + 2 * M ≤ W)
    (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (k L : Nat) (s : State) (root sigJ : List (BitVec 8)) (t leaf off capJ : Nat)
      (l0 : BitVec 32) (ptrJ z0 z1 z2 z3 z4 z5 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
      (F : SepProp),
    L + (k + 1) = d → t < 2 ^ 64 → leaf < 2 ^ 32 → root.length = 16 →
    VJg (560 + 16 * hp) capJ sigJ.length →
    sigJ.length + (k + 1) * (560 + 16 * hp) ≤ M → off + (k + 1) * W ≤ 0x1000000 →
    s.pc = 0x22a794#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = s.sp + 448#64 →
    s.readReg64 (.gpr 20#5) = s.sp + 176#64 →
    s.readReg64 (.gpr 21#5) = s.sp + 400#64 →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf →
    s.readReg64 (.gpr 27#5) = 1#64 →
    (∀ (s' : State) (root' : List (BitVec 8)) (l' : BitVec 32) (capJ' : Nat)
      (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp) (y0 y1 y2 y3 y4 y5 w' q0 : BitVec 64)
      (q1 q2 q3 q4 q5 : BitVec 32),
      VJg (560 + 16 * hp) capJ'
        ((List.range' L (k + 1)).foldl (Sig16.htStepS seed sk hp) (sigJ, root, t, leaf)).1.length →
      off ≤ offB → offB ≤ off + (k + 1) * W →
      s'.pc = 0x22aeb4#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 d → s'.readReg64 (.gpr 27#5) = 1#64 →
      KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (LInv s.sp d
          ((List.range' L (k + 1)).foldl (Sig16.htStepS seed sk hp) (sigJ, root, t, leaf)).2.2.1
          root'
          ((List.range' L (k + 1)).foldl (Sig16.htStepS seed sk hp) (sigJ, root, t, leaf)).1
          seed sk capJ' ptrJ' hp mask offB N l' y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 (J ∗ F))
        post) →
    SepWP Harness.Text.textProg target s
      (LInv s.sp d t root sigJ seed sk capJ ptrJ hp mask off N l0 z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3
        o4 o5 F) post := by
  intro k
  induction k with
  | zero =>
    intro L s root sigJ t leaf off capJ l0 ptrJ z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 F hk ht
      hleaf hroot hv hM hfit hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 hfin
    rw [List.range'_succ, List.foldl_cons, htStepS_mk, List.range'_zero, List.foldl_nil] at hfin
    rw [Nat.zero_add, Nat.one_mul] at hM hfit
    refine layer hdr hmc h16 hwd hxn hxpk s seed sk hseed hsk L d hp t leaf N off capJ l0 ptrJ
      mask z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 root sigJ (by omega) hd hp0 hp32 ht hleaf hN hNf
      hN64 hroot hv (by omega) hmask F target post hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 ?_
    intro s' root' l' capJ' ptrJ' offB J y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 _ _ hvj ho1 ho2
      hpc' hrun' hal' hsp' h23 _ h27 kk
    rw [if_pos (by omega)] at hpc'
    exact hfin s' root' l' capJ' ptrJ' offB J y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 hvj ho1
      (by rw [Nat.zero_add, Nat.one_mul]; omega) hpc' hrun' hal' hsp'
      (by rw [h23, show L + 1 = d by omega]) h27 kk
  | succ k ih =>
    intro L s root sigJ t leaf off capJ l0 ptrJ z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 F hk ht
      hleaf hroot hv hM hfit hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 hfin
    rw [List.range'_succ, List.foldl_cons, htStepS_mk] at hfin
    rw [Nat.succ_mul] at hM hfit
    refine layer hdr hmc h16 hwd hxn hxpk s seed sk hseed hsk L d hp t leaf N off capJ l0 ptrJ
      mask z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 root sigJ (by omega) hd hp0 hp32 ht hleaf hN hNf
      hN64 hroot hv (by omega) hmask F target post hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 ?_
    intro s' root' l' capJ' ptrJ' offB J y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 hr' hrp hvj ho1 ho2
      hpc' hrun' hal' hsp' h23 h25 h27 kk
    rw [if_neg (by omega)] at hpc'
    have hre := hrp (by omega)
    subst hre
    rw [← hsp']
    refine ih (L + 1) s' _ _ (t >>> hp) (t % 2 ^ hp) offB capJ' l' ptrJ' y0 y1 y2 y3 y4 y5 w' q0
      q1 q2 q3 q4 q5 (J ∗ F) (by omega) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))) hr' hvj
      (by rw [List.length_append, xsigB_length]; omega) (by omega) hpc' hrun' hal'
      (by rw [kk.1 19#5 (by decide), hx19, hsp']) (by rw [kk.1 20#5 (by decide), hx20, hsp'])
      (by rw [kk.1 21#5 (by decide), hx21, hsp']) h23 h25 h27 ?_
    intro s2 root2 l2 capJ2 ptrJ2 offB2 J2 v0 v1 v2 v3 v4 v5 w2 p0 p1 p2 p3 p4 p5 hvj2 hb1 hb2
      hpc2 hrun2 hal2 hsp2 h23b h27b kk2
    refine sepWP_of_pre_eq ?_ (hfin s2 root2 l2 capJ2 ptrJ2 offB2 (J2 ∗ J) v0 v1 v2 v3 v4 v5 w2 p0
      p1 p2 p3 p4 p5 hvj2 (by omega) (by rw [Nat.succ_mul (k + 1)]; omega) hpc2 hrun2 hal2 (hsp2.trans hsp') h23b h27b
      (kk.trans kk2))
    rw [hsp', sepConj_assoc]

end Harness.Shake.Sign16
