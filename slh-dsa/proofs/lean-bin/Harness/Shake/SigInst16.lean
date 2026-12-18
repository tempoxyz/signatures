/-
The `n = 16` signing math as an instance of the generic one (`SigMath`, `SigSpec`): the
`Sig16` pieces are the generic pieces at `n = 16` with the `n = 16` callee models, the models
satisfy their equations (`models16_ok`), and `sign16_eq_spec` follows from `signG_eq_spec`.
-/
import Harness.Shake.SigSpec
import Harness.Shake.Sig16Spec

namespace Harness.Shake.Sig16

open SigMath

theorem chainH_eq (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32)
    (s : Nat) : ∀ (j : Nat) (m : List (BitVec 8)),
      Xmss16.chainH seed layer tree i c j s m = chainG 16 seed layer tree i c j s m := by
  induction s with
  | zero => intro j m; rfl
  | succ s ih => intro j m; simp only [Xmss16.chainH, chainG]; exact ih _ _

theorem wsigB_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (ds : List Nat) :
    wsigB seed sk layer tree kp ds = wsigG 16 35 seed sk layer tree kp ds := by
  unfold wsigB wsigG
  simp only [chainH_eq]

theorem xsigB_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf hp : Nat)
    (msg : List (BitVec 8)) :
    xsigB seed sk layer tree leaf hp msg =
      xsigG 16 35 seed sk layer tree (Xmss16.xmssH seed sk layer tree) leaf hp (WDig16.wdig msg) := by
  unfold xsigB xsigG
  rw [wsigB_eq]
  rfl

/-- The hypertree callees at `n = 16`. -/
def ht16 (seed sk : List (BitVec 8)) : HtModel :=
  ⟨Xmss16.xmssH seed sk, Xpk16.rootP seed, WDig16.wdig⟩

theorem htStepS_eq (seed sk : List (BitVec 8)) (hp : Nat) :
    htStepS seed sk hp = htStepG 16 35 seed sk hp (ht16 seed sk) := by
  funext st j
  obtain ⟨sig, root, tree, leaf⟩ := st
  simp only [htStepS, htStepG, xsigB_eq]
  rfl

theorem forsSigL_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) (k : Nat) :
    forsSigL seed sk layer tree kp a ds k =
      forsSigG 16 seed sk layer tree kp (Fors16.forsH seed sk layer tree 3#32 kp) a ds k := rfl

/-- The callee models at `n = 16`. -/
def models16 (p : Spec.Params) : Models where
  hmsg r seed root msg :=
    Sponge.finishRef (HMsg16.result r seed root msg).1 (HMsg16.result r seed root msg).2 p.m
  fnode seed sk layer tree kp := Fors16.forsH seed sk layer tree 3#32 kp
  fpk seed tree kp sig ds :=
    Sponge.finishRef (Fpk16.rootsSt seed 0#32 tree 3#32 kp sig ds p.a p.k).1
      (Fpk16.rootsSt seed 0#32 tree 3#32 kp sig ds p.a p.k).2 16
  ht := ht16

theorem ht16_ok (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hv : p.Valid)
    (seed sk : List (BitVec 8)) : (ht16 seed sk).Ok p seed sk p.hp where
  node_eq layer tree z i hi := Xmss16.xmss16_eq_spec p hf hn hv.lgw_eq seed sk layer tree z i hi
  wdig_eq msg hm := WDig16.wotsDigits_eq p hn hv.lgw_eq msg (hn ▸ hm)
  wdig_lt msg hm c hc := by
    have hl := Xpk16.wdig_length msg (hn ▸ hm)
    have h35 := Xmss16.len35 p hn hv.lgw_eq
    show (WDig16.wdig msg)[c]! < 16
    rw [getElem!_pos (WDig16.wdig msg) c (by omega)]
    exact Xpk16.wdig_lt msg c (by omega)
  root_eq layer tree kp sig msg adrs hm hla htr :=
    Xpk16.xpk16_eq_spec p hf hn hv.lgw_eq p.hp rfl (by have := hv.hp_le; omega) seed sig msg
      (hn ▸ hm) layer tree kp adrs hla htr
  root_length layer tree kp sig ds := by
    rw [hn]; exact Xpk16.rootP_length _ _ _ _ _ _ _

theorem models16_ok (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hv : p.Valid) :
    (models16 p).Ok p where
  hmsg_eq r seed root msg := HMsg16.hMsg16_eq_spec p hf r seed root msg
  fnode_eq seed sk layer tree kp z i hi := Fors16.fors16_eq_spec p hf hn seed sk layer tree kp z i hi
  fpk_eq seed tree kp sig md :=
    Fpk16.fpk16_eq_spec p hf hn seed sig md 0#32 tree 3#32 kp
      ⟨0, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ rfl rfl rfl rfl p.a p.k
      (by have := hv.a_le; omega) rfl rfl (VfySpec.ka_le p hv)
  fpk_length seed tree kp sig ds := by rw [hn]; exact Xpk16.finishRef_length _ _ _
  ht_ok seed sk := ht16_ok p hf hn hv seed sk

/-- `Sig16.signB` is the generic signature at `n = 16`. -/
theorem signB_eq (p : Spec.Params) (hn : p.n = 16) (hl : p.lgw = 4) (msg sk addrnd : List (BitVec 8)) :
    signB p msg sk addrnd = signG p (models16 p) msg sk addrnd := by
  have hb0 : Spec.block p sk 0 = sk.take 16 := by simp [Spec.block, hn]
  have hb1 : Spec.block p sk 1 = (sk.drop 16).take 16 := by simp [Spec.block, hn]
  have hb2 : Spec.block p sk 2 = (sk.drop 32).take 16 := by simp [Spec.block, hn]
  have hb3 : Spec.block p sk 3 = (sk.drop 48).take 16 := by simp [Spec.block, hn]
  have hlen := Xmss16.len35 p hn hl
  simp only [signG, rG, sigFG, sigHG, pkFG, dsG, digG, tG, lG, hb0, hb1, hb2, hb3, hn, hlen,
    models16, ← htStepS_eq, ← forsSigL_eq]
  rfl

/-- `sign16_eq_spec`, from the generic theorem. -/
theorem sign16_eq_spec' (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (hv : p.Valid) (msg sk addrnd : List (BitVec 8)) :
    Spec.slhSignInternal p msg sk addrnd = signB p msg sk addrnd := by
  rw [signB_eq p hn hv.lgw_eq]
  exact signG_eq_spec p hf hv (models16 p) (models16_ok p hf hn hv) msg sk addrnd

end Harness.Shake.Sig16
