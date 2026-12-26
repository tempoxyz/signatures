/-
The hypertree signature `slh_sign_internal::<16>` builds, layer by layer, and its equality with
FIPS 205's `ht_sign` (Algorithm 12) for the SHAKE parameter sets with `n = 16`. No addresses,
registers or step counts: the binary glue states its results with `wsigB`, `xauthB` and `htStepS`.
-/
import Harness.Shake.Xpk16Spec
open Harness.Adrs

namespace Harness.Shake.Sig16

/-- The WOTS+ signature (Algorithm 10's `wots_sign`): chain `c` runs `ds[c]` steps from its
secret key. -/
def wsigB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ds : List Nat) : List (BitVec 8) :=
  (List.range 35).flatMap fun c =>
    Xmss16.chainH seed layer tree kp (BitVec.ofNat 32 c) 0 ds[c]! (Xmss16.skC seed sk layer tree kp c)

/-- The authentication path of leaf `leaf`: the sibling at every height below `hp`. -/
def xauthB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf hp : Nat) :
    List (BitVec 8) :=
  (List.range hp).flatMap fun j =>
    Xmss16.xmssH seed sk layer tree j (BitVec.ofNat 32 ((leaf / 2 ^ j) ^^^ 1))

/-- The XMSS signature of `msg` at leaf `leaf`. -/
def xsigB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf hp : Nat)
    (msg : List (BitVec 8)) : List (BitVec 8) :=
  wsigB seed sk layer tree (BitVec.ofNat 32 leaf) (WDig16.wdig msg) ++ xauthB seed sk layer tree leaf hp

/-- One hypertree layer as the binary runs it: sign the current root, climb to the next one. -/
def htStepS (seed sk : List (BitVec 8)) (hp : Nat)
    (st : List (BitVec 8) × List (BitVec 8) × Nat × Nat) (j : Nat) :
    List (BitVec 8) × List (BitVec 8) × Nat × Nat :=
  let (sig, root, tree, leaf) := st
  let s := xsigB seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) leaf hp root
  (sig ++ s, Xpk16.rootP seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf) s
    (WDig16.wdig root) hp, tree >>> hp, tree % 2 ^ hp)

theorem chainH_length' (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (i c : BitVec 32) (n j : Nat) (m : List (BitVec 8)) (hm : m.length = 16) :
    (Xmss16.chainH seed layer tree i c j n m).length = 16 :=
  Xmss16.chainH_length seed layer tree i c n j m hm

theorem wsigB_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (ds : List Nat) : (wsigB seed sk layer tree kp ds).length = 560 := by
  unfold wsigB
  rw [List.length_flatMap]
  have : ∀ c, (Xmss16.chainH seed layer tree kp (BitVec.ofNat 32 c) 0 ds[c]!
      (Xmss16.skC seed sk layer tree kp c)).length = 16 := fun c =>
    chainH_length' _ _ _ _ _ _ _ _ (by simp [Xmss16.skC, Spec.shake256_length])
  simp only [this, List.map_const', List.length_range]
  rfl

/-- `wsigB` is `wots_sign` (Algorithm 10's call of Algorithm 7) under the WOTS_HASH address of
keypair `kp`. -/
theorem wsigB_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hl : p.lgw = 4)
    (seed sk msg : List (BitVec 8)) (hm : msg.length = 16) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat)
    (htr : adrs.tree = tree.toNat) :
    wsigB seed sk layer tree kp (WDig16.wdig msg) =
      Spec.wotsSign p msg sk seed { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } := by
  have hlen := Xmss16.len35 p hn hl
  have hdl := Xpk16.wdig_length msg hm
  have hlt := Xpk16.wdig_lt msg
  unfold Spec.wotsSign
  rw [WDig16.wotsDigits_eq p hn hl msg hm]
  simp only [Spec.PRF, Spec.chain, Spec.F, hf, hn, hlen]
  unfold wsigB
  apply Xmss16.flatMap_range_congr
  intro c hc
  have hc' : (BitVec.ofNat 32 c).toNat = c := Xmss16.ofNat_toNat32 c (by omega)
  have hd : (WDig16.wdig msg)[c]! < 16 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hlt c (by omega)
  generalize (WDig16.wdig msg)[c]! = dc at *
  rw [Xmss16.chainH_foldl]
  simp only [Xmss16.skC]
  rw [show toSpec layer tree 5#32 kp (BitVec.ofNat 32 c) 0#32 = { Spec.wotsSkAdrs
      { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } with word2 := c } from by
    simp [toSpec, Spec.wotsSkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PRF, hla, htr, hc']]
  refine Xmss16.foldl_range_congr _ _ (fun y k hk => ?_)
  have hk32 : (BitVec.ofNat 32 k).toNat = k := Xmss16.ofNat_toNat32 k (by omega)
  simp only [Xmss16.Fh]
  refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ y) 16) ?_
  simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.WOTS_HASH, hla, htr, hc', hk32]

/-- The sibling index at height `j` stays below `2^(hp - j)`. -/
theorem sib_bound (leaf hp j : Nat) (hleaf : leaf < 2 ^ hp) (hj : j < hp) (hp32 : hp ≤ 32) :
    (((leaf / 2 ^ j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ 32 := by
  have hpow : 2 ^ hp = 2 ^ (hp - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  have hx : leaf / 2 ^ j < 2 ^ (hp - j) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact hleaf)
  have h1 : 1 < 2 ^ (hp - j) := Nat.one_lt_two_pow (by omega)
  have hxor : (leaf / 2 ^ j) ^^^ 1 < 2 ^ (hp - j) := Nat.xor_lt_two_pow hx h1
  calc (((leaf / 2 ^ j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ (hp - j) * 2 ^ j := Nat.mul_le_mul_right _ hxor
    _ = 2 ^ hp := hpow.symm
    _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hp32

/-- `xauthB` is Algorithm 10's `AUTH`. -/
theorem xauthB_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hl : p.lgw = 4)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf hp : Nat)
    (hhp : p.hp = hp) (hp32 : hp ≤ 32) (hleaf : leaf < 2 ^ hp) :
    xauthB seed sk layer tree leaf hp = (List.range p.hp).flatMap fun j =>
      Spec.xmssNode p sk ((leaf / 2 ^ j) ^^^ 1) j seed
        { Spec.Adrs.zero with layer := layer.toNat, tree := tree.toNat } := by
  rw [hhp]
  unfold xauthB
  apply Xmss16.flatMap_range_congr
  intro j hj
  have hb := sib_bound leaf hp j hleaf hj hp32
  have hlt : (leaf / 2 ^ j) ^^^ 1 < 2 ^ 32 := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have : ((leaf / 2 ^ j) ^^^ 1) + 1 ≤ (((leaf / 2 ^ j) ^^^ 1) + 1) * 2 ^ j := Nat.le_mul_of_pos_right _ this
    omega
  have e := Xmss16.xmss16_eq_spec p hf hn hl seed sk layer tree j
    (BitVec.ofNat 32 ((leaf / 2 ^ j) ^^^ 1)) (by rw [Xmss16.ofNat_toNat32 _ hlt]; exact hb)
  rw [e, Xmss16.ofNat_toNat32 _ hlt]

/-- `xsigB` is `xmss_sign` (Algorithm 10) at layer `j`, tree `tree`. -/
theorem xsigB_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hl : p.lgw = 4)
    (seed sk msg : List (BitVec 8)) (hm : msg.length = 16) (j tree leaf hp : Nat)
    (hj : j < 2 ^ 32) (ht : tree < 2 ^ 64) (hhp : p.hp = hp) (hp32 : hp ≤ 32)
    (hleaf : leaf < 2 ^ hp) :
    xsigB seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) leaf hp msg =
      Spec.xmssSign p msg sk leaf seed { Spec.Adrs.zero with layer := j, tree := tree } := by
  have hjn : (BitVec.ofNat 32 j).toNat = j := Xmss16.ofNat_toNat32 j hj
  have htn : (BitVec.ofNat 64 tree).toNat = tree := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ht
  have hl32 : leaf < 2 ^ 32 := Nat.lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) hp32)
  unfold xsigB Spec.xmssSign
  rw [wsigB_eq_spec p hf hn hl seed sk msg hm _ _ _ { Spec.Adrs.zero with layer := j, tree := tree }
    hjn.symm htn.symm, xauthB_eq_spec p hf hn hl seed sk _ _ leaf hp hhp hp32 hleaf, hjn, htn,
    Xmss16.ofNat_toNat32 leaf hl32]

/-- One layer of `Spec.htSign`, as its fold states it. -/
def htLayerS (p : Spec.Params) (skSeed pkSeed : List (BitVec 8))
    (st : List (BitVec 8) × List (BitVec 8) × Nat × Nat) (j : Nat) :
    List (BitVec 8) × List (BitVec 8) × Nat × Nat :=
  let (sig, root, tree, leaf) := st
  let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
  let s := Spec.xmssSign p root skSeed leaf pkSeed adrs
  (sig ++ s, Spec.xmssPkFromSig p leaf s root pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp)

theorem htSign_fold (p : Spec.Params) (m sk pk : List (BitVec 8)) (t l : Nat) :
    Spec.htSign p m sk pk t l = ((List.range p.d).foldl (htLayerS p sk pk) ([], m, t, l)).1 := rfl

/-- Layer by layer, from a 16-byte root, a tree below `2^64` and a leaf below `2^hp`. -/
theorem htStepS_fold (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (seed sk : List (BitVec 8)) :
    ∀ (js : List Nat) (st : List (BitVec 8) × List (BitVec 8) × Nat × Nat), (∀ j ∈ js, j < 2 ^ 32) →
      st.2.1.length = 16 → st.2.2.1 < 2 ^ 64 → st.2.2.2 < 2 ^ hp →
      js.foldl (htStepS seed sk hp) st = js.foldl (htLayerS p sk seed) st := by
  intro js
  induction js with
  | nil => intro st _ _ _ _; rfl
  | cons j js ih =>
    rintro ⟨sig, root, tree, leaf⟩ hjs hroot ht hleaf
    dsimp only at hroot ht hleaf
    simp only [List.foldl_cons]
    have hj : j < 2 ^ 32 := hjs j (List.mem_cons_self ..)
    have hl32 : leaf < 2 ^ 32 := Nat.lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) (by omega))
    have e : htStepS seed sk hp (sig, root, tree, leaf) j = htLayerS p sk seed (sig, root, tree, leaf) j := by
      simp only [htStepS, htLayerS]
      rw [xsigB_eq_spec p hf hn hl seed sk root hroot j tree leaf hp hj ht hhp (by omega) hleaf]
      rw [Xpk16.xpk16_eq_spec p hf hn hl hp hhp hp32 seed _ root hroot (BitVec.ofNat 32 j)
        (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf) { Spec.Adrs.zero with layer := j, tree := tree }
        (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32, hhp]
    rw [e]
    refine ih _ (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')) ?_ ?_ ?_
    · rw [← e]; exact Xpk16.rootP_length _ _ _ _ _ _ _
    · simp only [htLayerS]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht
    · simp only [htLayerS, hhp]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The binary's layer fold from layer 0 is `Spec.htSign`. -/
theorem htS_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (hd : p.d < 2 ^ 32)
    (seed sk msg : List (BitVec 8)) (hm : msg.length = 16) (t l : Nat) (ht : t < 2 ^ 64)
    (hlh : l < 2 ^ hp) :
    ((List.range p.d).foldl (htStepS seed sk hp) ([], msg, t, l)).1 =
      Spec.htSign p msg sk seed t l := by
  rw [htSign_fold, htStepS_fold p hf hn hl hp hhp hp32 seed sk (List.range p.d) _
    (fun j hj => by rw [List.mem_range] at hj; omega) hm ht hlh]

end Harness.Shake.Sig16
