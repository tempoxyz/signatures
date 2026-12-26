/-
The signing math of `slh_sign_internal`, for any SHAKE parameter set: the WOTS+ signature, the
XMSS authentication path and signature, one hypertree layer, and the FORS signature, each as the
binary builds it and each equal to its FIPS 205 algorithm. No addresses, registers or step counts,
and no fixed `n`.

The WOTS+ chains and the FORS secret keys are computed in line and are stated here outright.
The callees the signer runs as separate functions (`xmss_node`, `xmss_pk_from_sig`,
`wots_digits`, `fors_node`) are arguments, each with its equation with `Spec` as a hypothesis;
the per-`n` files supply them (`SigInst16`).
-/
import Harness.Shake.Adrs
open Harness.Adrs

namespace Harness.Shake.SigMath

abbrev Bytes := List (BitVec 8)

theorem flatMap_range_congr {β : Type} {f g : Nat → List β} (n : Nat)
    (h : ∀ c, c < n → f c = g c) : (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    rw [ih (fun c hc => h c (by omega)), h n (by omega)]

theorem foldl_range_congr {β : Type} {f g : β → Nat → β} (n : Nat) (x : β)
    (h : ∀ y k, k < n → f y k = g y k) :
    (List.range n).foldl f x = (List.range n).foldl g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih x (fun y k hk => h y k (by omega)), h _ n (by omega)]

theorem ofNat_toNat32 (c : Nat) (h : c < 2 ^ 32) : (BitVec.ofNat 32 c).toNat = c := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem len_lt (p : Spec.Params) (hv : p.Valid) : p.len < 2 ^ 32 := by
  have hl := hv.lgw_eq
  rcases hv.n_cases with hn | hn | hn <;>
    simp only [Spec.Params.len, Spec.Params.len1, Spec.Params.len2, Spec.Params.w, hn, hl] <;> decide

/-! ## WOTS+ (Algorithm 10's call of Algorithm 7) -/

/-- `F` under the WOTS_HASH address of key pair `i`, chain `c`, hash index `j`. -/
abbrev fG (n : Nat) (seed : Bytes) (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (m : Bytes) : Bytes :=
  Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) n

/-- `s` chain hashes from hash index `j`. -/
def chainG (n : Nat) (seed : Bytes) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) :
    Nat → Nat → Bytes → Bytes
  | _, 0, m => m
  | j, s + 1, m => chainG n seed layer tree i c (j + 1) s (fG n seed layer tree i c (BitVec.ofNat 32 j) m)

/-- Chain `c`'s secret key (`PRF`, address type `WOTS_PRF`). -/
abbrev skG (n : Nat) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (c : Nat) : Bytes :=
  Spec.shake256 (seed ++ (toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32).bytes ++ sk) n

/-- The WOTS+ signature: chain `c` runs `ds[c]` steps from its secret key. -/
def wsigG (n len : Nat) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ds : List Nat) : Bytes :=
  (List.range len).flatMap fun c =>
    chainG n seed layer tree kp (BitVec.ofNat 32 c) 0 ds[c]! (skG n seed sk layer tree kp c)

theorem chainG_foldl (n : Nat) (seed : Bytes) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32)
    (s : Nat) : ∀ (j : Nat) (m : Bytes), chainG n seed layer tree i c j s m =
      (List.range s).foldl (fun tmp k => fG n seed layer tree i c (BitVec.ofNat 32 (j + k)) tmp) m := by
  induction s with
  | zero => intro j m; rfl
  | succ s ih =>
    intro j m
    rw [chainG, ih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.add_zero]
    exact foldl_range_congr s _ (fun y k _ => by rw [show j + 1 + k = j + (k + 1) by omega])

theorem chainG_length (n : Nat) (seed : Bytes) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32)
    (s : Nat) : ∀ (j : Nat) (m : Bytes), m.length = n → (chainG n seed layer tree i c j s m).length = n := by
  induction s with
  | zero => intro j m hm; exact hm
  | succ s ih => intro j m _; exact ih _ _ (Spec.shake256_length _ _)

theorem flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.succ_mul]; omega

theorem wsigG_length (n len : Nat) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (ds : List Nat) : (wsigG n len seed sk layer tree kp ds).length = len * n := by
  unfold wsigG
  rw [flatMap_length_const _ _ n (fun c => chainG_length _ _ _ _ _ _ _ _ _ (Spec.shake256_length _ _)),
    List.length_range]

/-- `wsigG` is `wots_sign` (Algorithm 10's call of Algorithm 7) under the WOTS_HASH address of
key pair `kp`, when `ds` are `msg`'s digits. -/
theorem wsigG_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hv : p.Valid)
    (seed sk msg : Bytes) (ds : List Nat) (hds : Spec.wotsDigits p msg = ds)
    (hlt : ∀ c, c < p.len → ds[c]! < 16) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat)
    (htr : adrs.tree = tree.toNat) :
    wsigG p.n p.len seed sk layer tree kp ds =
      Spec.wotsSign p msg sk seed { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } := by
  have hL := len_lt p hv
  unfold Spec.wotsSign
  rw [hds]
  simp only [Spec.PRF, Spec.chain, Spec.F, hf]
  unfold wsigG
  apply flatMap_range_congr
  intro c hc
  have hc' : (BitVec.ofNat 32 c).toNat = c := ofNat_toNat32 c (by omega)
  have hd := hlt c hc
  generalize ds[c]! = dc at *
  rw [chainG_foldl]
  simp only [skG]
  rw [show toSpec layer tree 5#32 kp (BitVec.ofNat 32 c) 0#32 = { Spec.wotsSkAdrs
      { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } with word2 := c } from by
    simp [toSpec, Spec.wotsSkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PRF, hla, htr, hc']]
  refine foldl_range_congr _ _ (fun y k hk => ?_)
  have hk32 : (BitVec.ofNat 32 k).toNat = k := ofNat_toNat32 k (by omega)
  simp only [fG]
  refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ y) p.n) ?_
  simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.WOTS_HASH, hla, htr, hc', hk32]

/-! ## XMSS (Algorithm 10) -/

/-- The authentication path of leaf `leaf`: the sibling at every height below `hp`, from the
node function `node`. -/
def xauthG (node : Nat → BitVec 32 → Bytes) (leaf hp : Nat) : Bytes :=
  (List.range hp).flatMap fun j => node j (BitVec.ofNat 32 ((leaf / 2 ^ j) ^^^ 1))

/-- The XMSS signature at leaf `leaf`, from the digits `ds` of the signed node. -/
def xsigG (n len : Nat) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64)
    (node : Nat → BitVec 32 → Bytes) (leaf hp : Nat) (ds : List Nat) : Bytes :=
  wsigG n len seed sk layer tree (BitVec.ofNat 32 leaf) ds ++ xauthG node leaf hp

/-- `xmss_node`'s equation with Algorithm 9 under layer `layer` and tree `tree`. -/
def NodeOk (p : Spec.Params) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64)
    (node : Nat → BitVec 32 → Bytes) : Prop :=
  ∀ z (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
    node z i = Spec.xmssNode p sk i.toNat z seed
      { Spec.Adrs.zero with layer := layer.toNat, tree := tree.toNat }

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

/-- `xauthG` is Algorithm 10's `AUTH`. -/
theorem xauthG_eq_spec (p : Spec.Params) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64)
    (node : Nat → BitVec 32 → Bytes) (hnode : NodeOk p seed sk layer tree node) (leaf hp : Nat)
    (hhp : p.hp = hp) (hp32 : hp ≤ 32) (hleaf : leaf < 2 ^ hp) :
    xauthG node leaf hp = (List.range p.hp).flatMap fun j =>
      Spec.xmssNode p sk ((leaf / 2 ^ j) ^^^ 1) j seed
        { Spec.Adrs.zero with layer := layer.toNat, tree := tree.toNat } := by
  rw [hhp]
  unfold xauthG
  apply flatMap_range_congr
  intro j hj
  have hb := sib_bound leaf hp j hleaf hj hp32
  have hlt : (leaf / 2 ^ j) ^^^ 1 < 2 ^ 32 := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have : ((leaf / 2 ^ j) ^^^ 1) + 1 ≤ (((leaf / 2 ^ j) ^^^ 1) + 1) * 2 ^ j :=
      Nat.le_mul_of_pos_right _ this
    omega
  rw [hnode j _ (by rw [ofNat_toNat32 _ hlt]; exact hb), ofNat_toNat32 _ hlt]

/-- `xsigG` is `xmss_sign` (Algorithm 10) at layer `j`, tree `tree`. -/
theorem xsigG_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hv : p.Valid)
    (seed sk msg : Bytes) (ds : List Nat) (hds : Spec.wotsDigits p msg = ds)
    (hlt : ∀ c, c < p.len → ds[c]! < 16) (j tree leaf hp : Nat)
    (hj : j < 2 ^ 32) (ht : tree < 2 ^ 64) (hhp : p.hp = hp) (hp32 : hp ≤ 32) (hleaf : leaf < 2 ^ hp)
    (node : Nat → BitVec 32 → Bytes)
    (hnode : NodeOk p seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) node) :
    xsigG p.n p.len seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) node leaf hp ds =
      Spec.xmssSign p msg sk leaf seed { Spec.Adrs.zero with layer := j, tree := tree } := by
  have hjn : (BitVec.ofNat 32 j).toNat = j := ofNat_toNat32 j hj
  have htn : (BitVec.ofNat 64 tree).toNat = tree := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ht
  have hl32 : leaf < 2 ^ 32 := Nat.lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) hp32)
  unfold xsigG Spec.xmssSign
  rw [wsigG_eq_spec p hf hv seed sk msg ds hds hlt _ _ _ { Spec.Adrs.zero with layer := j, tree := tree }
    hjn.symm htn.symm, xauthG_eq_spec p seed sk _ _ node hnode leaf hp hhp hp32 hleaf, hjn, htn,
    ofNat_toNat32 leaf hl32]

/-! ## Hypertree (Algorithm 12) -/

/-- The callees a hypertree layer runs: `node` is `xmss_node` under a layer and tree, `root` is
`xmss_pk_from_sig` (layer, tree, leaf, signature, digits, `h'`), `wdig` is `wots_digits`. -/
structure HtModel where
  node : BitVec 32 → BitVec 64 → Nat → BitVec 32 → Bytes
  root : BitVec 32 → BitVec 64 → BitVec 32 → Bytes → List Nat → Nat → Bytes
  wdig : Bytes → List Nat

/-- The callees' equations with `Spec`, for messages of `n` bytes. -/
structure HtModel.Ok (p : Spec.Params) (seed sk : Bytes) (hp : Nat) (M : HtModel) : Prop where
  node_eq : ∀ layer tree, NodeOk p seed sk layer tree (M.node layer tree)
  wdig_eq : ∀ msg : Bytes, msg.length = p.n → Spec.wotsDigits p msg = M.wdig msg
  wdig_lt : ∀ msg : Bytes, msg.length = p.n → ∀ c, c < p.len → (M.wdig msg)[c]! < 16
  root_eq : ∀ (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig msg : Bytes)
    (adrs : Spec.Adrs), msg.length = p.n → adrs.layer = layer.toNat → adrs.tree = tree.toNat →
    M.root layer tree kp sig (M.wdig msg) hp = Spec.xmssPkFromSig p kp.toNat sig msg seed adrs
  root_length : ∀ layer tree kp sig ds, (M.root layer tree kp sig ds hp).length = p.n

/-- One hypertree layer as the binary runs it: sign the current root, climb to the next one. -/
def htStepG (n len : Nat) (seed sk : Bytes) (hp : Nat) (M : HtModel)
    (st : Bytes × Bytes × Nat × Nat) (j : Nat) : Bytes × Bytes × Nat × Nat :=
  let (sig, root, tree, leaf) := st
  let s := xsigG n len seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree)
    (M.node (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree)) leaf hp (M.wdig root)
  (sig ++ s, M.root (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf) s
    (M.wdig root) hp, tree >>> hp, tree % 2 ^ hp)

/-- One layer of `Spec.htSign`, as its fold states it. -/
def htLayerS (p : Spec.Params) (skSeed pkSeed : Bytes)
    (st : Bytes × Bytes × Nat × Nat) (j : Nat) : Bytes × Bytes × Nat × Nat :=
  let (sig, root, tree, leaf) := st
  let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
  let s := Spec.xmssSign p root skSeed leaf pkSeed adrs
  (sig ++ s, Spec.xmssPkFromSig p leaf s root pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp)

theorem htSign_fold (p : Spec.Params) (m sk pk : Bytes) (t l : Nat) :
    Spec.htSign p m sk pk t l = ((List.range p.d).foldl (htLayerS p sk pk) ([], m, t, l)).1 := rfl

/-- Layer by layer, from an `n`-byte root, a tree below `2^64` and a leaf below `2^hp`. -/
theorem htStepG_fold (p : Spec.Params) (hf : p.family = .shake) (hv : p.Valid)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (seed sk : Bytes) (M : HtModel)
    (hM : M.Ok p seed sk hp) :
    ∀ (js : List Nat) (st : Bytes × Bytes × Nat × Nat), (∀ j ∈ js, j < 2 ^ 32) →
      st.2.1.length = p.n → st.2.2.1 < 2 ^ 64 → st.2.2.2 < 2 ^ hp →
      js.foldl (htStepG p.n p.len seed sk hp M) st = js.foldl (htLayerS p sk seed) st := by
  intro js
  induction js with
  | nil => intro st _ _ _ _; rfl
  | cons j js ih =>
    rintro ⟨sig, root, tree, leaf⟩ hjs hroot ht hleaf
    dsimp only at hroot ht hleaf
    simp only [List.foldl_cons]
    have hj : j < 2 ^ 32 := hjs j (List.mem_cons_self ..)
    have hl32 : leaf < 2 ^ 32 :=
      Nat.lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) (by omega))
    have e : htStepG p.n p.len seed sk hp M (sig, root, tree, leaf) j =
        htLayerS p sk seed (sig, root, tree, leaf) j := by
      simp only [htStepG, htLayerS]
      rw [xsigG_eq_spec p hf hv seed sk root _ (hM.wdig_eq root hroot) (hM.wdig_lt root hroot)
        j tree leaf hp hj ht hhp (by omega) hleaf _ (hM.node_eq _ _)]
      rw [hM.root_eq (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf) _ root
        { Spec.Adrs.zero with layer := j, tree := tree } hroot
        (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32, hhp]
    rw [e]
    refine ih _ (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')) ?_ ?_ ?_
    · rw [← e]; exact hM.root_length _ _ _ _ _
    · simp only [htLayerS]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht
    · simp only [htLayerS, hhp]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The binary's layer fold from layer 0 is `Spec.htSign`. -/
theorem htG_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hv : p.Valid)
    (seed sk : Bytes) (M : HtModel) (hM : M.Ok p seed sk p.hp)
    (msg : Bytes) (hm : msg.length = p.n) (t l : Nat) (ht : t < 2 ^ 64) (hlh : l < 2 ^ p.hp) :
    ((List.range p.d).foldl (htStepG p.n p.len seed sk p.hp M) ([], msg, t, l)).1 =
      Spec.htSign p msg sk seed t l := by
  have := hv.hp_le
  have := hv.d_le
  rw [htSign_fold, htStepG_fold p hf hv p.hp rfl (by omega) seed sk M hM (List.range p.d) _
    (fun j hj => by rw [List.mem_range] at hj; omega) hm ht hlh]

/-! ## FORS (Algorithm 16) -/

/-- The FORS secret key of leaf `d` of tree `i` (`PRF`, address type `FORS_PRF`). -/
abbrev fskG (n : Nat) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (i d a : Nat) : Bytes :=
  Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32
    (BitVec.ofNat 32 (i * 2 ^ a + d))).bytes ++ sk) n

/-- Tree `i`'s part of the signature: the leaf's secret key, then the siblings `fnode` gives. -/
def ftreeG (n : Nat) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (fnode : Nat → BitVec 32 → Bytes) (a i d : Nat) : Bytes :=
  fskG n seed sk layer tree kp i d a ++ (List.range' 0 a).flatMap fun j =>
    fnode j (BitVec.ofNat 32 (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1)))

/-- The first `k` trees' parts, with leaves `ds`. -/
def forsSigG (n : Nat) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (fnode : Nat → BitVec 32 → Bytes) (a : Nat) (ds : List Nat) (k : Nat) : Bytes :=
  (List.range k).flatMap fun i => ftreeG n seed sk layer tree kp fnode a i (ds.getD i 0)

/-- `fors_node`'s equation with Algorithm 15 under the FORS_TREE address. -/
def FNodeOk (p : Spec.Params) (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (fnode : Nat → BitVec 32 → Bytes) : Prop :=
  ∀ z (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
    fnode z i = Spec.forsNode p sk i.toNat z seed
      ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Tree `i` with leaf `d`: `fors_skGen` of the leaf and its authentication path. -/
theorem ftreeG_spec (p : Spec.Params) (hf : p.family = .shake)
    (seed sk : Bytes) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (fnode : Nat → BitVec 32 → Bytes) (hfn : FNodeOk p seed sk layer tree kp fnode)
    (a i d : Nat) (hI : (i + 1) * 2 ^ a ≤ 2 ^ 32) (hd : d < 2 ^ a) :
    ftreeG p.n seed sk layer tree kp fnode a i d =
      Spec.forsSkGen p sk seed ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩
          (i * 2 ^ a + d) ++
        (List.range a).flatMap fun j =>
          Spec.forsNode p sk (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1)) j seed
            ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ := by
  have hlt : i * 2 ^ a + d < 2 ^ 32 := by rw [Nat.succ_mul] at hI; omega
  unfold ftreeG
  congr 1
  · simp only [fskG, Spec.forsSkGen, Spec.PRF, hf]
    congr 3
    simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.FORS_PRF, Nat.mod_eq_of_lt hlt]
  · rw [← List.range_eq_range']
    refine flatMap_congr' fun j hj => ?_
    have hj : j < a := List.mem_range.mp hj
    have hpj : 2 ^ a = 2 ^ (a - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hq : d / 2 ^ j < 2 ^ (a - j) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpj]; exact hd)
    have hs : d / 2 ^ j ^^^ 1 < 2 ^ (a - j) :=
      Nat.xor_lt_two_pow hq (Nat.one_lt_two_pow (by omega))
    have hv1 : i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) + 1 ≤ (i + 1) * 2 ^ (a - j) := by
      rw [Nat.succ_mul]; omega
    have hv2 : (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ 32 := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ hv1) ?_
      rw [Nat.mul_assoc, ← hpj]; exact hI
    have hv3 : i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) < 2 ^ 32 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have := Nat.le_mul_of_pos_right (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) + 1) this
      omega
    have ht : (BitVec.ofNat 32 (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1))).toNat =
        i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) := ofNat_toNat32 _ hv3
    rw [hfn j _ (by rw [ht]; exact hv2), ht]

/-- The whole FORS signature: `fors_sign` (Algorithm 16) of `md`, when `ds` are the digits
`base_2b(md, a, k)`. -/
theorem forsSigG_eq_spec (p : Spec.Params) (hf : p.family = .shake)
    (seed sk md : Bytes) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (fnode : Nat → BitVec 32 → Bytes) (hfn : FNodeOk p seed sk layer tree kp fnode)
    (ds : List Nat) (hds : Spec.base2b md p.a p.k = ds) (hlen : ds.length = p.k)
    (hdsa : ∀ x ∈ ds, x < 2 ^ p.a) (hk : p.k * 2 ^ p.a ≤ 2 ^ 32) :
    forsSigG p.n seed sk layer tree kp fnode p.a ds p.k =
      Spec.forsSign p md sk seed ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ := by
  unfold forsSigG Spec.forsSign
  simp only [hds]
  refine flatMap_congr' fun i hi => ?_
  have hik : i < p.k := List.mem_range.mp hi
  have hg : ds.getD i 0 = ds[i]! := by
    simp [List.getD_eq_getElem?_getD, hlen ▸ hik]
  rw [hg]
  have hd : ds[i]! < 2 ^ p.a := by
    rw [getElem!_pos ds i (by omega)]; exact hdsa _ (List.getElem_mem _)
  rw [ftreeG_spec p hf seed sk layer tree kp fnode hfn p.a i ds[i]! (Nat.le_trans
    (Nat.mul_le_mul_right _ (by omega)) hk) hd]

end Harness.Shake.SigMath
