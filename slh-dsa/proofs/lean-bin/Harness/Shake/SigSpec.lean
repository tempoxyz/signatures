/-
`slh_sign_internal` against FIPS 205 Algorithm 19 for any SHAKE parameter set, over pure data.

`sign_eq_spec_of` is Algorithm 19 from the callees' equations (`PRF_msg`, `H_msg`, `fors_sign`,
`fors_pkFromSig`, `ht_sign`): the shape of a signer that calls each sub-algorithm. `signG` is the
signature the binary assembles from its callee models (`Models`), and `signG_eq_spec` says it is
`Spec.slhSignInternal` whenever the models satisfy their equations (`Models.Ok`). The per-`n`
files supply the models and their equations (`SigInst16`).
-/
import Harness.Shake.SigMath
import Harness.Shake.VfySpec

namespace Harness.Shake.SigMath

open Harness.Shake.Vfy16 (treeB leafB hdiv)
open Harness.Shake.VfySpec (forsAdrs treeB_lt leafB_lt ka_le)

/-- Algorithm 19 from its callees' equations: `r` is `PRF_msg`'s output, `dg` `H_msg`'s digest,
`fs` the FORS signature, `fo` the FORS public key and `hs` the hypertree signature. -/
theorem sign_eq_spec_of (p : Spec.Params) (hv : p.Valid) (msg sk addrnd : Bytes)
    (r dg fs fo hs : Bytes)
    (hr : Spec.PRFmsg p (Spec.block p sk 1) addrnd msg = r)
    (hdg : Spec.Hmsg p r (Spec.block p sk 2) (Spec.block p sk 3) msg = dg)
    (hfs : Spec.forsSign p (dg.take p.mdBytes) (Spec.block p sk 0) (Spec.block p sk 2)
      (forsAdrs (treeB p dg) (leafB p dg)) = fs)
    (hfo : Spec.forsPkFromSig p fs (dg.take p.mdBytes) (Spec.block p sk 2)
      (forsAdrs (treeB p dg) (leafB p dg)) = fo)
    (hht : Spec.htSign p fo (Spec.block p sk 0) (Spec.block p sk 2) (treeB p dg) (leafB p dg) = hs) :
    Spec.slhSignInternal p msg sk addrnd = r ++ fs ++ hs := by
  have htr := hv.tree_le
  have hhp := hv.hp_le
  have hT : Spec.digestTree p dg = treeB p dg := by
    simp only [Spec.digestTree, treeB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 htr)]
  have hL : Spec.digestLeaf p dg = leafB p dg := by
    simp only [Spec.digestLeaf, leafB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p.hp ≤ 64))]
  simp only [Spec.slhSignInternal, hr, hdg, hT, hL]
  rw [hfs, hfo, hht]

/-- The callees `slh_sign_internal` runs, as functions of pure data: `hmsg` is `h_msg`
(`R`, `PK.seed`, `PK.root`, message), `fnode` is `fors_node` (`PK.seed`, `SK.seed`, layer, tree,
key pair, height, index), `fpk` is `fors_pk_from_sig` (`PK.seed`, tree, key pair, signature,
indices) and `ht` the hypertree's callees under (`PK.seed`, `SK.seed`). -/
structure Models where
  hmsg : Bytes → Bytes → Bytes → Bytes → Bytes
  fnode : Bytes → Bytes → BitVec 32 → BitVec 64 → BitVec 32 → Nat → BitVec 32 → Bytes
  fpk : Bytes → BitVec 64 → BitVec 32 → Bytes → List Nat → Bytes
  ht : Bytes → Bytes → HtModel

/-- The callees' equations with `Spec`. -/
structure Models.Ok (p : Spec.Params) (M : Models) : Prop where
  hmsg_eq : ∀ r seed root msg, M.hmsg r seed root msg = Spec.Hmsg p r seed root msg
  fnode_eq : ∀ seed sk layer tree kp, FNodeOk p seed sk layer tree kp (M.fnode seed sk layer tree kp)
  fpk_eq : ∀ seed (tree : BitVec 64) (kp : BitVec 32) sig md,
    M.fpk seed tree kp sig (Spec.base2b md p.a p.k) =
      Spec.forsPkFromSig p sig md seed ⟨0, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩
  fpk_length : ∀ seed tree kp sig ds, (M.fpk seed tree kp sig ds).length = p.n
  ht_ok : ∀ seed sk, (M.ht seed sk).Ok p seed sk p.hp

/-- `R = PRF_msg(SK.prf, addrnd, M)`. -/
abbrev rG (p : Spec.Params) (msg sk addrnd : Bytes) : Bytes :=
  Spec.shake256 (Spec.block p sk 1 ++ addrnd ++ msg) p.n

/-- The digest `h_msg` returns. -/
abbrev digG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : Bytes :=
  M.hmsg (rG p msg sk addrnd) (Spec.block p sk 2) (Spec.block p sk 3) msg

/-- The FORS indices: `base_2b` of the message digest. -/
abbrev dsG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : List Nat :=
  Spec.base2b ((digG p M msg sk addrnd).take p.mdBytes) p.a p.k

/-- The tree and leaf indices. -/
abbrev tG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : Nat :=
  treeB p (digG p M msg sk addrnd)

abbrev lG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : Nat :=
  leafB p (digG p M msg sk addrnd)

/-- The FORS signature. -/
abbrev sigFG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : Bytes :=
  forsSigG p.n (Spec.block p sk 2) (Spec.block p sk 0) 0#32
    (BitVec.ofNat 64 (tG p M msg sk addrnd)) (BitVec.ofNat 32 (lG p M msg sk addrnd))
    (M.fnode (Spec.block p sk 2) (Spec.block p sk 0) 0#32
      (BitVec.ofNat 64 (tG p M msg sk addrnd)) (BitVec.ofNat 32 (lG p M msg sk addrnd)))
    p.a (dsG p M msg sk addrnd) p.k

/-- The FORS public key `fors_pk_from_sig` returns. -/
abbrev pkFG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : Bytes :=
  M.fpk (Spec.block p sk 2) (BitVec.ofNat 64 (tG p M msg sk addrnd))
    (BitVec.ofNat 32 (lG p M msg sk addrnd)) (sigFG p M msg sk addrnd) (dsG p M msg sk addrnd)

/-- The hypertree signature. -/
abbrev sigHG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : Bytes :=
  ((List.range p.d).foldl
    (htStepG p.n p.len (Spec.block p sk 2) (Spec.block p sk 0) p.hp
      (M.ht (Spec.block p sk 2) (Spec.block p sk 0)))
    ([], pkFG p M msg sk addrnd, tG p M msg sk addrnd, lG p M msg sk addrnd)).1

/-- The signature the binary assembles. -/
abbrev signG (p : Spec.Params) (M : Models) (msg sk addrnd : Bytes) : Bytes :=
  rG p msg sk addrnd ++ sigFG p M msg sk addrnd ++ sigHG p M msg sk addrnd

/-- The signature the binary assembles is FIPS 205's, on any valid SHAKE parameter set. -/
theorem signG_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hv : p.Valid)
    (M : Models) (hM : M.Ok p) (msg sk addrnd : Bytes) :
    Spec.slhSignInternal p msg sk addrnd = signG p M msg sk addrnd := by
  have hhp := hv.hp_le
  have hTlt := treeB_lt p hv (digG p M msg sk addrnd)
  have hLh : leafB p (digG p M msg sk addrnd) < 2 ^ p.hp := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hLlt := leafB_lt p hv (digG p M msg sk addrnd)
  have hadrs : forsAdrs (tG p M msg sk addrnd) (lG p M msg sk addrnd) =
      ⟨(0#32 : BitVec 32).toNat, (BitVec.ofNat 64 (tG p M msg sk addrnd)).toNat, Spec.FORS_TREE,
        (BitVec.ofNat 32 (lG p M msg sk addrnd)).toNat, 0, 0⟩ := by
    simp [Spec.Adrs.setTypeAndClear, Spec.Adrs.zero, Nat.mod_eq_of_lt hTlt, Nat.mod_eq_of_lt hLlt]
  have hF := forsSigG_eq_spec p hf (Spec.block p sk 2) (Spec.block p sk 0)
    ((digG p M msg sk addrnd).take p.mdBytes) 0#32
    (BitVec.ofNat 64 (tG p M msg sk addrnd)) (BitVec.ofNat 32 (lG p M msg sk addrnd)) _
    (hM.fnode_eq _ _ _ _ _) (dsG p M msg sk addrnd) rfl (Fpk16.b2bGo_length _ _ _ _ _ _)
    (fun x hx => Fpk16.b2bGo_lt _ _ _ _ _ _ x hx) (ka_le p hv)
  have hP := hM.fpk_eq (Spec.block p sk 2) (BitVec.ofNat 64 (tG p M msg sk addrnd))
    (BitVec.ofNat 32 (lG p M msg sk addrnd)) (sigFG p M msg sk addrnd)
    ((digG p M msg sk addrnd).take p.mdBytes)
  have hH := htG_eq_spec p hf hv (Spec.block p sk 2) (Spec.block p sk 0) _
    (hM.ht_ok (Spec.block p sk 2) (Spec.block p sk 0)) (pkFG p M msg sk addrnd)
    (hM.fpk_length _ _ _ _ _) (tG p M msg sk addrnd) (lG p M msg sk addrnd) hTlt hLh
  refine sign_eq_spec_of p hv msg sk addrnd _ (digG p M msg sk addrnd) _ (pkFG p M msg sk addrnd) _
    (by simp only [Spec.PRFmsg, hf]) (hM.hmsg_eq _ _ _ _).symm ?_ ?_ hH.symm
  · rw [hadrs, ← hF]
  · rw [hadrs]; exact hP.symm

end Harness.Shake.SigMath
