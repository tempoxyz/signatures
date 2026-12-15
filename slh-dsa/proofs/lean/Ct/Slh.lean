import Ct.Fors

/-!
# Constant time: `ht.rs`, `slh.rs`, `api.rs` (the relational lemmas)

(Adapted from the single-set tree's `lean/Ct/Slh.lean`: the generic functions take the hash length
`N`, the parameter set `p` and the keys as slices, so the lemmas relate runs with the same `N`,
`p` and the same key and buffer *lengths*.)

* Key generation (`slh_keygen_internal`, `api.keygen`) and `api.public_key`: no argument
  reaches the trace except through the (public) lengths of the buffers.
* The small helpers of signing (`digest_tree`, `digest_leaf`, `with_context`): only lengths.
* One layer of the hypertree signer (`ht_sign_loop.body`): given the message it signs (public:
  it is a root the verifier recomputes), the trace does not depend on the seeds.
* Verification: all inputs are public; `Rel.refl` (the same run twice).
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Slh

open slhdsa_leak

set_option maxHeartbeats 1000000 in
theorem slh_keygen_internal_with {F Seed : Type} {N : Usize}
    (inst : family.XmssNode F Seed N)
    (hseed : ∀ ps ps', Rel (inst.FamilyInst.seed_ctx ps) (inst.FamilyInst.seed_ctx ps') (fun _ _ => True))
    (hn : ∀ sk sk' i z s s' a, Rel (inst.xmss_node sk i z s a) (inst.xmss_node sk' i z s' a) (fun _ _ => True))
    (p : slhdsa.params.Params)
    (sk sk' prf prf' ps ps' : Array U8 N) (skb skb' pkb pkb' : Slice U8)
    (hs : skb.length = skb'.length) (hp : pkb.length = pkb'.length) :
    Rel (slh.slh_keygen_internal_with inst p sk prf ps skb pkb)
      (slh.slh_keygen_internal_with inst p sk' prf' ps' skb' pkb')
      (fun a b => a.1.length = b.1.length ∧ a.2.length = b.2.length) := by
  unfold slh.slh_keygen_internal_with
  ct_steps
  all_goals first
    | exact hseed _ _
    | exact hn _ _ _ _ _ _ _
    | ct_side

set_option maxHeartbeats 1000000 in
@[ct_rel] theorem slh_keygen_internal {N : Usize} (p : slhdsa.params.Params)
    (sk sk' prf prf' ps ps' : Array U8 N) (skb skb' pkb pkb' : Slice U8)
    (hs : skb.length = skb'.length) (hp : pkb.length = pkb'.length) :
    Rel (slh.slh_keygen_internal p sk prf ps skb pkb) (slh.slh_keygen_internal p sk' prf' ps' skb' pkb')
      (fun a b => a.1.length = b.1.length ∧ a.2.length = b.2.length) := by
  unfold slh.slh_keygen_internal
  exact slh_keygen_internal_with (family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN N)
    (fun ps ps' => by
      dsimp only [family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN,
        family.Sha2.Insts.SlhdsaFamilyFamilySeedN.seed_ctx]
      exact Ct.Hash.seed_ctx ps ps')
    (fun sk sk' i z s s' a => by
      dsimp only [family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN, family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN.xmss_node]
      exact Ct.Xmss.xmss_node sk sk' i z s s' a)
    p sk sk' prf prf' ps ps' skb skb' pkb pkb' hs hp

set_option maxHeartbeats 1000000 in
@[ct_rel] theorem keygen (N : Usize) {vsp : slhdsa.params.ValidSecurityParam (slhdsa.params.SecurityParam N)}
    (p : slhdsa.params.Params) (seeds seeds' sk sk' pk pk' : Slice U8)
    (h1 : seeds.length = seeds'.length) (h2 : sk.length = sk'.length) (h3 : pk.length = pk'.length) :
    Rel (api.keygen vsp p seeds sk pk) (api.keygen vsp p seeds' sk' pk')
      (fun a b => a.1.length = b.1.length ∧ a.2.length = b.2.length) := by
  unfold api.keygen
  ct_steps
  all_goals ct_side

set_option maxHeartbeats 1000000 in
@[ct_rel] theorem public_key (N : Usize) {vsp : slhdsa.params.ValidSecurityParam (slhdsa.params.SecurityParam N)}
    (sk sk' pk pk' : Slice U8) (h1 : sk.length = sk'.length)
    (h2 : pk.length = pk'.length) :
    Rel (api.public_key vsp sk pk) (api.public_key vsp sk' pk') (fun a b => a.length = b.length) := by
  unfold api.public_key
  ct_steps
  all_goals (ct_clean; ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem digest_tree (p : slhdsa.params.Params) (d d' : Slice U8) (h : d.length = d'.length) :
    Rel (slh.digest_tree p d) (slh.digest_tree p d') (fun _ _ => True) := by
  unfold slh.digest_tree
  ct_steps
  all_goals (ct_facts; simp_all)

/-- With `hp ≤ 32` (valid parameter sets have `hp ≤ 9`) the leaf index fits in `u32`, so the
`try_from` succeeds in both runs. -/
@[ct_rel] theorem digest_leaf (p : slhdsa.params.Params) (hhp : p.hp.val ≤ 32) (d d' : Slice U8)
    (h : d.length = d'.length) :
    Rel (slh.digest_leaf p d) (slh.digest_leaf p d') (fun _ _ => True) := by
  unfold slh.digest_leaf
  ct_steps
  all_goals first | (ct_facts; simp_all; done) | skip
  rename_i sh hsh m hsub _ _ hta htb
  simp only [Ct.Facts.erase_liftM, slhdsa_leak.lift, Ct.Leak.erase_pure, Result.ok.injEq] at hsh hsub
  have hs := U64.ShiftLeft_spec 1#u64 p.hp (by scalar_tac)
  rw [hsh, WP.spec_ok] at hs
  have hpow : 2 ^ p.hp.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hhp
  have hpos : 0 < 2 ^ p.hp.val := by positivity
  have hsh' : sh.val = 2 ^ p.hp.val := by
    rw [hs.1, show (1#u64).val = 1 from rfl, Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt; simp [U64.size, U64.numBits]; omega
  have hsub_s := U64.sub_spec (x := sh) (y := 1#u64) (by scalar_tac)
  rw [hsub, WP.spec_ok] at hsub_s
  have hm : m.val = 2 ^ p.hp.val - 1 := by rw [hsub_s.1, hsh']; simp
  have key : ∀ y : U64, (y &&& m).val ≤ UScalar.max .U32 := fun y => by
    rw [UScalar.val_and]
    have := Nat.and_le_right (n := y.val) (m := m.val)
    simp only [UScalar.max, UScalarTy.numBits]; omega
  simp only [core.convert.num.TryFromU32U64.try_from, core.num.tryFromUScalar, key,
    ite_true, Result.ok.injEq] at hta htb
  subst hta htb
  rfl

@[ct_rel] theorem with_context (m m' ctx ctx' : Slice U8) (hm : m.length = m'.length)
    (hc : ctx.length = ctx'.length) :
    Rel (slh.with_context m ctx) (slh.with_context m' ctx') (fun p q => p.length = q.length) := by
  unfold slh.with_context
  simp only [(Ct.Facts.slice_len_congr hc).symm]
  ct_steps
  all_goals (ct_facts; simp_all)

/-- One layer of `ht_sign`: the message signed (`root`) is public. -/
theorem ht_sign_loop_body {N : Usize} (p : slhdsa.params.Params) (sk sk' : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (sig sig' : alloc.vec.Vec U8) (root : Array U8 N)
    (tree : U64) (leaf j : U32) (h : sig.length = sig'.length) :
    Rel (ht.ht_sign_with_loop.body (family.Sha2.Insts.SlhdsaFamilyXmssOpsSeedN N) p sk seed sig root tree leaf j)
      (ht.ht_sign_with_loop.body (family.Sha2.Insts.SlhdsaFamilyXmssOpsSeedN N) p sk' seed' sig' root tree leaf j)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2.2 = q.2.2) (fun p q => p.length = q.length)) := by
  unfold ht.ht_sign_with_loop.body ht.next_message_with
  dsimp only [family.Sha2.Insts.SlhdsaFamilyXmssOpsSeedN, family.Sha2.Insts.SlhdsaFamilyXmssOpsSeedN.xmss_sign,
    family.Sha2.Insts.SlhdsaFamilyXmssOpsSeedN.xmss_pk_from_sig]
  ct_steps
  all_goals (ct_facts; simp_all)

/-! ## Verification: everything is public -/

@[ct_rel] theorem ht_verify {N : Usize} (p : slhdsa.params.Params) (m : Array U8 N) (sig : Slice U8)
    (seed : slhdsa.hash.Seed N) (t : U64) (l : U32) (r : Array U8 N) :
    Rel (ht.ht_verify p m sig seed t l r) (ht.ht_verify p m sig seed t l r)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem slh_verify_internal (N : Usize) (p : slhdsa.params.Params) (m sig pk : Slice U8) :
    Rel (slh.slh_verify_internal N p m sig pk) (slh.slh_verify_internal N p m sig pk)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem slh_verify (N : Usize) (p : slhdsa.params.Params) (m sig ctx pk : Slice U8) :
    Rel (slh.slh_verify N p m sig ctx pk) (slh.slh_verify N p m sig ctx pk)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem verify (N : Usize) {vsp : slhdsa.params.ValidSecurityParam (slhdsa.params.SecurityParam N)}
    (p : slhdsa.params.Params) (m sig ctx pk : Slice U8) :
    Rel (api.verify vsp p m sig ctx pk) (api.verify vsp p m sig ctx pk) (fun a b => a = b) :=
  (Rel.refl _).mono fun _ _ h => h.1

end Ct.Slh
