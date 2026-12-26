import Ct.Wots

/-!
# Constant time: `xmss.rs` (parametric `*_with` + SHA-2 wrappers)
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Xmss

open slhdsa_leak

theorem xmss_node_with {F Seed : Type} {N : Usize}
    (inst : family.Family F Seed N)
    (hw : ∀ sk sk' s s' a, Rel (inst.wots_pk_gen sk s a) (inst.wots_pk_gen sk' s' a) (fun _ _ => True))
    (hp : ∀ s s' a l l' r r', Rel (inst.thash_pair s a l r) (inst.thash_pair s' a l' r') (fun _ _ => True))
    (sk sk' : Array U8 N) (i z : U32) (seed seed' : Seed) (adrs : slhdsa.address.Adrs) :
    Rel (xmss.xmss_node_with inst sk i z seed adrs)
      (xmss.xmss_node_with inst sk' i z seed' adrs) (fun _ _ => True) := by
  induction hz : z.val using Nat.strong_induction_on generalizing i z with
  | _ n ih =>
    rw [xmss.xmss_node_with, xmss.xmss_node_with]
    ct_steps
    all_goals first
      | exact hw _ _ _ _ _
      | exact hp _ _ _ _ _ _ _
      | (simp only [Ct.Facts.erase_liftM] at *
         ct_facts
         refine ih _ ?_ _ _ rfl
         simp_all; omega)
      | (ct_facts; simp_all)

@[ct_rel] theorem xmss_node {N : Usize} (sk sk' : Array U8 N) (i z : U32)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) :
    Rel (xmss.xmss_node sk i z seed adrs) (xmss.xmss_node sk' i z seed' adrs) (fun _ _ => True) := by
  unfold xmss.xmss_node
  exact xmss_node_with (family.Sha2.Insts.SlhdsaFamilyFamilySeedN N)
    (fun sk sk' s s' a => by
      dsimp only [family.Sha2.Insts.SlhdsaFamilyFamilySeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.wots_pk_gen]
      exact Ct.Wots.wots_pk_gen sk sk' s s' a)
    (fun s s' a l l' r r' => by
      dsimp only [family.Sha2.Insts.SlhdsaFamilyFamilySeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.thash_pair]
      exact Ct.Hash.thash_pair s s' a l l' r r')
    sk sk' i z seed seed' adrs

theorem climb_with_loop_body {F Seed : Type} {N : Usize}
    (inst : family.Family F Seed N)
    (hp : ∀ s s' a l l' r r', Rel (inst.thash_pair s a l r) (inst.thash_pair s' a l' r') (fun _ _ => True))
    (auth auth' : Slice U8) (first : Usize) (height : U32)
    (seed seed' : Seed) (adrs : slhdsa.address.Adrs) (node node' : Array U8 N)
    (index k : U32) (h : auth.length = auth'.length) :
    Rel (xmss.climb_with_loop.body inst auth first height seed adrs node index k)
      (xmss.climb_with_loop.body inst auth' first height seed' adrs node' index k)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold xmss.climb_with_loop.body
  ct_steps
  all_goals first | exact hp _ _ _ _ _ _ _ | simp_all

theorem climb_with_loop {F Seed : Type} {N : Usize}
    (inst : family.Family F Seed N)
    (hp : ∀ s s' a l l' r r', Rel (inst.thash_pair s a l r) (inst.thash_pair s' a l' r') (fun _ _ => True))
    (auth auth' : Slice U8) (first : Usize) (height : U32)
    (seed seed' : Seed) (adrs : slhdsa.address.Adrs) (node node' : Array U8 N)
    (index k : U32) (h : auth.length = auth'.length) :
    Rel (xmss.climb_with_loop inst auth first height seed adrs node index k)
      (xmss.climb_with_loop inst auth' first height seed' adrs node' index k) (fun _ _ => True) := by
  unfold xmss.climb_with_loop
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨x, j, l⟩ ⟨x', j', l'⟩ hj
  obtain ⟨rfl, rfl⟩ : j = j' ∧ l = l' := by simpa using hj
  exact climb_with_loop_body inst hp auth auth' first height seed seed' adrs x x' j l h

theorem climb_with {F Seed : Type} {N : Usize}
    (inst : family.Family F Seed N)
    (hp : ∀ s s' a l l' r r', Rel (inst.thash_pair s a l r) (inst.thash_pair s' a l' r') (fun _ _ => True))
    (node node' : Array U8 N) (idx : U32) (auth auth' : Slice U8)
    (first : Usize) (height : U32) (seed seed' : Seed) (adrs : slhdsa.address.Adrs)
    (h : auth.length = auth'.length) :
    Rel (xmss.climb_with inst node idx auth first height seed adrs)
      (xmss.climb_with inst node' idx auth' first height seed' adrs) (fun _ _ => True) := by
  unfold xmss.climb_with
  exact climb_with_loop inst hp auth auth' first height seed seed' adrs node node' idx _ h

@[ct_rel] theorem climb {N : Usize} (node node' : Array U8 N) (idx : U32) (auth auth' : Slice U8)
    (first : Usize) (height : U32) (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs)
    (h : auth.length = auth'.length) :
    Rel (xmss.climb node idx auth first height seed adrs)
      (xmss.climb node' idx auth' first height seed' adrs) (fun _ _ => True) := by
  unfold xmss.climb
  exact climb_with (family.Sha2.Insts.SlhdsaFamilyFamilySeedN N)
    (fun s s' a l l' r r' => by
      dsimp only [family.Sha2.Insts.SlhdsaFamilyFamilySeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.thash_pair]
      exact Ct.Hash.thash_pair s s' a l l' r r')
    node node' idx auth auth' first height seed seed' adrs h

theorem xmss_sign_with_loop_body {F Seed : Type} {N : Usize}
    (inst : family.XmssNode F Seed N)
    (hn : ∀ sk sk' i z s s' a, Rel (inst.xmss_node sk i z s a) (inst.xmss_node sk' i z s' a) (fun _ _ => True))
    (p : slhdsa.params.Params) (sk sk' : Array U8 N) (idx : U32)
    (seed seed' : Seed) (adrs : slhdsa.address.Adrs)
    (sig sig' : alloc.vec.Vec U8) (j : U32) (h : sig.length = sig'.length) :
    Rel (xmss.xmss_sign_with_loop.body inst p sk idx seed adrs sig j)
      (xmss.xmss_sign_with_loop.body inst p sk' idx seed' adrs sig' j)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) (fun p q => p.length = q.length)) := by
  unfold xmss.xmss_sign_with_loop.body
  ct_steps
  all_goals first | exact hn _ _ _ _ _ _ _ | (ct_facts; simp_all)

theorem xmss_sign_with_loop {F Seed : Type} {N : Usize}
    (inst : family.XmssNode F Seed N)
    (hn : ∀ sk sk' i z s s' a, Rel (inst.xmss_node sk i z s a) (inst.xmss_node sk' i z s' a) (fun _ _ => True))
    (p : slhdsa.params.Params) (sk sk' : Array U8 N) (idx : U32)
    (seed seed' : Seed) (adrs : slhdsa.address.Adrs)
    (sig sig' : alloc.vec.Vec U8) (j : U32) (h : sig.length = sig'.length) :
    Rel (xmss.xmss_sign_with_loop inst p sk idx seed adrs sig j)
      (xmss.xmss_sign_with_loop inst p sk' idx seed' adrs sig' j)
      (fun p q => p.length = q.length) := by
  unfold xmss.xmss_sign_with_loop
  refine Rel.loop (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨x, k⟩ ⟨x', k'⟩ ⟨hx, (rfl : k = k')⟩
  exact xmss_sign_with_loop_body inst hn p sk sk' idx seed seed' adrs x x' k hx

theorem xmss_sign_with {F Seed : Type} {N : Usize}
    (inst : family.XmssNode F Seed N)
    (hw : ∀ m sk sk' s s' a, Rel (inst.FamilyInst.wots_sign m sk s a) (inst.FamilyInst.wots_sign m sk' s' a) (fun p q => p.length = q.length))
    (hn : ∀ sk sk' i z s s' a, Rel (inst.xmss_node sk i z s a) (inst.xmss_node sk' i z s' a) (fun _ _ => True))
    (p : slhdsa.params.Params) (m : Array U8 N) (sk sk' : Array U8 N) (idx : U32)
    (seed seed' : Seed) (adrs : slhdsa.address.Adrs) :
    Rel (xmss.xmss_sign_with inst p m sk idx seed adrs)
      (xmss.xmss_sign_with inst p m sk' idx seed' adrs)
      (fun p q => p.length = q.length) := by
  unfold xmss.xmss_sign_with
  ct_step; ct_step
  refine Rel.bind (hw _ _ _ _ _ _) (fun sig sig' hsig => ?_)
  exact xmss_sign_with_loop inst hn p sk sk' idx seed seed' adrs sig sig' 0#u32 hsig

@[ct_rel] theorem xmss_sign {N : Usize} (p : slhdsa.params.Params) (m : Array U8 N)
    (sk sk' : Array U8 N) (idx : U32)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) :
    Rel (xmss.xmss_sign p m sk idx seed adrs) (xmss.xmss_sign p m sk' idx seed' adrs)
      (fun p q => p.length = q.length) := by
  unfold xmss.xmss_sign
  exact xmss_sign_with (family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN N)
    (fun m sk sk' s s' a => by
      dsimp only [family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN,
        family.Sha2.Insts.SlhdsaFamilyFamilySeedN.wots_sign]
      exact Ct.Wots.wots_sign m sk sk' s s' a)
    (fun sk sk' i z s s' a => by
      dsimp only [family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN, family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN.xmss_node]
      exact xmss_node sk sk' i z s s' a)
    p m sk sk' idx seed seed' adrs


@[ct_rel] theorem xmss_pk_from_sig {N : Usize} (p : slhdsa.params.Params) (idx : U32)
    (sig sig' : Slice U8) (m : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) (h : sig.length = sig'.length) :
    Rel (xmss.xmss_pk_from_sig p idx sig m seed adrs) (xmss.xmss_pk_from_sig p idx sig' m seed' adrs)
      (fun _ _ => True) := by
  unfold xmss.xmss_pk_from_sig xmss.xmss_pk_from_sig_with
  dsimp only [family.Sha2.Insts.SlhdsaFamilyFamilySeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.wots_pk_from_sig,
    family.Sha2.Insts.SlhdsaFamilyFamilySeedN.thash_pair]
  ct_steps
  all_goals first
    | exact climb_with (family.Sha2.Insts.SlhdsaFamilyFamilySeedN N)
        (fun s s' a l l' r r' => by
          dsimp only [family.Sha2.Insts.SlhdsaFamilyFamilySeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.thash_pair]
          exact Ct.Hash.thash_pair s s' a l l' r r')
        _ _ _ _ _ _ _ _ _ _ h
    | (ct_facts; ct_facts_get; simp_all)

end Ct.Xmss
