import Ct.ChainTop
import Ct.Util

/-!
# Constant time: `util.rs` and `wots.rs`

(Adapted from the single-set tree's `lean/Ct/Wots.lean` to the hash length `N` and the block arrays
sized `LEN_MAX = 67`, used through `blocks[0..len]`.)

The WOTS+ message (the value signed, hence its base-`w` digits, which decide the chain lengths)
is public; the secret seed, the seed state and the blocks are secret.
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Wots

open slhdsa_leak

/-! ## `util.rs` -/

theorem to_int_loop_body (x x' : Slice U8) (t t' : U64) (i : Usize)
    (h : x.length = x'.length) :
    Rel (util.to_int_loop.body x t i) (util.to_int_loop.body x' t' i)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold util.to_int_loop.body
  simp only [(Ct.Facts.slice_len_congr h).symm]
  ct_steps
  all_goals simp_all

@[ct_rel] theorem to_int_loop (x x' : Slice U8) (t t' : U64) (i : Usize)
    (h : x.length = x'.length) :
    Rel (util.to_int_loop x t i) (util.to_int_loop x' t' i) (fun _ _ => True) := by
  unfold util.to_int_loop
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨a, j⟩ ⟨a', j'⟩ (rfl : j = j')
  exact to_int_loop_body x x' a a' j h

@[ct_rel] theorem to_int (x x' : Slice U8) (h : x.length = x'.length) :
    Rel (util.to_int x) (util.to_int x') (fun _ _ => True) := by
  unfold util.to_int
  exact to_int_loop x x' _ _ _ h

theorem base_2b_loop0_loop0_body (x x' : Slice U8) (b : U32) (input : Usize) (bits : U32)
    (t t' : U32) (h : x.length = x'.length) :
    Rel (util.base_2b_loop0_loop0.body x b input bits t)
      (util.base_2b_loop0_loop0.body x' b input bits t')
      (CFRel (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1) (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1)) := by
  unfold util.base_2b_loop0_loop0.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem base_2b_loop0_loop0 (x x' : Slice U8) (b : U32) (input : Usize) (bits : U32)
    (t t' : U32) (h : x.length = x'.length) :
    Rel (util.base_2b_loop0_loop0 x b input bits t) (util.base_2b_loop0_loop0 x' b input bits t')
      (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1) := by
  unfold util.base_2b_loop0_loop0
  refine Rel.loop (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1) ?_ ⟨rfl, rfl⟩
  rintro ⟨a, c, d⟩ ⟨a', c', d'⟩ ⟨(rfl : a = a'), (rfl : c = c')⟩
  exact base_2b_loop0_loop0_body x x' b a c d d' h

theorem base_2b_loop0_body (x x' : Slice U8) (b : U32) (n : Usize) (mask : U32)
    (input : Usize) (bits : U32) (t t' : U32) (out out' : alloc.vec.Vec U32) (i : Usize)
    (h : x.length = x'.length) (ho : out.length = out'.length) :
    Rel (util.base_2b_loop0.body x b n mask input bits t out i)
      (util.base_2b_loop0.body x' b n mask input bits t' out' i)
      (CFRel (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.2.1.length = q.2.2.2.1.length ∧
          p.2.2.2.2 = q.2.2.2.2)
        (fun p q => p.length = q.length)) := by
  unfold util.base_2b_loop0.body
  ct_steps
  all_goals (ct_facts; simp_all)

@[ct_rel] theorem base_2b_loop0 (x x' : Slice U8) (b : U32) (n : Usize) (input : Usize)
    (bits : U32) (t t' : U32) (out out' : alloc.vec.Vec U32) (mask : U32) (i : Usize)
    (h : x.length = x'.length) (ho : out.length = out'.length) :
    Rel (util.base_2b_loop0 x b n input bits t out mask i)
      (util.base_2b_loop0 x' b n input bits t' out' mask i)
      (fun p q => p.length = q.length) := by
  unfold util.base_2b_loop0
  refine Rel.loop (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.2.1.length = q.2.2.2.1.length ∧
          p.2.2.2.2 = q.2.2.2.2) ?_ ⟨rfl, rfl, ho, rfl⟩
  rintro ⟨a, c, d, o, j⟩ ⟨a', c', d', o', j'⟩ ⟨(rfl : a = a'), (rfl : c = c'), hoo, (rfl : j = j')⟩
  exact base_2b_loop0_body x x' b n mask a c d d' o o' j h hoo

/-- `base_2b`: the trace depends on the length of the input only (the values decide the digits,
not the accesses). -/
@[ct_rel] theorem base_2b (x x' : Slice U8) (b : U32) (n : Usize) (h : x.length = x'.length) :
    Rel (util.base_2b x b n) (util.base_2b x' b n) (fun p q => p.length = q.length) := by
  unfold util.base_2b
  ct_steps
  all_goals (ct_facts; simp_all)

/-- `bytes_eq`: compares via `ctutils::CtEq`; only whether the lengths agree can leak. -/
@[ct_rel] theorem bytes_eq (x y x' y' : Slice U8) (hx : x.length = x'.length)
    (hy : y.length = y'.length) :
    Rel (util.bytes_eq x y) (util.bytes_eq x' y') (fun _ _ => True) := by
  unfold util.bytes_eq
  simp only [slhdsa_leak.Slice.Insts.CtutilsTraitsCt_eqCtEqSlice.ct_eq,
    slhdsa_leak.ctutils.choice.Choice.to_bool]
  refine Rel.bind_prim (by simp [hx, hy]) (fun _ _ _ _ => ?_)
  intro a t₁ b t₂ h1 h2; obtain ⟨_, rfl⟩ := Leak.prim_eq_ok.mp h1; obtain ⟨_, rfl⟩ := Leak.prim_eq_ok.mp h2; exact ⟨rfl, trivial⟩

/-! ## `wots.rs` -/

/-- The digits of a public message have identical traces (used by `wots_sign` and `wots_pk_from_sig`). -/
@[ct_rel] theorem wots_digits {N : Usize} (m : Array U8 N) :
    Rel (wots.wots_digits m) (wots.wots_digits m) (fun p q => p = q) :=
  (Rel.refl _).mono fun _ _ h => h.1

/-! The block arrays below are secret except for their heads (`Ct/Heads.lean`), which are
built from the public address and are the same in the two runs: the precondition of
`chain_blocks`. -/

theorem sk_blocks_loop0_body {N : Usize} (sk sk' : Array U8 N) (len : Usize)
    (a : slhdsa.address.Adrs) (b b' : Array (Array U8 64#usize) 67#usize) (i : Usize)
    (h : HeadsEq b.val b'.val) :
    Rel (wots.sk_blocks_loop0.body sk len a b i) (wots.sk_blocks_loop0.body sk' len a b' i)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) (fun p q => HeadsEq p.val q.val)) := by
  unfold wots.sk_blocks_loop0.body
  ct_steps_rel (fun p q => HeadsEq p.val q.val)
  all_goals first
    | assumption
    | (simp only [Aeneas.Std.Array.length_to_slice]; done)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | heads_getmut
    | ((try simp only [CFRel_cont_cont, CFRel_done_done, and_true]); heads_tac)
    | simp_all

@[ct_rel] theorem sk_blocks_loop0 {N : Usize} (sk sk' : Array U8 N) (len : Usize)
    (a : slhdsa.address.Adrs) (b b' : Array (Array U8 64#usize) 67#usize) (i : Usize)
    (h : HeadsEq b.val b'.val) :
    Rel (wots.sk_blocks_loop0 sk len a b i) (wots.sk_blocks_loop0 sk' len a b' i)
      (fun p q => HeadsEq p.val q.val) := by
  unfold wots.sk_blocks_loop0
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨x, j⟩ ⟨x', j'⟩ ⟨hx, (rfl : j = j')⟩
  exact sk_blocks_loop0_body sk sk' len a x x' j hx

theorem sk_blocks_loop1_body (len : Usize) (t : U8) (b b' : Array (Array U8 64#usize) 67#usize)
    (i : Usize) (h : HeadsEq b.val b'.val) :
    Rel (wots.sk_blocks_loop1.body len t b i) (wots.sk_blocks_loop1.body len t b' i)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) (fun p q => HeadsEq p.val q.val)) := by
  unfold wots.sk_blocks_loop1.body
  ct_steps_rel (fun p q => HeadsEq p.val q.val)
  all_goals first
    | assumption
    | (simp only [Aeneas.Std.Array.length_to_slice]; done)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | heads_getmut
    | ((try simp only [CFRel_cont_cont, CFRel_done_done, and_true]); heads_tac)
    | simp_all

@[ct_rel] theorem sk_blocks_loop1 (len : Usize) (t : U8) (b b' : Array (Array U8 64#usize) 67#usize)
    (i : Usize) (h : HeadsEq b.val b'.val) :
    Rel (wots.sk_blocks_loop1 len b t i) (wots.sk_blocks_loop1 len b' t i)
      (fun p q => HeadsEq p.val q.val) := by
  unfold wots.sk_blocks_loop1
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨x, j⟩ ⟨x', j'⟩ ⟨hx, (rfl : j = j')⟩
  exact sk_blocks_loop1_body len t x x' j hx

@[ct_rel] theorem sk_blocks {N : Usize} (sk sk' : Array U8 N) (seed seed' : slhdsa.hash.Seed N)
    (adrs : slhdsa.address.Adrs) :
    Rel (wots.sk_blocks sk seed adrs) (wots.sk_blocks sk' seed' adrs)
      (fun p q => HeadsEq p.val q.val) := by
  unfold wots.sk_blocks
  ct_steps_rel (fun p q => HeadsEq p.val q.val)
  all_goals first
    | assumption
    | heads_getmut
    | (ct_facts; simp_all; done)
    | heads_tac

/-- `wots_pkGen`: nothing secret (seed, `PK.seed` state) reaches the trace. -/
@[ct_rel] theorem wots_pk_gen {N : Usize} (sk sk' : Array U8 N) (seed seed' : slhdsa.hash.Seed N)
    (adrs : slhdsa.address.Adrs) :
    Rel (wots.wots_pk_gen sk seed adrs) (wots.wots_pk_gen sk' seed' adrs) (fun _ _ => True) := by
  unfold wots.wots_pk_gen
  ct_steps_rel (fun p q => HeadsEq p.2.val q.2.val)
  all_goals (try beta_reduce)
  all_goals first
    | assumption
    | heads_getmut
    | (ct_facts; simp_all; done)
    | (ct_facts_get; simp_all; done)

theorem wots_pk_from_sig_loop_body (N : Usize) (sig sig' : Slice U8) (a : slhdsa.address.Adrs)
    (len : Usize) (b b' : Array (Array U8 64#usize) 67#usize) (i : Usize)
    (h : sig.length = sig'.length) (hb : HeadsEq b.val b'.val) :
    Rel (wots.wots_pk_from_sig_loop.body N sig a len b i)
      (wots.wots_pk_from_sig_loop.body N sig' a len b' i)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) (fun p q => HeadsEq p.val q.val)) := by
  unfold wots.wots_pk_from_sig_loop.body
  ct_steps_rel (fun p q => HeadsEq p.val q.val)
  all_goals first
    | assumption
    | (simp only [Aeneas.Std.Array.length_to_slice]; done)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | heads_getmut
    | ((try simp only [CFRel_cont_cont, CFRel_done_done, and_true]); heads_tac)
    | simp_all

@[ct_rel] theorem wots_pk_from_sig_loop (N : Usize) (sig sig' : Slice U8) (a : slhdsa.address.Adrs)
    (len : Usize) (b b' : Array (Array U8 64#usize) 67#usize) (i : Usize)
    (h : sig.length = sig'.length) (hb : HeadsEq b.val b'.val) :
    Rel (wots.wots_pk_from_sig_loop N sig a len b i) (wots.wots_pk_from_sig_loop N sig' a len b' i)
      (fun p q => HeadsEq p.val q.val) := by
  unfold wots.wots_pk_from_sig_loop
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨hb, rfl⟩
  rintro ⟨x, j⟩ ⟨x', j'⟩ ⟨hx, (rfl : j = j')⟩
  exact wots_pk_from_sig_loop_body N sig sig' a len x x' j h hx

/-- `wots_pkFromSig`: the message (its digits start the chains) is public; the signature
values only matter through their length. -/
@[ct_rel] theorem wots_pk_from_sig {N : Usize} (sig sig' : Slice U8) (m : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs)
    (h : sig.length = sig'.length) :
    Rel (wots.wots_pk_from_sig sig m seed adrs) (wots.wots_pk_from_sig sig' m seed' adrs)
      (fun _ _ => True) := by
  unfold wots.wots_pk_from_sig
  ct_steps_rel (fun p q => HeadsEq p.2.val q.2.val)
  all_goals (try beta_reduce)
  all_goals first
    | assumption
    | heads_getmut
    | (ct_facts; simp_all; done)
    | (ct_facts_get; simp_all; done)
    | heads_tac

@[ct_rel] theorem slice_into_iter {T : Type _} (s s' : Slice T)
    (h : s.length = s'.length) :
    Rel (slhdsa_leak.SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s)
        (slhdsa_leak.SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s')
        (fun p q => p.slice.length = q.slice.length ∧ p.i = q.i) := by
  refine Rel.mono (Rel.prim rfl) ?_
  rintro a b ⟨ha, hb⟩
  simp only [Aeneas.Std.SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    Aeneas.Std.Result.ok.injEq] at ha hb
  subst ha; subst hb
  exact ⟨h, rfl⟩

theorem wots_sign_loop_body (N : Usize)
    (it it' : core.slice.iter.Iter (Array U8 64#usize))
    (sig sig' : alloc.vec.Vec U8)
    (hl : it.slice.length = it'.slice.length) (hi : it.i = it'.i) (h : sig.length = sig'.length) :
    Rel (wots.wots_sign_loop.body N it sig) (wots.wots_sign_loop.body N it' sig')
      (CFRel (fun p q => p.1.slice.length = q.1.slice.length ∧ p.1.i = q.1.i ∧ p.2.length = q.2.length)
        (fun p q => p.length = q.length)) := by
  unfold wots.wots_sign_loop.body
  refine Rel.bind_prim (by simp [hl, hi]) fun ⟨o, iter1⟩ ⟨o', iter1'⟩ hp hp' => ?_
  change Rel (Leak.matchOpt o _ _) (Leak.matchOpt o' _ _) _
  dsimp only [Aeneas.Std.core.slice.iter.IteratorSliceIter.next] at hp hp'
  have hlen : it.slice.len.val = it'.slice.len.val := by simpa [Slice.len, Slice.length] using hl
  by_cases hlt : it.i < it.slice.len.val
  · have hlt' : it'.i < it'.slice.len.val := by rw [← hi, ← hlen]; exact hlt
    simp only [hlt, hlt', _root_.dite_true, Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hp hp'
    rcases hp with ⟨rfl, rfl⟩; rcases hp' with ⟨rfl, rfl⟩
    apply Rel.matchOpt
    · rfl
    · intro h1; cases h1
    · intro a b ha hb
      simp only [Option.some.injEq] at ha hb; subst ha; subst hb
      ct_steps
      all_goals (ct_facts; ct_facts_get; simp_all)
  · have hlt' : ¬ it'.i < it'.slice.len.val := by rw [← hi, ← hlen]; exact hlt
    simp only [hlt, hlt', _root_.dite_false, Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hp hp'
    rcases hp with ⟨rfl, rfl⟩; rcases hp' with ⟨rfl, rfl⟩
    apply Rel.matchOpt
    · rfl
    · intro _ _; exact Rel.pure h
    · intro _ _ ha; cases ha

@[ct_rel] theorem wots_sign_loop (N : Usize)
    (it it' : core.slice.iter.Iter (Array U8 64#usize))
    (sig sig' : alloc.vec.Vec U8)
    (hl : it.slice.length = it'.slice.length) (hi : it.i = it'.i) (h : sig.length = sig'.length) :
    Rel (wots.wots_sign_loop N it sig) (wots.wots_sign_loop N it' sig')
      (fun p q => p.length = q.length) := by
  unfold wots.wots_sign_loop
  refine Rel.loop (fun p q => p.1.slice.length = q.1.slice.length ∧ p.1.i = q.1.i ∧ p.2.length = q.2.length) ?_ ⟨hl, hi, h⟩
  rintro ⟨it1, x⟩ ⟨it1', x'⟩ ⟨hl1, hi1, hx⟩
  exact wots_sign_loop_body N it1 it1' x x' hl1 hi1 hx

/-- `wots_sign`: the message is public (its digits are the chain lengths). -/
@[ct_rel] theorem wots_sign {N : Usize} (m : Array U8 N) (sk sk' : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) :
    Rel (wots.wots_sign m sk seed adrs) (wots.wots_sign m sk' seed' adrs)
      (fun p q => p.length = q.length) := by
  unfold wots.wots_sign
  ct_steps
  all_goals first | (ct_facts; ct_facts_get; simp_all; done) | heads_tac

end Ct.Wots
