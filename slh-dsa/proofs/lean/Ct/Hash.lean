import Ct.Sha512
import Ct.Heads
import Ct.Util

/-!
# Constant time: the `hash.rs` layer (and `xmss::hash2`)

Every function of `hash.rs`: the trace depends only on the public arguments (the hash length
`N`, the parameter set, addresses, chain bounds) and on the lengths of the others. Secret
arguments (seeds, SHA-256 and SHA-512 states, blocks, messages of a given length) appear as
separate variables on the two sides. The branches on `N = 16` (SHA-256 or SHA-512) have the
same outcome in both runs: `N` is shared.

As in the single-set tree, the blocks of `chain_blocks` are related by `HeadsEq` (same first 16
bytes); the portable kernel does not need it, but the statement is kept the same as the single-set
tree's (whose hardware kernel does). `hash::chain_blocks` itself is in `Ct/ChainTop.lean`, the
one file of this layer that depends on the build (`../lean-hw/Ct/ChainTop.lean` for
`hw-sha2`); this file is shared by both builds.
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Hash

open slhdsa_leak Ct.Util

@[ct_rel] theorem trunc (N : Usize) (st st' : Array U32 8#usize) :
    Rel (hash.trunc N st) (hash.trunc N st') (fun _ _ => True) := by
  unfold hash.trunc
  ct_steps

@[ct_rel] theorem trunc512 (N : Usize) (st st' : Array U64 8#usize) :
    Rel (hash.trunc512 N st) (hash.trunc512 N st') (fun _ _ => True) := by
  unfold hash.trunc512
  ct_steps

/-- Writing back through `to_slice_mut` after a `copy_at` at a position `≥ 16`. -/
theorem head_from_copy {b : Block} {s : Slice U8} {lo : Nat} {src : List U8} (hlo : 16 ≤ lo)
    (hs : s.val = b.val ∨ s.val = b.val.setSlice! lo src) :
    head (Array.from_slice b s) = head b := by
  unfold head
  rw [Heads.from_slice_val]
  split
  · rcases hs with hs | hs <;> rw [hs]
    exact Heads.head_setSlice _ hlo
  · rfl

/-- Writing back through `to_slice_mut` after a `set_byte` at a position `≥ 16`. -/
theorem head_from_set {b : Block} {s : Slice U8} {i : Nat} {v : U8} (hi : 16 ≤ i)
    (hs : s.val = b.val ∨ s.val = b.val.set i v) :
    head (Array.from_slice b s) = head b := by
  unfold head
  rw [Heads.from_slice_val]
  split
  · rcases hs with hs | hs <;> rw [hs]
    exact Heads.head_set _ hi
  · rfl

theorem le_add_ok {a b c : Usize} (h : a + b = Result.ok c) : b.val ≤ c.val := by
  by_cases hle : a.val + b.val ≤ Usize.max
  · have hsp := Usize.add_spec (x := a) (y := b) hle
    rw [h, WP.spec_ok] at hsp; scalar_tac
  · simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt] at h; split at h <;> simp_all; rcases ‹∃ _, _› with ⟨_, rfl⟩; simp [Add.add]


theorem head_from_range_copy {b : Block} {s4 s5 : Slice U8} {lo hi : Usize}
    {o : Option (Slice U8)} {back : Option (Slice U8) → Slice U8}
    {eb : Slice U8 → Option (Slice U8)} {msg : Str}
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexRangeUsizeSlice U8) b.to_slice ⟨lo, hi⟩ = Result.ok (o, back))
    (he : Std.core.option.Option.expect_mut o msg = Result.ok (s4, eb))
    (hlo : 16 ≤ lo.val) :
    head (Array.from_slice b (back (eb s5))) = head b := by
  obtain ⟨rfl, rfl⟩ := (Util.expect_mut_ok _ _ _).mp he
  exact head_from_copy hlo (by simpa [Array.val_to_slice] using Util.range_back_some hp s5)

theorem head_from_usize_set {b : Block} {i : Usize} {v x : U8}
    {o : Option U8} {back : Option U8 → Slice U8} {eb : U8 → Option U8} {msg : Str}
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice U8) b.to_slice i = Result.ok (o, back))
    (he : Std.core.option.Option.expect_mut o msg = Result.ok (x, eb))
    (hi : 16 ≤ i.val) :
    head (Array.from_slice b (back (eb v))) = head b := by
  obtain ⟨rfl, rfl⟩ := (Util.expect_mut_ok _ _ _).mp he
  exact head_from_set hi (.inr (by simpa [Array.val_to_slice] using (Heads.slice_get_mut_usize_ok hp).2.2 v))

theorem le_add_ok_comm {a b c : Usize} (h : a + b = Result.ok c) : a.val ≤ c.val := by
  by_cases hle : a.val + b.val ≤ Usize.max
  · have hsp := Usize.add_spec (x := a) (y := b) hle
    rw [h, WP.spec_ok] at hsp; scalar_tac
  · simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt] at h; split at h <;> simp_all; rcases ‹∃ _, _› with ⟨_, rfl⟩; simp [Add.add]

macro "peel_ge16" : tactic => `(tactic| first
  | scalar_tac
  | (apply le_trans (by scalar_tac : 16 ≤ (22#usize).val); first | exact le_add_ok (by assumption) | exact le_add_ok_comm (by assumption)))

theorem head_update {b c : Block} {i : Usize} {x : U8} (h : Std.Array.update b i x = Result.ok c)
    (hi : 16 ≤ i.val) : head c = head b := by
  unfold head
  rw [Heads.array_update_ok h]
  exact Heads.head_set _ hi

theorem head_eq_of_update_l {b c d : Block} {i : Usize} {x : U8}
    (h : Std.Array.update b i x = Result.ok c) (hi : 16 ≤ i.val) (hr : head b = head d) :
    head c = head d := by rw [head_update h hi, hr]

theorem head_eq_of_usize_set_l {b d : Block} {i : Usize} {v x : U8}
    {o : Option U8} {back : Option U8 → Slice U8} {eb : U8 → Option U8} {msg : Str}
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice U8) b.to_slice i = Result.ok (o, back))
    (he : Std.core.option.Option.expect_mut o msg = Result.ok (x, eb))
    (hi : 16 ≤ i.val) (hr : head b = head d) :
    head (Array.from_slice b (back (eb v))) = head d := by rw [head_from_usize_set hp he hi, hr]

theorem head_eq_of_range_copy_l {b d : Block} {s4 s5 : Slice U8} {lo hi : Usize}
    {o : Option (Slice U8)} {back : Option (Slice U8) → Slice U8}
    {eb : Slice U8 → Option (Slice U8)} {msg : Str}
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexRangeUsizeSlice U8) b.to_slice ⟨lo, hi⟩ = Result.ok (o, back))
    (he : Std.core.option.Option.expect_mut o msg = Result.ok (s4, eb))
    (hlo : 16 ≤ lo.val) (hr : head b = head d) :
    head (Array.from_slice b (back (eb s5))) = head d := by rw [head_from_range_copy hp he hlo, hr]

macro "peel_one" : tactic => `(tactic| first
  | (apply head_eq_of_update_l; assumption; scalar_tac)
  | (apply head_eq_of_usize_set_l; assumption; assumption; peel_ge16)
  | (apply head_eq_of_range_copy_l; assumption; assumption; peel_ge16))

macro "peel_head" : tactic => `(tactic| (
  apply Ct.HeadEq.mk
  ct_facts
  simp only [slhdsa_leak.lift, slhdsa_leak.core.slice.Slice.get_mut, slhdsa_leak.core.option.Option.expect_mut,
    slhdsa_leak.core.slice.Slice.copy_from_slice, Ct.Leak.erase_pure, Ct.Leak.erase_prim, Ct.Facts.erase_liftM,
    Array.to_slice_mut, Result.ok.injEq, Prod.mk.injEq] at *
  repeat (cases ‹_ ∧ _›)
  all_goals try (subst_vars)
  repeat peel_one
  apply Eq.symm
  repeat peel_one
  try first | rfl | exact Ct.HeadEq.eq ‹_› | exact (Ct.HeadEq.eq ‹_›).symm | assumption | (apply Eq.symm; assumption)))

/-- The address is public; the message is secret (only its length matters). The two blocks
have the same head (the first 16 bytes of the compressed address). -/
@[ct_rel] theorem short_block (adrs : slhdsa.address.Adrs) (m m' : Slice U8)
    (h : m.length = m'.length) :
    Rel (hash.short_block adrs m) (hash.short_block adrs m') (fun b b' => HeadEq b b') := by
  unfold hash.short_block
  rw [(Ct.Facts.slice_len_congr h).symm]
  ct_steps
  all_goals first | (ct_facts; ct_facts_get; simp_all; done) | skip
  peel_head

/-- The seed (midstate) may be secret too. -/
@[ct_rel] theorem thash_short {N : Usize} (seed seed' : slhdsa.hash.Seed N)
    (adrs : slhdsa.address.Adrs) (m m' : Slice U8) (h : m.length = m'.length) :
    Rel (hash.thash_short seed adrs m) (hash.thash_short seed' adrs m') (fun _ _ => True) := by
  unfold hash.thash_short
  ct_steps

/-- `blocks[i]` of two block slices with the same heads: blocks with the same head. -/
theorem chain_blocks_portable_loop0_loop0_body (N : Usize) (state state' : Array U32 8#usize)
    (stop : U32) (blk blk' : Block) (t : U32) (h : HeadEq blk blk') :
    Rel (hash.chain_blocks_portable_loop0_loop0.body N state stop blk t)
      (hash.chain_blocks_portable_loop0_loop0.body N state' stop blk' t)
      (CFRel (fun p q => HeadEq p.1 q.1 ∧ p.2 = q.2) (fun p q => HeadEq p q)) := by
  unfold hash.chain_blocks_portable_loop0_loop0.body
  ct_steps
  all_goals first | (ct_facts; ct_facts_get; simp_all; done) | skip
  simp only [CFRel_cont_cont, and_true]
  peel_head

@[ct_rel] theorem chain_blocks_portable_loop0_loop0 (N : Usize) (state state' : Array U32 8#usize)
    (blk blk' : Block) (t stop : U32) (h : HeadEq blk blk') :
    Rel (hash.chain_blocks_portable_loop0_loop0 N state blk t stop)
      (hash.chain_blocks_portable_loop0_loop0 N state' blk' t stop)
      (fun p q => HeadEq p q) := by
  unfold hash.chain_blocks_portable_loop0_loop0
  refine Rel.loop (fun p q => HeadEq p.1 q.1 ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨b, t1⟩ ⟨b', t1'⟩ ⟨hb, (rfl : t1 = t1')⟩
  exact chain_blocks_portable_loop0_loop0_body N state state' stop b b' t1 hb

theorem chain_blocks_portable_loop0_body (N : Usize) (state state' : Array U32 8#usize)
    (start e : Slice U32) (blocks blocks' : Slice (Array U8 64#usize)) (i : Usize)
    (h : HeadsEq blocks.val blocks'.val) :
    Rel (hash.chain_blocks_portable_loop0.body N state start e blocks i)
      (hash.chain_blocks_portable_loop0.body N state' start e blocks' i)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)
        (fun p q => HeadsEq p.val q.val)) := by
  have hl := Heads.slice_length_eq h
  unfold hash.chain_blocks_portable_loop0.body
  simp only [(Ct.Facts.slice_len_congr hl).symm]
  refine Rel.cond rfl (fun _ _ => ?_) (fun _ _ => Rel.pure h)
  refine Rel.bind_prim (by simp [hl]) (fun o o' ho ho' => ?_)
  have hexp : Rel (slhdsa_leak.core.option.Option.expect o (toStr "i < blocks.len()"))
      (slhdsa_leak.core.option.Option.expect o' (toStr "i < blocks.len()"))
      (fun b b' => HeadEq b b') := by
    simp only [Std.core.slice.Slice.get, Std.core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      Result.ok.injEq] at ho ho'
    subst ho ho'
    refine (Rel.prim (by simp [Util.getElem?_isSome_congr _ _ _ hl])).mono ?_
    intro b b' ⟨hb, hb'⟩
    simp only [Util.expect_ok] at hb hb'
    exact Heads.headEq_of_getElem?_eq_some h hb hb'
  refine Rel.bind hexp (fun b b' hb => ?_)
  repeat' (first
    | (with_reducible refine Rel.bind (m := Ct.Leak.matchOpt _ _ _) (R := fun (x y : Slice Block) => HeadsEq x.val y.val) ?_ (fun _ _ _ => ?_))
    | ct_step)
  all_goals first | (ct_facts; simp_all; done) | skip
  ct_facts_get
  have hp := ‹Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice Block) blocks i = Result.ok _›
  have hp' := ‹Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice Block) blocks' i = Result.ok _›
  simp_all [(Heads.slice_get_mut_usize_ok hp).2.2, (Heads.slice_get_mut_usize_ok hp').2.2]
  exact Heads.set _ h ‹HeadEq _ _›

@[ct_rel] theorem chain_blocks_portable_loop0 (N : Usize) (state state' : Array U32 8#usize)
    (blocks blocks' : Slice (Array U8 64#usize)) (start e : Slice U32) (i : Usize)
    (h : HeadsEq blocks.val blocks'.val) :
    Rel (hash.chain_blocks_portable_loop0 N state blocks start e i)
      (hash.chain_blocks_portable_loop0 N state' blocks' start e i)
      (fun p q => HeadsEq p.val q.val) := by
  unfold hash.chain_blocks_portable_loop0
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨b, i1⟩ ⟨b', i1'⟩ ⟨hb, (rfl : i1 = i1')⟩
  exact chain_blocks_portable_loop0_body N state state' start e b b' i1 hb

/-- `chain_blocks_portable`: the state and the blocks are secret, except for the blocks'
heads; the chain bounds are public. -/
@[ct_rel] theorem chain_blocks_portable (N : Usize) (state state' : Array U32 8#usize)
    (blocks blocks' : Slice (Array U8 64#usize)) (start e : Slice U32)
    (h : HeadsEq blocks.val blocks'.val) :
    Rel (hash.chain_blocks_portable N state blocks start e)
      (hash.chain_blocks_portable N state' blocks' start e)
      (fun p q => HeadsEq p.val q.val) := by
  have hl := Heads.slice_length_eq h
  unfold hash.chain_blocks_portable
  simp only [(Ct.Facts.slice_len_congr hl).symm]
  ct_steps

@[ct_rel] theorem value (N : Usize) (b b' : Array U8 64#usize) :
    Rel (hash.value N b) (hash.value N b') (fun _ _ => True) := by
  unfold hash.value
  ct_steps

theorem thash_values_loop0_body (N : Usize) (blocks blocks' : Slice (Array U8 64#usize))
    (buf buf' : Array U8 640#usize) (i : Usize) (h : blocks.length = blocks'.length) :
    Rel (hash.thash_values_loop0.body N blocks buf i) (hash.thash_values_loop0.body N blocks' buf' i)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold hash.thash_values_loop0.body
  simp only [(Ct.Facts.slice_len_congr h).symm]
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem thash_values_loop0 (N : Usize) (blocks blocks' : Slice (Array U8 64#usize))
    (buf buf' : Array U8 640#usize) (i : Usize) (h : blocks.length = blocks'.length) :
    Rel (hash.thash_values_loop0 N blocks buf i) (hash.thash_values_loop0 N blocks' buf' i)
      (fun _ _ => True) := by
  unfold hash.thash_values_loop0
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨b, i1⟩ ⟨b', i1'⟩ (rfl : i1 = i1')
  exact thash_values_loop0_body N blocks blocks' b b' i1 h

theorem thash_values_loop1_body (buf buf' : Array U8 640#usize) (total : Usize)
    (st st' : Array U32 8#usize) (off : Usize) :
    Rel (hash.thash_values_loop1.body buf total st off)
      (hash.thash_values_loop1.body buf' total st' off)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold hash.thash_values_loop1.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem thash_values_loop1 (buf buf' : Array U8 640#usize) (total : Usize)
    (st st' : Array U32 8#usize) (off : Usize) :
    Rel (hash.thash_values_loop1 buf total st off) (hash.thash_values_loop1 buf' total st' off)
      (fun _ _ => True) := by
  unfold hash.thash_values_loop1
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨s, o⟩ ⟨s', o'⟩ (rfl : o = o')
  exact thash_values_loop1_body buf buf' total s s' o

theorem thash_values_loop2_body (N : Usize) (blocks blocks' : Slice (Array U8 64#usize))
    (buf buf' : Array U8 2304#usize) (i : Usize) (h : blocks.length = blocks'.length) :
    Rel (hash.thash_values_loop2.body N blocks buf i) (hash.thash_values_loop2.body N blocks' buf' i)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold hash.thash_values_loop2.body
  simp only [(Ct.Facts.slice_len_congr h).symm]
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem thash_values_loop2 (N : Usize) (blocks blocks' : Slice (Array U8 64#usize))
    (buf buf' : Array U8 2304#usize) (i : Usize) (h : blocks.length = blocks'.length) :
    Rel (hash.thash_values_loop2 N blocks buf i) (hash.thash_values_loop2 N blocks' buf' i)
      (fun _ _ => True) := by
  unfold hash.thash_values_loop2
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨b, i1⟩ ⟨b', i1'⟩ (rfl : i1 = i1')
  exact thash_values_loop2_body N blocks blocks' b b' i1 h

theorem thash_values_loop3_body (buf buf' : Array U8 2304#usize) (total : Usize)
    (st st' : Array U64 8#usize) (off : Usize) :
    Rel (hash.thash_values_loop3.body buf total st off)
      (hash.thash_values_loop3.body buf' total st' off)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold hash.thash_values_loop3.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem thash_values_loop3 (buf buf' : Array U8 2304#usize) (total : Usize)
    (st st' : Array U64 8#usize) (off : Usize) :
    Rel (hash.thash_values_loop3 buf total st off) (hash.thash_values_loop3 buf' total st' off)
      (fun _ _ => True) := by
  unfold hash.thash_values_loop3
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨s, o⟩ ⟨s', o'⟩ (rfl : o = o')
  exact thash_values_loop3_body buf buf' total s s' o

@[ct_rel] theorem thash_values {N : Usize} (seed seed' : slhdsa.hash.Seed N)
    (adrs : slhdsa.address.Adrs) (blocks blocks' : Slice (Array U8 64#usize))
    (h : blocks.length = blocks'.length) :
    Rel (hash.thash_values seed adrs blocks) (hash.thash_values seed' adrs blocks')
      (fun _ _ => True) := by
  unfold hash.thash_values
  simp only [(Ct.Facts.slice_len_congr h).symm]
  ct_steps

@[ct_rel] theorem thash {N : Usize} (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs)
    (m m' : Slice U8) (h : m.length = m'.length) :
    Rel (hash.thash seed adrs m) (hash.thash seed' adrs m') (fun _ _ => True) := by
  unfold hash.thash
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem pair_block {N : Usize} (adrs : slhdsa.address.Adrs) (l l' r r' : Array U8 N) :
    Rel (hash.pair_block adrs l r) (hash.pair_block adrs l' r') (fun b b' => HeadEq b b') := by
  unfold hash.pair_block
  ct_steps
  all_goals first | (ct_facts; ct_facts_get; simp_all; done) | skip
  peel_head

@[ct_rel] theorem thash_pair {N : Usize} (seed seed' : slhdsa.hash.Seed N)
    (adrs : slhdsa.address.Adrs) (l l' r r' : Array U8 N) :
    Rel (hash.thash_pair seed adrs l r) (hash.thash_pair seed' adrs l' r') (fun _ _ => True) := by
  unfold hash.thash_pair
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem hash2 {N : Usize} (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs)
    (l l' r r' : Array U8 N) :
    Rel (xmss.hash2 seed adrs l r) (xmss.hash2 seed' adrs l' r') (fun _ _ => True) := by
  unfold xmss.hash2
  ct_steps

/-- `seed_ctx`: even `PK.seed` only enters through its (fixed) length. -/
@[ct_rel] theorem seed_ctx {N : Usize} (p p' : Array U8 N) :
    Rel (hash.seed_ctx p) (hash.seed_ctx p') (fun _ _ => True) := by
  unfold hash.seed_ctx
  ct_steps

theorem mgf1_sha256_loop_body (seed seed' : Slice U8) (len : Usize) (t t' : alloc.vec.Vec U8)
    (c : U32) (hs : seed.length = seed'.length) (ht : t.length = t'.length) :
    Rel (hash.mgf1_sha256_loop.body seed len t c) (hash.mgf1_sha256_loop.body seed' len t' c)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2 = q.2)
        (fun p q => p.length = q.length)) := by
  unfold hash.mgf1_sha256_loop.body
  simp only [(Ct.Facts.vec_len_congr ht).symm]
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem mgf1_sha256_loop (seed seed' : Slice U8) (len : Usize) (t t' : alloc.vec.Vec U8)
    (c : U32) (hs : seed.length = seed'.length) (ht : t.length = t'.length) :
    Rel (hash.mgf1_sha256_loop seed len t c) (hash.mgf1_sha256_loop seed' len t' c)
      (fun p q => p.length = q.length) := by
  unfold hash.mgf1_sha256_loop
  refine Rel.loop (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) ?_ ⟨ht, rfl⟩
  rintro ⟨a, j⟩ ⟨a', j'⟩ ⟨ha, (rfl : j = j')⟩
  exact mgf1_sha256_loop_body seed seed' len a a' j hs ha

@[ct_rel] theorem mgf1_sha256 (seed seed' : Slice U8) (len : Usize)
    (hs : seed.length = seed'.length) :
    Rel (hash.mgf1_sha256 seed len) (hash.mgf1_sha256 seed' len)
      (fun p q => p.length = q.length) := by
  unfold hash.mgf1_sha256
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

theorem mgf1_sha512_loop_body (seed seed' : Slice U8) (len : Usize) (t t' : alloc.vec.Vec U8)
    (c : U32) (hs : seed.length = seed'.length) (ht : t.length = t'.length) :
    Rel (hash.mgf1_sha512_loop.body seed len t c) (hash.mgf1_sha512_loop.body seed' len t' c)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2 = q.2)
        (fun p q => p.length = q.length)) := by
  unfold hash.mgf1_sha512_loop.body
  simp only [(Ct.Facts.vec_len_congr ht).symm]
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem mgf1_sha512_loop (seed seed' : Slice U8) (len : Usize) (t t' : alloc.vec.Vec U8)
    (c : U32) (hs : seed.length = seed'.length) (ht : t.length = t'.length) :
    Rel (hash.mgf1_sha512_loop seed len t c) (hash.mgf1_sha512_loop seed' len t' c)
      (fun p q => p.length = q.length) := by
  unfold hash.mgf1_sha512_loop
  refine Rel.loop (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) ?_ ⟨ht, rfl⟩
  rintro ⟨a, j⟩ ⟨a', j'⟩ ⟨ha, (rfl : j = j')⟩
  exact mgf1_sha512_loop_body seed seed' len a a' j hs ha

@[ct_rel] theorem mgf1_sha512 (seed seed' : Slice U8) (len : Usize)
    (hs : seed.length = seed'.length) :
    Rel (hash.mgf1_sha512 seed len) (hash.mgf1_sha512 seed' len)
      (fun p q => p.length = q.length) := by
  unfold hash.mgf1_sha512
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

/-- `h_msg_inner256`: only the length of the message matters. -/
@[ct_rel] theorem h_msg_inner256 {N : Usize} (r r' ps ps' pr pr' : Array U8 N) (m m' : Slice U8)
    (h : m.length = m'.length) :
    Rel (hash.h_msg_inner256 r ps pr m) (hash.h_msg_inner256 r' ps' pr' m') (fun _ _ => True) := by
  unfold hash.h_msg_inner256
  rw [(Ct.Facts.slice_len_congr h).symm]
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem h_msg_inner512 {N : Usize} (r r' ps ps' pr pr' : Array U8 N) (m m' : Slice U8)
    (h : m.length = m'.length) :
    Rel (hash.h_msg_inner512 r ps pr m) (hash.h_msg_inner512 r' ps' pr' m') (fun _ _ => True) := by
  unfold hash.h_msg_inner512
  rw [(Ct.Facts.slice_len_congr h).symm]
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

@[ct_rel] theorem h_msg {N : Usize} (p : slhdsa.params.Params) (r r' ps ps' pr pr' : Array U8 N)
    (m m' : Slice U8) (h : m.length = m'.length) :
    Rel (hash.h_msg p r ps pr m) (hash.h_msg p r' ps' pr' m') (fun a b => a.length = b.length) := by
  unfold hash.h_msg
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

theorem prf_msg_loop0_body {N : Usize} (k k' : Array U8 N) (ip ip' op op' : Array U8 64#usize)
    (i : Usize) :
    Rel (hash.prf_msg_loop0.body k ip op i) (hash.prf_msg_loop0.body k' ip' op' i)
      (CFRel (fun p q => p.2.2 = q.2.2) (fun _ _ => True)) := by
  unfold hash.prf_msg_loop0.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem prf_msg_loop0 {N : Usize} (k k' : Array U8 N) (ip ip' op op' : Array U8 64#usize)
    (i : Usize) :
    Rel (hash.prf_msg_loop0 k ip op i) (hash.prf_msg_loop0 k' ip' op' i) (fun _ _ => True) := by
  unfold hash.prf_msg_loop0
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ (rfl : j = j')
  exact prf_msg_loop0_body k k' a a' b b' j

theorem prf_msg_loop1_body {N : Usize} (k k' : Array U8 N) (ip ip' op op' : Array U8 128#usize)
    (i : Usize) :
    Rel (hash.prf_msg_loop1.body k ip op i) (hash.prf_msg_loop1.body k' ip' op' i)
      (CFRel (fun p q => p.2.2 = q.2.2) (fun _ _ => True)) := by
  unfold hash.prf_msg_loop1.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem prf_msg_loop1 {N : Usize} (k k' : Array U8 N)
    (ip ip' op op' : Array U8 128#usize) (i : Usize) :
    Rel (hash.prf_msg_loop1 k ip op i) (hash.prf_msg_loop1 k' ip' op' i) (fun _ _ => True) := by
  unfold hash.prf_msg_loop1
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ (rfl : j = j')
  exact prf_msg_loop1_body k k' a a' b b' j

/-- `PRF_msg`: `SK.prf` and `opt_rand` are secret; only the length of the message matters. -/
@[ct_rel] theorem prf_msg {N : Usize} (k k' o o' : Array U8 N) (m m' : Slice U8)
    (h : m.length = m'.length) :
    Rel (hash.prf_msg k o m) (hash.prf_msg k' o' m') (fun _ _ => True) := by
  unfold hash.prf_msg
  ct_steps
  all_goals (ct_facts; ct_facts_get; simp_all)

end Ct.Hash
