import Ct.Xmss

/-!
# Constant time: `fors.rs`

(Adapted from the single-set tree's `lean/Ct/Fors.lean` to the hash length `N`, the parameter set
`p`, the arrays sized for the largest set (`K_MAX = 35` trees; batches of `BATCH = 128`
leaves) and the `N > 16` paths, which hash the tree levels node by node with `thash_pair`.)

The message digest (hence the FORS indices), the parameter set and the address are public; the
secret seed, the seed state and every value derived from them (blocks, node values, signature
bytes) only enter the trace through their lengths. The tree indices that `fors_batch` and
`fors_pk_from_sig` keep in their `start`/`end`/`idx` arrays are public and are the same in the
two runs. The seed's three components, which the loops receive separately, are secret.
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Fors

open slhdsa_leak

abbrev Blocks := Array (Array U8 64#usize) 128#usize
abbrev Vals (N : Usize) := Array (Array U8 N) 128#usize
abbrev Idx := Array U32 128#usize

theorem fors_batch_loop0_body {N : Usize} (sk sk' : Array U8 N) (i z : U32) (n : Usize)
    (a : slhdsa.address.Adrs) (b b' : Blocks) (s e : Idx) (j : Usize) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop0.body sk i z n a b s e j)
      (fors.fors_batch_loop0.body sk' i z n a b' s e j)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)
        (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)) := by
  unfold fors.fors_batch_loop0.body
  ct_steps_h
  all_goals first
    | heads_getmut
    | (simp only [CFRel_cont_cont, CFRel_done_done]; refine ⟨by first | heads_getmut | (apply (Ct.Heads.get_mut_expect_back ‹_› ‹_› ‹_› ‹_› ‹_›).1; heads_core) | (apply (Ct.Heads.get_mut_back ‹_› ‹_› ‹_›).2.1; heads_core), by ct_facts; ct_facts_get; simp_all⟩)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | (simp only [CFRel_cont_cont, CFRel_done_done]; exact ⟨hb, rfl⟩)
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_batch_loop0 {N : Usize} (sk sk' : Array U8 N) (i z : U32) (n : Usize)
    (a : slhdsa.address.Adrs) (b b' : Blocks) (s e : Idx) (j : Usize) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop0 sk i z n a b s e j) (fors.fors_batch_loop0 sk' i z n a b' s e j)
      (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) := by
  unfold fors.fors_batch_loop0
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨hb, rfl⟩
  rintro ⟨x, s1, e1, j1⟩ ⟨x', s1', e1', j1'⟩ ⟨hx, hI⟩
  obtain ⟨rfl, rfl, rfl⟩ : s1 = s1' ∧ e1 = e1' ∧ j1 = j1' := by simpa using hI
  exact fors_batch_loop0_body sk sk' i z n a x x' s1 e1 j1 hx

theorem fors_batch_loop1_body (n : Usize) (t : U8) (b b' : Blocks) (j : Usize)
    (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop1.body n t b j) (fors.fors_batch_loop1.body n t b' j)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) (fun p q => HeadsEq p.val q.val)) := by
  unfold fors.fors_batch_loop1.body
  ct_steps_h
  all_goals first
    | heads_getmut
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; heads_getmut)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_batch_loop1 (n : Usize) (b b' : Blocks) (t : U8) (j : Usize)
    (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop1 n b t j) (fors.fors_batch_loop1 n b' t j)
      (fun p q => HeadsEq p.val q.val) := by
  unfold fors.fors_batch_loop1
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨hb, rfl⟩
  rintro ⟨x, j1⟩ ⟨x', j1'⟩ ⟨hx, (rfl : j1 = j1')⟩
  exact fors_batch_loop1_body n t x x' j1 hx

private theorem get_mut_expect_len {α : Type} {v v' : Slice α} {j : Usize} {o o' : Option α}
    {y y' x x' : α} {msg : Str} {back back' : Option α → Slice α} {eb eb' : α → Option α}
    (hv : v.length = v'.length)
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice α) v j = Result.ok (o, back))
    (hp' : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice α) v' j = Result.ok (o', back'))
    (he : Std.core.option.Option.expect_mut o msg = Result.ok (y, eb))
    (he' : Std.core.option.Option.expect_mut o' msg = Result.ok (y', eb')) :
    (back (eb x)).val.length = (back' (eb' x')).val.length := by
  haveI : Inhabited α := ⟨x⟩
  have h1 := (Ct.Facts.option_expect_mut_ok he).2
  have h2 := (Ct.Facts.option_expect_mut_ok he').2
  dsimp only at h1 h2
  simp only [Slice.length, h1, h2, (Heads.slice_get_mut_usize_ok hp).2.2,
    (Heads.slice_get_mut_usize_ok hp').2.2, List.length_set]
  simpa only [Slice.length] using hv

theorem values_into_loop_body {N : Usize} (b b' : Slice Block) (cnt : Usize)
    (v v' : Slice (Array U8 N)) (j : Usize) (hb : b.length = b'.length)
    (hv : v.length = v'.length) :
    Rel (fors.values_into_loop.body b cnt v j) (fors.values_into_loop.body b' cnt v' j)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2 = q.2)
        (fun p q => p.length = q.length)) := by
  unfold fors.values_into_loop.body
  ct_steps
  all_goals first
    | (simp only [CFRel_done_done]; exact hv)
    | (simp only [CFRel_cont_cont, Slice.length]; refine ⟨?_, by ct_facts; simp_all⟩; apply get_mut_expect_len hv <;> assumption)

@[ct_rel] theorem values_into {N : Usize} (v v' : Slice (Array U8 N)) (b b' : Slice Block)
    (cnt : Usize) (hv : v.length = v'.length) (hb : b.length = b'.length) :
    Rel (fors.values_into v b cnt) (fors.values_into v' b' cnt)
      (fun p q => p.length = q.length) := by
  unfold fors.values_into fors.values_into_loop
  refine Rel.loop (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) ?_ ⟨hv, rfl⟩
  rintro ⟨x, j1⟩ ⟨x', j1'⟩ ⟨hx, (rfl : j1 = j1')⟩
  exact values_into_loop_body b b' cnt x x' j1 hb hx

theorem fors_batch_loop2_loop0_body {N : Usize} (i z i1 : U32) (i2 : U64) (i3 i4 i5 i6 : U32)
    (v v' : Vals N) (lvl : U32) (cnt : Usize) (b b' : Blocks) (s e : Idx) (j : Usize)
    (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop2_loop0.body i z i1 i2 i3 i4 i5 i6 v lvl cnt b s e j)
      (fors.fors_batch_loop2_loop0.body i z i1 i2 i3 i4 i5 i6 v' lvl cnt b' s e j)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)
        (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)) := by
  unfold fors.fors_batch_loop2_loop0.body
  ct_steps_h
  all_goals first
    | heads_getmut
    | (simp only [CFRel_cont_cont, CFRel_done_done]; refine ⟨by first | heads_getmut | (apply (Ct.Heads.get_mut_expect_back ‹_› ‹_› ‹_› ‹_› ‹_›).1; heads_core) | (apply (Ct.Heads.get_mut_back ‹_› ‹_› ‹_›).2.1; heads_core), by ct_facts; ct_facts_get; simp_all⟩)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | (simp only [CFRel_cont_cont, CFRel_done_done]; exact ⟨hb, rfl⟩)
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_batch_loop2_loop0 {N : Usize} (i z i1 : U32) (i2 : U64)
    (i3 i4 i5 i6 : U32) (b b' : Blocks) (s e : Idx) (v v' : Vals N) (lvl : U32) (cnt : Usize)
    (j : Usize) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop2_loop0 i z i1 i2 i3 i4 i5 i6 b s e v lvl cnt j)
      (fors.fors_batch_loop2_loop0 i z i1 i2 i3 i4 i5 i6 b' s e v' lvl cnt j)
      (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) := by
  unfold fors.fors_batch_loop2_loop0
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨hb, rfl⟩
  rintro ⟨x, s1, e1, j1⟩ ⟨x', s1', e1', j1'⟩ ⟨hx, hI⟩
  obtain ⟨rfl, rfl, rfl⟩ : s1 = s1' ∧ e1 = e1' ∧ j1 = j1' := by simpa using hI
  exact fors_batch_loop2_loop0_body i z i1 i2 i3 i4 i5 i6 v v' lvl cnt x x' s1 e1 j1 hx

theorem fors_batch_loop2_loop1_body {N : Usize} (i z : U32)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (i1 : U32) (i2 : U64) (i3 i4 i5 i6 : U32) (lvl : U32) (cnt : Usize) (v v' : Vals N)
    (j : Usize) :
    Rel (fors.fors_batch_loop2_loop1.body i z a0 a1 a2 i1 i2 i3 i4 i5 i6 lvl cnt v j)
      (fors.fors_batch_loop2_loop1.body i z a0' a1' a2' i1 i2 i3 i4 i5 i6 lvl cnt v' j)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold fors.fors_batch_loop2_loop1.body
  ct_steps
  all_goals first
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_batch_loop2_loop1 {N : Usize} (i z : U32)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (i1 : U32) (i2 : U64) (i3 i4 i5 i6 : U32) (v v' : Vals N) (lvl : U32) (cnt : Usize)
    (j : Usize) :
    Rel (fors.fors_batch_loop2_loop1 i z a0 a1 a2 i1 i2 i3 i4 i5 i6 v lvl cnt j)
      (fors.fors_batch_loop2_loop1 i z a0' a1' a2' i1 i2 i3 i4 i5 i6 v' lvl cnt j)
      (fun _ _ => True) := by
  unfold fors.fors_batch_loop2_loop1
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨x, j1⟩ ⟨x', j1'⟩ (rfl : j1 = j1')
  exact fors_batch_loop2_loop1_body i z a0 a0' a1 a1' a2 a2' i1 i2 i3 i4 i5 i6 lvl cnt x x' j1

theorem fors_batch_loop2_body {N : Usize} (i z : U32)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (i1 : U32) (i2 : U64) (i3 i4 i5 i6 : U32) (b b' : Blocks) (s e : Idx) (v v' : Vals N) (lvl : U32)
    (cnt : Usize) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop2.body i z a0 a1 a2 i1 i2 i3 i4 i5 i6 b s e v lvl cnt)
      (fors.fors_batch_loop2.body i z a0' a1' a2' i1 i2 i3 i4 i5 i6 b' s e v' lvl cnt)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2.1 = q.2.1 ∧
          p.2.2.1 = q.2.2.1 ∧ p.2.2.2.2 = q.2.2.2.2)
        (fun _ _ => True)) := by
  unfold fors.fors_batch_loop2.body
  ct_steps_h
  all_goals first
    | heads_getmut
    | (simp only [CFRel_cont_cont, CFRel_done_done]; refine ⟨by heads_getmut, by simp_all, by simp_all, by simp_all⟩)
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_batch_loop2 {N : Usize} (i z : U32)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (i1 : U32) (i2 : U64) (i3 i4 i5 i6 : U32) (b b' : Blocks) (s e : Idx) (v v' : Vals N)
    (lvl : U32) (cnt : Usize) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_batch_loop2 i z a0 a1 a2 i1 i2 i3 i4 i5 i6 b s e v lvl cnt)
      (fors.fors_batch_loop2 i z a0' a1' a2' i1 i2 i3 i4 i5 i6 b' s e v' lvl cnt)
      (fun _ _ => True) := by
  unfold fors.fors_batch_loop2
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2.1 = q.2.1 ∧
    p.2.2.1 = q.2.2.1 ∧ p.2.2.2.2 = q.2.2.2.2) ?_ ⟨hb, rfl, rfl, rfl⟩
  rintro ⟨x, s1, e1, v1, l1, c1⟩ ⟨x', s1', e1', v1', l1', c1'⟩ ⟨hx, hI⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : s1 = s1' ∧ e1 = e1' ∧ l1 = l1' ∧ c1 = c1' := by simpa using hI
  exact fors_batch_loop2_body i z a0 a0' a1 a1' a2 a2' i1 i2 i3 i4 i5 i6 x x' s1 e1 v1 v1' l1 c1 hx

set_option maxHeartbeats 600000 in
@[ct_rel] theorem fors_batch {N : Usize} (sk sk' : Array U8 N) (i z : U32)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) :
    Rel (fors.fors_batch sk i z seed adrs) (fors.fors_batch sk' i z seed' adrs)
      (fun _ _ => True) := by
  unfold fors.fors_batch
  ct_steps_h
  all_goals first
    | heads_getmut
    | heads_tac
    | (ct_facts; simp_all; done)

/-- `fors_node`, by strong induction on the height. -/
@[ct_rel] theorem fors_node {N : Usize} (sk sk' : Array U8 N) (i z : U32)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) :
    Rel (fors.fors_node sk i z seed adrs) (fors.fors_node sk' i z seed' adrs)
      (fun _ _ => True) := by
  induction hz : z.val using Nat.strong_induction_on generalizing i z with
  | _ n ih =>
    rw [fors.fors_node, fors.fors_node]
    ct_steps
    all_goals first
      | (simp only [Ct.Facts.erase_liftM] at *
         ct_facts
         refine ih _ ?_ _ _ rfl
         simp_all; omega)
      | (ct_facts; simp_all)

abbrev KBlocks := Array (Array U8 64#usize) 35#usize
abbrev KVals (N : Usize) := Array (Array U8 N) 35#usize
abbrev KIdx := Array U32 35#usize

theorem fors_pk_from_sig_loop0_body (N : Usize) (sig sig' : Slice U8) (adrs : slhdsa.address.Adrs)
    (a : U32) (k st : Usize) (ind : alloc.vec.Vec U32) (b b' : KBlocks) (idx e : KIdx) (i : Usize)
    (h : sig.length = sig'.length) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_pk_from_sig_loop0.body N sig adrs a k st ind b idx e i)
      (fors.fors_pk_from_sig_loop0.body N sig' adrs a k st ind b' idx e i)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)
        (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)) := by
  unfold fors.fors_pk_from_sig_loop0.body
  ct_steps_h
  all_goals first
    | heads_getmut
    | (simp only [CFRel_cont_cont, CFRel_done_done]; refine ⟨by first | heads_getmut | (apply (Ct.Heads.get_mut_expect_back ‹_› ‹_› ‹_› ‹_› ‹_›).1; heads_core) | (apply (Ct.Heads.get_mut_back ‹_› ‹_› ‹_›).2.1; heads_core), by ct_facts; ct_facts_get; simp_all⟩)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | (simp only [CFRel_cont_cont, CFRel_done_done]; exact ⟨hb, rfl⟩)
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_pk_from_sig_loop0 (N : Usize) (sig sig' : Slice U8)
    (adrs : slhdsa.address.Adrs) (a : U32) (k st : Usize) (ind : alloc.vec.Vec U32)
    (b b' : KBlocks) (idx e : KIdx) (i : Usize) (h : sig.length = sig'.length)
    (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_pk_from_sig_loop0 N sig adrs a k st ind b idx e i)
      (fors.fors_pk_from_sig_loop0 N sig' adrs a k st ind b' idx e i)
      (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) := by
  unfold fors.fors_pk_from_sig_loop0
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨hb, rfl⟩
  rintro ⟨x, s1, e1, j1⟩ ⟨x', s1', e1', j1'⟩ ⟨hx, hI⟩
  obtain ⟨rfl, rfl, rfl⟩ : s1 = s1' ∧ e1 = e1' ∧ j1 = j1' := by simpa using hI
  exact fors_pk_from_sig_loop0_body N sig sig' adrs a k st ind x x' s1 e1 j1 h hx

theorem fors_pk_from_sig_loop1_loop0_body {N : Usize} (sig sig' : Slice U8)
    (adrs : slhdsa.address.Adrs) (k st : Usize) (v v' : KVals N) (hh : U32)
    (b b' : KBlocks) (idx e : KIdx) (i : Usize)
    (h : sig.length = sig'.length) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_pk_from_sig_loop1_loop0.body sig adrs k st v hh b idx e i)
      (fors.fors_pk_from_sig_loop1_loop0.body sig' adrs k st v' hh b' idx e i)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)
        (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2)) := by
  unfold fors.fors_pk_from_sig_loop1_loop0.body
  repeat' (first
    | (with_reducible refine Rel.bind (m := Ct.Leak.cond _ _ _) (R := HeadEq) ?_ (fun _ _ _ => ?_))
    | ct_step_h)
  all_goals first
    | heads_getmut
    | (simp only [CFRel_cont_cont, CFRel_done_done]; refine ⟨by first | heads_getmut | (apply (Ct.Heads.get_mut_expect_back ‹_› ‹_› ‹_› ‹_› ‹_›).1; heads_core) | (apply (Ct.Heads.get_mut_back ‹_› ‹_› ‹_›).2.1; heads_core), by ct_facts; ct_facts_get; simp_all⟩)
    | (simp only [CFRel_cont_cont, CFRel_done_done, and_true]; assumption)
    | (simp only [CFRel_cont_cont, CFRel_done_done]; exact ⟨hb, rfl⟩)
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_pk_from_sig_loop1_loop0 {N : Usize} (sig sig' : Slice U8)
    (adrs : slhdsa.address.Adrs) (k st : Usize) (b b' : KBlocks) (idx e : KIdx)
    (v v' : KVals N) (hh : U32) (i : Usize)
    (h : sig.length = sig'.length) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_pk_from_sig_loop1_loop0 sig adrs k st b idx e v hh i)
      (fors.fors_pk_from_sig_loop1_loop0 sig' adrs k st b' idx e v' hh i)
      (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) := by
  unfold fors.fors_pk_from_sig_loop1_loop0
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨hb, rfl⟩
  rintro ⟨x, s1, e1, j1⟩ ⟨x', s1', e1', j1'⟩ ⟨hx, hI⟩
  obtain ⟨rfl, rfl, rfl⟩ : s1 = s1' ∧ e1 = e1' ∧ j1 = j1' := by simpa using hI
  exact fors_pk_from_sig_loop1_loop0_body sig sig' adrs k st v v' hh x x' s1 e1 j1 h hx

theorem fors_pk_from_sig_loop1_loop1_body {N : Usize} (sig sig' : Slice U8)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (adrs : slhdsa.address.Adrs) (k st : Usize) (hh : U32)
    (idx : KIdx) (v v' : KVals N) (i : Usize) (h : sig.length = sig'.length) :
    Rel (fors.fors_pk_from_sig_loop1_loop1.body sig a0 a1 a2 adrs k st hh idx v i)
      (fors.fors_pk_from_sig_loop1_loop1.body sig' a0' a1' a2' adrs k st hh idx v' i)
      (CFRel (fun p q => p.1 = q.1 ∧ p.2.2 = q.2.2) (fun p q => p.1 = q.1)) := by
  unfold fors.fors_pk_from_sig_loop1_loop1.body
  ct_steps
  all_goals first
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_pk_from_sig_loop1_loop1 {N : Usize} (sig sig' : Slice U8)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (adrs : slhdsa.address.Adrs) (k st : Usize) (idx : KIdx)
    (v v' : KVals N) (hh : U32) (i : Usize) (h : sig.length = sig'.length) :
    Rel (fors.fors_pk_from_sig_loop1_loop1 sig a0 a1 a2 adrs k st idx v hh i)
      (fors.fors_pk_from_sig_loop1_loop1 sig' a0' a1' a2' adrs k st idx v' hh i)
      (fun p q => p.1 = q.1) := by
  unfold fors.fors_pk_from_sig_loop1_loop1
  refine Rel.loop (fun p q => p.1 = q.1 ∧ p.2.2 = q.2.2) ?_ ⟨rfl, rfl⟩
  rintro ⟨x, v1, j1⟩ ⟨x', v1', j1'⟩ ⟨(rfl : x = x'), (rfl : j1 = j1')⟩
  exact fors_pk_from_sig_loop1_loop1_body sig sig' a0 a0' a1 a1' a2 a2' adrs k st hh x v1 v1' j1 h

theorem fors_pk_from_sig_loop1_body {N : Usize} (sig sig' : Slice U8)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (adrs : slhdsa.address.Adrs) (a : U32) (k st : Usize) (b b' : KBlocks) (idx e : KIdx)
    (v v' : KVals N) (hh : U32) (h : sig.length = sig'.length) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_pk_from_sig_loop1.body sig a0 a1 a2 adrs a k st b idx e v hh)
      (fors.fors_pk_from_sig_loop1.body sig' a0' a1' a2' adrs a k st b' idx e v' hh)
      (CFRel (fun p q => HeadsEq p.1.val q.1.val ∧ p.2.1 = q.2.1 ∧
          p.2.2.1 = q.2.2.1 ∧ p.2.2.2.2 = q.2.2.2.2)
        (fun _ _ => True)) := by
  unfold fors.fors_pk_from_sig_loop1.body
  ct_steps_h
  all_goals first
    | heads_getmut
    | (simp only [CFRel_cont_cont, CFRel_done_done]; refine ⟨by heads_getmut, by simp_all, by simp_all, by simp_all⟩)
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_pk_from_sig_loop1 {N : Usize} (sig sig' : Slice U8)
    (a0 a0' : Array U8 N) (a1 a1' : Array U32 8#usize) (a2 a2' : Array U64 8#usize)
    (adrs : slhdsa.address.Adrs) (a : U32) (k st : Usize)
    (b b' : KBlocks) (idx e : KIdx) (v v' : KVals N) (hh : U32)
    (h : sig.length = sig'.length) (hb : HeadsEq b.val b'.val) :
    Rel (fors.fors_pk_from_sig_loop1 sig a0 a1 a2 adrs a k st b idx e v hh)
      (fors.fors_pk_from_sig_loop1 sig' a0' a1' a2' adrs a k st b' idx e v' hh) (fun _ _ => True) := by
  unfold fors.fors_pk_from_sig_loop1
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2.1 = q.2.1 ∧
    p.2.2.1 = q.2.2.1 ∧ p.2.2.2.2 = q.2.2.2.2) ?_ ⟨hb, rfl, rfl, rfl⟩
  rintro ⟨x, s1, e1, v1, k1⟩ ⟨x', s1', e1', v1', k1'⟩ ⟨hx, hI⟩
  obtain ⟨rfl, rfl, rfl⟩ : s1 = s1' ∧ e1 = e1' ∧ k1 = k1' := by simpa using hI
  exact fors_pk_from_sig_loop1_body sig sig' a0 a0' a1 a1' a2 a2' adrs a k st x x' s1 e1 v1 v1' k1 h hx

theorem fors_pk_from_sig_loop2_body {N : Usize} (k : Usize) (v v' : KVals N)
    (r r' : alloc.vec.Vec U8) (i : Usize) (h : r.length = r'.length) :
    Rel (fors.fors_pk_from_sig_loop2.body k v r i) (fors.fors_pk_from_sig_loop2.body k v' r' i)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) (fun p q => p.length = q.length)) := by
  unfold fors.fors_pk_from_sig_loop2.body
  ct_steps
  all_goals (ct_facts; simp_all)

@[ct_rel] theorem fors_pk_from_sig_loop2 {N : Usize} (k : Usize) (v v' : KVals N)
    (r r' : alloc.vec.Vec U8) (i : Usize) (h : r.length = r'.length) :
    Rel (fors.fors_pk_from_sig_loop2 k v r i) (fors.fors_pk_from_sig_loop2 k v' r' i)
      (fun p q => p.length = q.length) := by
  unfold fors.fors_pk_from_sig_loop2
  refine Rel.loop (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨x, j⟩ ⟨x', j'⟩ ⟨hx, (rfl : j = j')⟩
  exact fors_pk_from_sig_loop2_body k v v' x x' j hx

/-- `fors_pkFromSig`: the digest (indices) is public; the signature is secret (length only). -/
@[ct_rel] theorem fors_pk_from_sig {N : Usize} (p : slhdsa.params.Params) (sig sig' : Slice U8)
    (md : Slice U8) (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs)
    (h : sig.length = sig'.length) :
    Rel (fors.fors_pk_from_sig p sig md seed adrs) (fors.fors_pk_from_sig p sig' md seed' adrs)
      (fun _ _ => True) := by
  unfold fors.fors_pk_from_sig
  ct_steps_h
  all_goals first
    | heads_getmut
    | heads_tac
    | (ct_facts; simp_all; done)

@[ct_rel] theorem fors_sk_gen {N : Usize} (sk sk' : Array U8 N) (seed seed' : slhdsa.hash.Seed N)
    (adrs : slhdsa.address.Adrs) (idx : U32) :
    Rel (fors.fors_sk_gen sk seed adrs idx) (fors.fors_sk_gen sk' seed' adrs idx)
      (fun _ _ => True) := by
  unfold fors.fors_sk_gen
  ct_steps

theorem fors_sign_loop0_loop0_body {N : Usize} (sk sk' : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) (a i idx : U32)
    (sig sig' : alloc.vec.Vec U8) (j : U32) (h : sig.length = sig'.length) :
    Rel (fors.fors_sign_loop0_loop0.body sk seed adrs a i idx sig j)
      (fors.fors_sign_loop0_loop0.body sk' seed' adrs a i idx sig' j)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) (fun p q => p.length = q.length)) := by
  unfold fors.fors_sign_loop0_loop0.body
  ct_steps
  all_goals (ct_facts; simp_all)

@[ct_rel] theorem fors_sign_loop0_loop0 {N : Usize} (sk sk' : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) (a : U32)
    (sig sig' : alloc.vec.Vec U8) (i idx j : U32) (h : sig.length = sig'.length) :
    Rel (fors.fors_sign_loop0_loop0 sk seed adrs a sig i idx j)
      (fors.fors_sign_loop0_loop0 sk' seed' adrs a sig' i idx j)
      (fun p q => p.length = q.length) := by
  unfold fors.fors_sign_loop0_loop0
  refine Rel.loop (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨x, k⟩ ⟨x', k'⟩ ⟨hx, (rfl : k = k')⟩
  exact fors_sign_loop0_loop0_body sk sk' seed seed' adrs a i idx x x' k hx

theorem fors_sign_loop0_body {N : Usize} (i : U32) (sk sk' : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) (a : U32)
    (ind : alloc.vec.Vec U32) (sig sig' : alloc.vec.Vec U8) (i1 : U32)
    (h : sig.length = sig'.length) :
    Rel (fors.fors_sign_loop0.body i sk seed adrs a ind sig i1)
      (fors.fors_sign_loop0.body i sk' seed' adrs a ind sig' i1)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) (fun p q => p.length = q.length)) := by
  unfold fors.fors_sign_loop0.body
  ct_steps
  all_goals (ct_facts; simp_all)

@[ct_rel] theorem fors_sign_loop0 {N : Usize} (i : U32) (sk sk' : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) (a : U32)
    (ind : alloc.vec.Vec U32) (sig sig' : alloc.vec.Vec U8) (i1 : U32)
    (h : sig.length = sig'.length) :
    Rel (fors.fors_sign_loop0 i sk seed adrs a ind sig i1)
      (fors.fors_sign_loop0 i sk' seed' adrs a ind sig' i1)
      (fun p q => p.length = q.length) := by
  unfold fors.fors_sign_loop0
  refine Rel.loop (fun p q => p.1.length = q.1.length ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨x, k⟩ ⟨x', k'⟩ ⟨hx, (rfl : k = k')⟩
  exact fors_sign_loop0_body i sk sk' seed seed' adrs a ind x x' k hx

/-- `fors_sign`: the digest is public (its indices select the revealed leaves and the
authentication paths). -/
@[ct_rel] theorem fors_sign {N : Usize} (p : slhdsa.params.Params) (md : Slice U8)
    (sk sk' : Array U8 N) (seed seed' : slhdsa.hash.Seed N) (adrs : slhdsa.address.Adrs) :
    Rel (fors.fors_sign p md sk seed adrs) (fors.fors_sign p md sk' seed' adrs)
      (fun p q => p.length = q.length) := by
  unfold fors.fors_sign
  ct_steps

end Ct.Fors
