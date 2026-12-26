import Ct.Tactic
import ProofCommon.Frame

/-!
# The address part of the blocks of `chain_blocks`

`hash::chain_blocks` works on blocks built by `short_block`/`pair_block`: a 22-byte compressed
address, a 16-byte value at bytes 22..38 and the padding. The hardware kernel of the `hw-sha2`
build keeps a cache of the first rounds keyed on the first 16 bytes of a block, the *head*, and
compares the head of each block it starts with the cached one; the outcome and the length of the
common prefix are in the trace. The head is the layer, tree address, type, key-pair address and
the two high bytes of the chain address: public at every call site.

The constant-time lemma of `chain_blocks` (`Ct/ChainTop.lean`, the same statement in both
builds) therefore requires the two runs' blocks to have the same heads, `HeadsEq b b'`,
and guarantees it of its results (it only writes bytes 18..38). Both `HeadEq` and `HeadsEq`
are `@[irreducible]` behind the interface lemmas in this module so downstream constant-time
proofs never unfold list-head internals during tactic search.
-/

open Aeneas Aeneas.Std

namespace Ct

/-- A block of `chain_blocks`. -/
abbrev Block := Array U8 64#usize

/-- The first 16 bytes of a block. -/
def head (b : Block) : List U8 := b.val.take 16

/-- The heads of a list of blocks. -/
def heads (l : List Block) : List (List U8) := l.map head

/-- The relation of the two runs' blocks: the same heads. Marked `@[irreducible]` so lockstep
tactics and downstream proofs only manipulate it through the sealed lemmas below. -/
@[irreducible] def HeadsEq (l l' : List Block) : Prop := heads l = heads l'

/-- The relation of two blocks: the same head. Marked `@[irreducible]` behind sealed lemmas. -/
@[irreducible] def HeadEq (b b' : Block) : Prop := head b = head b'

theorem HeadsEq.mk {l l' : List Block} (h : heads l = heads l') : HeadsEq l l' := by
  unfold HeadsEq; exact h

theorem HeadsEq.eq {l l' : List Block} (h : HeadsEq l l') : heads l = heads l' := by
  unfold HeadsEq at h; exact h

theorem HeadsEq.eq_iff (l l' : List Block) : HeadsEq l l' ↔ heads l = heads l' := by
  unfold HeadsEq; rfl

theorem HeadEq.mk {b b' : Block} (h : head b = head b') : HeadEq b b' := by
  unfold HeadEq; exact h

theorem HeadEq.eq {b b' : Block} (h : HeadEq b b') : head b = head b' := by
  unfold HeadEq at h; exact h

theorem HeadEq.eq_iff (b b' : Block) : HeadEq b b' ↔ head b = head b' := by
  unfold HeadEq; rfl

theorem HeadEq.take_eq {b b' : Block} (h : HeadEq b b') : b.val.take 16 = b'.val.take 16 :=
  h.eq

@[refl] theorem HeadsEq.refl (l : List Block) : HeadsEq l l := HeadsEq.mk rfl

@[refl] theorem HeadEq.refl (b : Block) : HeadEq b b := HeadEq.mk rfl

theorem HeadsEq.symm {l l' : List Block} (h : HeadsEq l l') : HeadsEq l' l :=
  HeadsEq.mk h.eq.symm

theorem HeadEq.symm {b b' : Block} (h : HeadEq b b') : HeadEq b' b :=
  HeadEq.mk h.eq.symm

theorem HeadsEq.trans {a b c : List Block} (h1 : HeadsEq a b) (h2 : HeadsEq b c) :
    HeadsEq a c :=
  HeadsEq.mk (h1.eq.trans h2.eq)

theorem HeadEq.trans {a b c : Block} (h1 : HeadEq a b) (h2 : HeadEq b c) :
    HeadEq a c :=
  HeadEq.mk (h1.eq.trans h2.eq)

theorem HeadEq.of_modifiesRange {b b' : Block} {lo hi : Nat}
    (h : ProofCommon.Frame.ModifiesRange b.val b'.val lo hi) (hlo : 16 ≤ lo) : HeadEq b b' :=
  HeadEq.mk (h.take_eq_of_le hlo).symm

namespace Heads

theorem length_eq {l l' : List Block} (h : HeadsEq l l') :
    l.length = l'.length := by
  simpa [heads] using congrArg List.length h.eq

theorem slice_length_eq {s s' : Slice Block} (h : HeadsEq s.val s'.val) :
    s.length = s'.length := length_eq h

theorem getElem! {l l' : List Block} (h : HeadsEq l l') (i : Nat) (hi : i < l.length) :
    HeadEq l[i]! l'[i]! := by
  have heq := h.eq
  have hi' : i < l'.length := length_eq h ▸ hi
  have e := List.getElem_of_eq heq (i := i) (by simpa [heads] using hi)
  simp only [heads, List.getElem_map] at e
  have g : l[i]! = l[i] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have g' : l'[i]! = l'[i] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
  exact HeadEq.mk (by rw [g, g']; exact e)

theorem headEq_of_getElem?_eq_some {l l' : List Block} (h : HeadsEq l l') {i : Nat} {b b' : Block}
    (hb : l[i]? = some b) (hb' : l'[i]? = some b') : HeadEq b b' := by
  have hget := congrArg (fun m => m[i]?) h.eq
  simp only [heads, List.getElem?_map, hb, hb', Option.map_some, Option.some.injEq] at hget
  exact HeadEq.mk hget

theorem set {l l' : List Block} {x x' : Block} (i : Nat)
    (h : HeadsEq l l') (hx : HeadEq x x') :
    HeadsEq (l.set i x) (l'.set i x') := by
  apply HeadsEq.mk
  have hl := h.eq
  have hx' := hx.eq
  simp only [heads, List.map_set] at *
  rw [hl, hx']

/-- Replacing a block by one with the same head. -/
theorem set_self {l : List Block} {x : Block} (i : Nat)
    (hx : head x = head l[i]!) : heads (l.set i x) = heads l := by
  simp only [heads, List.map_set]
  by_cases hi : i < l.length
  · rw [hx]
    have : (l.map head)[i]'(by simpa using hi) = head l[i]! := by
      simp [hi]
    rw [← this, List.set_getElem_self]
  · simp only [not_lt] at hi
    exact List.set_eq_of_length_le (by simpa using hi)

/-- Normal form of the heads of an updated list (for `heads_tac`). -/
theorem heads_set (l : List Block) (i : Nat) (x : Block) :
    heads (l.set i x) = (heads l).set i (x.val.take 16) := by
  simp [heads, List.map_set, head]

theorem set_head_self (l : List Block) (i : Nat) :
    (heads l).set i ((l[i]!).val.take 16) = heads l := by
  have := set_self (l := l) (x := l[i]!) i rfl
  rwa [heads_set] at this

theorem replicate (n : Nat) (b : Array U8 64#usize) :
    heads (List.replicate n b) = List.replicate n (head b) := by
  simp [heads]

theorem take {l l' : List Block} (n : Nat) (h : HeadsEq l l') :
    HeadsEq (l.take n) (l'.take n) := by
  apply HeadsEq.mk
  have hl := h.eq
  simp only [heads, List.map_take] at *; rw [hl]

theorem drop {l l' : List Block} (n : Nat) (h : HeadsEq l l') :
    HeadsEq (l.drop n) (l'.drop n) := by
  apply HeadsEq.mk
  have hl := h.eq
  simp only [heads, List.map_drop] at *; rw [hl]

theorem slice {l l' : List Block} (a b : Nat) (h : HeadsEq l l') :
    HeadsEq (l.slice a b) (l'.slice a b) := by
  unfold List.slice; exact take _ (drop _ h)

theorem app {l l' m m' : List Block} (h : HeadsEq l l')
    (hm : HeadsEq m m') : HeadsEq (l ++ m) (l' ++ m') := by
  apply HeadsEq.mk
  have hl := h.eq
  have hml := hm.eq
  simp only [heads, List.map_append] at hl hml ⊢; rw [hl, hml]

theorem setSlice {l l' m m' : List Block} (i : Nat) (h : HeadsEq l l')
    (hm : HeadsEq m m') : HeadsEq (l.setSlice! i m) (l'.setSlice! i m') := by
  have hl := length_eq h
  have hml := length_eq hm
  simp only [List.setSlice!]
  rw [hl, hml]
  exact app (app (take _ h) (take _ hm)) (drop _ h)

/-! ## Bytes of a block -/

/-- Writing a byte at position `≥ 16` leaves the head unchanged (via `ProofCommon.Frame.ModifiesRange`). -/
theorem head_set {b : List U8} {i : Nat} (x : U8) (hi : 16 ≤ i) :
    (b.set i x).take 16 = b.take 16 :=
  (ProofCommon.Frame.ModifiesRange.of_set b i x).take_eq_of_le hi

/-- Writing bytes from position `≥ 16` on leaves the head unchanged (via `ProofCommon.Frame.ModifiesRange`). -/
theorem head_setSlice {b : List U8} {i : Nat} (s : List U8) (hi : 16 ≤ i) :
    (b.setSlice! i s).take 16 = b.take 16 :=
  (ProofCommon.Frame.ModifiesRange.of_setSlice! b s i).take_eq_of_le hi

/-- Writing the same byte below 16 in two blocks with the same head. -/
theorem head_set_same {b b' : List U8} {i : Nat} (x : U8) (h : b.take 16 = b'.take 16) :
    (b.set i x).take 16 = (b'.set i x).take 16 := by
  rw [List.take_set, List.take_set, h]

/-- Two runs write the same byte into the same block of two lists with the same heads. -/
theorem set_byte {l l' : List Block} (h : HeadsEq l l') (i : Nat) {x x' : Block} (j : Nat)
    (y : U8) (hx : x.val = l[i]!.val.set j y) (hx' : x'.val = l'[i]!.val.set j y) :
    HeadsEq (l.set i x) (l'.set i x') := by
  by_cases hi : i < l.length
  · refine set i h (HeadEq.mk ?_)
    unfold head
    rw [hx, hx']
    exact head_set_same y (getElem! h i hi).take_eq
  · have hi' : ¬ i < l'.length := length_eq h ▸ hi
    rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
    exact h

/-! ## Results of primitives (inversion) -/

theorem array_update_ok {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    {b : Array α n} (h : Array.update a i x = .ok b) : b.val = a.val.set i.val x := by
  simp only [Array.update] at h
  split at h
  · simp at h
  · simp only [Result.ok.injEq] at h; subst h; simp [Array.from_val]

theorem array_index_ok {α : Type} [Inhabited α] {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = .ok x) : x = a.val[i.val]! ∧ i.val < a.length := by
  simp only [Array.index_usize] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [Result.ok.injEq] at h; subst h
    simp only [Array.getElem?_Usize_eq, List.getElem?_eq_some_iff] at hy
    obtain ⟨hi, rfl⟩ := hy
    exact ⟨by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl, hi⟩

theorem slice_index_ok {α : Type} [Inhabited α] {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = .ok x) : x = s.val[i.val]! ∧ i.val < s.length := by
  simp only [Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [Result.ok.injEq] at h; subst h
    simp only [Slice.getElem?_Usize_eq, List.getElem?_eq_some_iff] at hy
    obtain ⟨hi, rfl⟩ := hy
    exact ⟨by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl, hi⟩

theorem array_index_mut_ok {α : Type} [Inhabited α] {n : Usize} {a : Array α n} {i : Usize} {x : α}
    {back : α → Array α n} (h : Array.index_mut_usize a i = .ok (x, back)) :
    x = a.val[i.val]! ∧ i.val < a.length ∧ ∀ y, (back y).val = a.val.set i.val y := by
  simp only [Array.index_mut_usize, Aeneas.Std.bind_tc_eq, bind_eq_ok] at h
  obtain ⟨y, hy, h⟩ := h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := array_index_ok hy
  exact ⟨h1, h2, fun y => Array.set_val_eq _ _ _⟩

theorem slice_index_mut_ok {α : Type} [Inhabited α] {s : Slice α} {i : Usize} {x : α}
    {back : α → Slice α} (h : Slice.index_mut_usize s i = .ok (x, back)) :
    x = s.val[i.val]! ∧ i.val < s.length ∧ ∀ y, (back y).val = s.val.set i.val y := by
  simp only [Slice.index_mut_usize, Aeneas.Std.bind_tc_eq, bind_eq_ok] at h
  obtain ⟨y, hy, h⟩ := h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := slice_index_ok hy
  exact ⟨h1, h2, fun y => Slice.set_val_eq _ _ _⟩

theorem array_range_index_mut_ok {α : Type} {N : Usize} {a : Array α N}
    {r : core.ops.range.Range Usize} {s : Slice α} {back : Slice α → Array α N}
    (h : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a r =
        .ok (s, back)) :
    s.val = a.val.slice r.start.val r.end.val ∧
      ∀ y, (back y).val = a.val.setSlice! r.start.val y.val := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut, Aeneas.Std.bind_tc_eq] at h
  split at h
  · rw [bind_ok] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [Array.to_slice], fun y => ?_⟩
    rw [Array.from_slice_val _ _ (by simp [Array.to_slice])]
    simp [Array.to_slice]
  · simp at h

/-- [api-hardening] `s.get_mut(i)`: the element, and the back function (unchanged on `none`,
a write at `i` on `some`). -/
theorem slice_get_mut_usize_ok {α : Type} [Inhabited α] {s : Slice α} {i : Usize}
    {p : Option α × (Option α → Slice α)}
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) s i = .ok p) :
    (∀ x, p.1 = some x → x = s.val[i.val]! ∧ i.val < s.length) ∧ (p.2 none).val = s.val ∧
      ∀ y, (p.2 (some y)).val = s.val.set i.val y := by
  simp only [core.slice.Slice.get_mut, Result.ok.injEq] at h
  subst h
  refine ⟨fun x hx => ?_, ?_, fun y => ?_⟩
  rotate_left
  · simp only [Slice.set_opt_val_eq]
    generalize s.val = l; generalize i.val = n
    induction l generalizing n with
    | nil => simp
    | cons hd tl ih => cases n <;> simp_all [List.set_opt]
  · simp only [Slice.set_opt_val_eq]
    generalize s.val = l; generalize i.val = n
    induction l generalizing n with
    | nil => simp
    | cons hd tl ih => cases n <;> simp_all [List.set_opt]
  simp only [Slice.getElem?_Usize_eq, List.getElem?_eq_some_iff] at hx
  obtain ⟨hi, rfl⟩ := hx
  exact ⟨by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl, hi⟩

/-- [api-hardening] `s.get_mut(a..b)`: the window, and the back function (unchanged on `none`,
the window written back on `some` of the right length). -/
theorem slice_get_mut_range_ok {α : Type} {s : Slice α} {r : core.ops.range.Range Usize}
    {p : Option (Slice α) × (Option (Slice α) → Slice α)}
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s r = .ok p) :
    (∀ x, p.1 = some x → x.val = s.val.slice r.start.val r.end.val) ∧ (p.2 none).val = s.val ∧
      ∀ x y, p.1 = some x → (p.2 (some y)).val =
        if y.length = r.end.val - r.start.val then s.val.setSlice! r.start.val y.val else s.val := by
  simp only [core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    refine ⟨fun x hx => ?_, rfl, fun _ y _ => ?_⟩
    · simp only [Option.some.injEq] at hx; subst hx; simp
    · dsimp only; split <;> simp_all
  · simp only [Result.ok.injEq] at h; subst h
    exact ⟨fun x hx => by simp at hx, rfl, fun _ _ hx => by simp at hx⟩

theorem from_slice_val {α : Type} {n : Usize} (a : Array α n) (s : Slice α) :
    (Array.from_slice a s).val = if s.val.length = n.val then s.val else a.val := by
  unfold Array.from_slice
  split <;> simp_all

/-- The back function of `to_slice_mut`, on blocks with the same heads. -/
theorem from_slice {n : Usize} {a a' : Array Block n}
    {s s' : Slice Block} (h : HeadsEq a.val a'.val)
    (hs : HeadsEq s.val s'.val) :
    HeadsEq (Array.from_slice a s).val (Array.from_slice a' s').val := by
  rw [from_slice_val, from_slice_val, length_eq hs]
  split
  · exact hs
  · exact h

/-- [api-hardening] Writing back through `get_mut(i)` on `to_slice_mut` of two block arrays with
the same heads: nothing written, a block with the same head written, or the borrowed block
with the same byte set (`j`, any position) written. -/
theorem get_mut_back {n : Usize} {a a' : Array Block n} {i : Usize} {o o' : Option Block}
    {back back' : Option Block → Slice Block} (h : HeadsEq a.val a'.val)
    (hp : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Block)
      (Array.to_slice_mut a).1 i = .ok (o, back))
    (hp' : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Block)
      (Array.to_slice_mut a').1 i = .ok (o', back')) :
    HeadsEq (Array.from_slice a (back none)).val (Array.from_slice a' (back' none)).val ∧
    (∀ x x', HeadEq x x' →
      HeadsEq (Array.from_slice a (back (some x))).val (Array.from_slice a' (back' (some x'))).val) ∧
    (∀ x x' y y' (j : Nat) (z : U8), o = some y → o' = some y' → x.val = y.val.set j z →
      x'.val = y'.val.set j z →
      HeadsEq (Array.from_slice a (back (some x))).val (Array.from_slice a' (back' (some x'))).val) := by
  obtain ⟨h1, h2, h3⟩ := slice_get_mut_usize_ok hp
  obtain ⟨h1', h2', h3'⟩ := slice_get_mut_usize_ok hp'
  have hs : (Array.to_slice_mut a).1.val = a.val := by simp [Array.to_slice_mut]
  have hs' : (Array.to_slice_mut a').1.val = a'.val := by simp [Array.to_slice_mut]
  simp only [hs, hs'] at h1 h2 h3 h1' h2' h3'
  refine ⟨from_slice h ?_, fun x x' hx => from_slice h ?_, fun x x' y y' j z hy hy' hx hx' =>
    from_slice h ?_⟩
  · rw [h2, h2']; exact h
  · rw [h3, h3']; exact set _ h hx
  · rw [h3, h3']
    obtain ⟨e, -⟩ := h1 y hy
    obtain ⟨e', -⟩ := h1' y' hy'
    exact set_byte h i.val j z (by rw [hx, e]) (by rw [hx', e'])

/-- [api-hardening] Writing back through `get_mut(a..b)` on `to_slice_mut` of two block arrays
with the same heads: nothing written, or windows with the same heads written. -/
theorem get_mut_range_back {n : Usize} {a a' : Array Block n} {r : core.ops.range.Range Usize}
    {o o' : Option (Slice Block)} {back back' : Option (Slice Block) → Slice Block}
    (h : HeadsEq a.val a'.val)
    (hp : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a).1 r = .ok (o, back))
    (hp' : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a').1 r = .ok (o', back')) :
    HeadsEq (Array.from_slice a (back none)).val (Array.from_slice a' (back' none)).val ∧
    (∀ x x' y y', o = some y → o' = some y' → HeadsEq x.val x'.val →
      HeadsEq (Array.from_slice a (back (some x))).val (Array.from_slice a' (back' (some x'))).val) := by
  obtain ⟨-, h2, h3⟩ := slice_get_mut_range_ok hp
  obtain ⟨-, h2', h3'⟩ := slice_get_mut_range_ok hp'
  have hs : (Array.to_slice_mut a).1.val = a.val := by simp [Array.to_slice_mut]
  have hs' : (Array.to_slice_mut a').1.val = a'.val := by simp [Array.to_slice_mut]
  simp only [hs, hs'] at h2 h3 h2' h3'
  refine ⟨from_slice h ?_, fun x x' y y' hy hy' hx => from_slice h ?_⟩
  · rw [h2, h2']; exact h
  · rw [h3 y x hy, h3' y' x' hy']
    have hl : x.length = x'.length := slice_length_eq hx
    rw [hl]
    split
    · exact setSlice _ h hx
    · exact h

/-- [api-hardening] The windows borrowed by `get_mut(a..b)` from two block arrays with the same
heads have the same heads. -/
theorem get_mut_range_window {n : Usize} {a a' : Array Block n} {r : core.ops.range.Range Usize}
    {x x' : Slice Block} {back back' : Option (Slice Block) → Slice Block}
    (h : HeadsEq a.val a'.val)
    (hp : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a).1 r = .ok (some x, back))
    (hp' : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a').1 r = .ok (some x', back')) :
    HeadsEq x.val x'.val := by
  obtain ⟨h1, -, -⟩ := slice_get_mut_range_ok hp
  obtain ⟨h1', -, -⟩ := slice_get_mut_range_ok hp'
  have hs : (Array.to_slice_mut a).1.val = a.val := by simp [Array.to_slice_mut]
  have hs' : (Array.to_slice_mut a').1.val = a'.val := by simp [Array.to_slice_mut]
  rw [h1 x rfl, h1' x' rfl, hs, hs']
  exact slice _ _ h

/-- [api-hardening] `get_mut_back` composed with `Option.expect_mut`. -/
theorem get_mut_expect_back {n : Usize} {a a' : Array Block n} {i : Usize} {o o' : Option Block}
    {y y' : Block} {msg : Str}
    {back back' : Option Block → Slice Block} {eb eb' : Block → Option Block}
    (h : HeadsEq a.val a'.val)
    (hp : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Block)
      (Array.to_slice_mut a).1 i = .ok (o, back))
    (hp' : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Block)
      (Array.to_slice_mut a').1 i = .ok (o', back'))
    (he : core.option.Option.expect_mut o msg = .ok (y, eb))
    (he' : core.option.Option.expect_mut o' msg = .ok (y', eb')) :
    (∀ x x', HeadEq x x' →
      HeadsEq (Array.from_slice a (back (eb x))).val (Array.from_slice a' (back' (eb' x'))).val) ∧
    (∀ x x' (j : Nat) (z : U8), x.val = y.val.set j z → x'.val = y'.val.set j z →
      HeadsEq (Array.from_slice a (back (eb x))).val (Array.from_slice a' (back' (eb' x'))).val) := by
  obtain ⟨ho, heb⟩ := Ct.Facts.option_expect_mut_ok he
  obtain ⟨ho', heb'⟩ := Ct.Facts.option_expect_mut_ok he'
  dsimp only at ho heb ho' heb'
  refine ⟨fun x x' hx => ?_, fun x x' j z hx hx' => ?_⟩
  · rw [heb, heb']; exact (get_mut_back h hp hp').2.1 x x' hx
  · rw [heb, heb']; exact (get_mut_back h hp hp').2.2 x x' y y' j z ho ho' hx hx'

/-- [api-hardening] `get_mut_range_back` composed with `Option.expect_mut`. -/
theorem get_mut_range_expect_back {n : Usize} {a a' : Array Block n}
    {r : core.ops.range.Range Usize} {o o' : Option (Slice Block)} {y y' : Slice Block} {msg : Str}
    {back back' : Option (Slice Block) → Slice Block} {eb eb' : Slice Block → Option (Slice Block)}
    (h : HeadsEq a.val a'.val)
    (hp : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a).1 r = .ok (o, back))
    (hp' : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a').1 r = .ok (o', back'))
    (he : core.option.Option.expect_mut o msg = .ok (y, eb))
    (he' : core.option.Option.expect_mut o' msg = .ok (y', eb')) :
    ∀ x x', HeadsEq x.val x'.val →
      HeadsEq (Array.from_slice a (back (eb x))).val (Array.from_slice a' (back' (eb' x'))).val := by
  obtain ⟨ho, heb⟩ := Ct.Facts.option_expect_mut_ok he
  obtain ⟨ho', heb'⟩ := Ct.Facts.option_expect_mut_ok he'
  dsimp only at ho heb ho' heb'
  intro x x' hx
  rw [heb, heb']
  exact (get_mut_range_back h hp hp').2 x x' y y' ho ho' hx

/-- [api-hardening] `get_mut_range_window` composed with `Option.expect_mut`. -/
theorem get_mut_range_expect_window {n : Usize} {a a' : Array Block n}
    {r : core.ops.range.Range Usize} {o o' : Option (Slice Block)} {x x' : Slice Block} {msg : Str}
    {back back' : Option (Slice Block) → Slice Block} {eb eb' : Slice Block → Option (Slice Block)}
    (h : HeadsEq a.val a'.val)
    (hp : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a).1 r = .ok (o, back))
    (hp' : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Block)
      (Array.to_slice_mut a').1 r = .ok (o', back'))
    (he : core.option.Option.expect_mut o msg = .ok (x, eb))
    (he' : core.option.Option.expect_mut o' msg = .ok (x', eb')) :
    HeadsEq x.val x'.val := by
  obtain ⟨rfl, -⟩ := Ct.Facts.option_expect_mut_ok he
  obtain ⟨rfl, -⟩ := Ct.Facts.option_expect_mut_ok he'
  exact get_mut_range_window h hp hp'

private def headsFactLookup : Lean.Name → List Lean.Name
  | ``Array.update => [``Ct.Heads.array_update_ok]
  | ``core.array.Array.index_mut => [``Ct.Heads.array_range_index_mut_ok]
  | ``Array.index_mut_usize => [``Ct.Heads.array_index_mut_ok]
  | ``Slice.index_mut_usize => [``Ct.Heads.slice_index_mut_ok]
  | ``Slice.index_usize => [``Ct.Heads.slice_index_ok]
  | ``Array.index_usize => [``Ct.Heads.array_index_ok]
  | ``core.slice.Slice.copy_from_slice => [``Ct.Facts.copy_ok]
  | ``core.slice.Slice.get_mut =>
    [``Ct.Heads.slice_get_mut_usize_ok, ``Ct.Heads.slice_get_mut_range_ok]
  | _ => []

/-- Forward facts on the values of successful primitives: for each hypothesis
`prim args = ok r` about an update, an indexing or a range borrow, add the equation for the
value of `r` (and of its back function). -/
elab "heads_facts" : tactic => Ct.addIndexedFacts `hfact headsFactLookup

/-- Side conditions of `heads_tac`: positions `≥ 16`, indices in bounds. -/
macro "heads_disch" : tactic => `(tactic| first
  | omega
  | (simp; done)
  | (simp; omega)
  | (simp only [List.length_set, and_true]; simp_all [Aeneas.Std.Slice.length]; done)
  | (simp only [List.length_set, and_true]; simp_all [Aeneas.Std.Slice.length]; omega))

/-- Close a goal about heads (of blocks or of lists of blocks) after a lockstep proof: turn
the hypotheses on the primitives into equations for the values, rewrite, and remove the writes
at positions `≥ 16`. -/
macro "heads_core" : tactic => `(tactic| (
  try simp only [Ct.HeadsEq.eq_iff, Ct.HeadEq.eq_iff]
  try simp only [Ct.Leak.erase_prim, Ct.Facts.erase_liftM] at *
  heads_facts
  ct_facts
  try simp only [Aeneas.Std.Slice.set_val_eq, Aeneas.Std.Array.set_val_eq, *]
  try simp only [Aeneas.Std.Array.to_slice_mut, Aeneas.Std.Array.val_to_slice] at *
  try simp (disch := heads_disch) only
    [Ct.head, List.set_set, Ct.Heads.heads_set, Ct.Heads.set_head_self, Ct.Heads.head_set,
      Ct.Heads.head_setSlice, List.set_getElem!_eq, List.length_set, Aeneas.Std.Array.set_val_eq,
      Aeneas.Std.Slice.set_val_eq, *]
  try (simp only [Ct.HeadsEq.eq_iff, Ct.HeadEq.eq_iff, Ct.head, Aeneas.Std.Array.val_to_slice] at *; simp_all; done)))

/-- Sub-slices and their back functions, on blocks with the same heads. -/
theorem slice' {l l' : List Block} (a b : Nat) (h : HeadsEq l l') :
    HeadsEq (l.slice a b) (l'.slice a b) := slice a b h

theorem setSlice' {l l' m m' : List Block} (i : Nat) (h : HeadsEq l l') (hm : HeadsEq m m') :
    HeadsEq (l.setSlice! i m) (l'.setSlice! i m') := setSlice i h hm

/-- Close `HeadsEq` goals on sub-slices (`blocks[0..n]`) and their back functions. -/
macro "heads_range" : tactic => `(tactic| (
  try simp only [Ct.Leak.erase_prim, Ct.Facts.erase_liftM] at *
  heads_facts
  try simp only [Aeneas.Std.Array.to_slice_mut, Aeneas.Std.Array.val_to_slice] at *
  simp only [*]
  first
    | (apply Ct.Heads.slice'; assumption)
    | (apply Ct.Heads.setSlice' <;> assumption)))

/-- [api-hardening] Close `HeadsEq` after writing back through `get_mut(i)` (`get_mut_back`). -/
macro "heads_getmut" : tactic => `(tactic| first
  | exact (Ct.Heads.get_mut_back ‹_› ‹_› ‹_›).1
  | exact (Ct.Heads.get_mut_range_back ‹_› ‹_› ‹_›).1
  | exact Ct.Heads.get_mut_range_window ‹_› ‹_› ‹_›
  | exact Ct.Heads.get_mut_range_expect_window ‹_› ‹_› ‹_› ‹_› ‹_›
  | exact (Ct.Heads.get_mut_range_back ‹_› ‹_› ‹_›).2 _ _ _ _ rfl rfl ‹_›
  | exact Ct.Heads.get_mut_range_expect_back ‹_› ‹_› ‹_› ‹_› ‹_› _ _ ‹_›
  | exact (Ct.Heads.get_mut_back ‹_› ‹_› ‹_›).2.1 _ _ ‹_›
  | exact (Ct.Heads.get_mut_expect_back ‹_› ‹_› ‹_› ‹_› ‹_›).1 _ _ ‹_›
  | (heads_facts; exact (Ct.Heads.get_mut_back ‹_› ‹_› ‹_›).2.2 _ _ _ _ _ _ rfl rfl ‹_› ‹_›)
  | (heads_facts; exact (Ct.Heads.get_mut_expect_back ‹_› ‹_› ‹_› ‹_› ‹_›).2 _ _ _ _ ‹_› ‹_›))

/-- Close a goal `HeadsEq _ _` or `HeadEq _ _` (see `heads_core`), also through the back
function of `to_slice_mut`. -/
macro "heads_tac" : tactic => `(tactic| first
  | (heads_getmut; done)
  | (heads_range; done)
  | (apply Ct.Heads.from_slice <;> heads_core <;> done)
  | (heads_core; done)
  | (try simp only [Ct.Leak.erase_prim, Ct.Facts.erase_liftM] at *
     heads_facts
     simp only [Aeneas.Std.Array.set_val_eq, Aeneas.Std.Slice.set_val_eq, *]
     apply Ct.Heads.set_byte (by assumption) <;> (try simp only [*]) <;> rfl))

/-- `ct_step`, but a nested conditional whose result is an array of blocks is stepped with the
intermediate relation `HeadsEq` (instead of the trivial one), so that the heads are kept. -/
macro "ct_step_h" : tactic => `(tactic| first
  | (with_reducible refine Rel.bind_refl (fun _ _ => ?_))
  | (with_reducible refine Rel.bind (m := Ct.Leak.cond _ _ _) (R := fun (x y : Aeneas.Std.Array Ct.Block _) => Ct.HeadsEq x.val y.val) ?_ (fun _ _ _ => ?_))
  | (with_reducible refine Rel.bind (m := Ct.Leak.matchOpt _ _ _) (R := fun (x y : Aeneas.Std.Array Ct.Block _) => Ct.HeadsEq x.val y.val) ?_ (fun _ _ _ => ?_))
  | (with_reducible refine Rel.bind (m := Ct.Leak.matchOpt _ _ _) (R := fun (x y : _ × Aeneas.Std.Array Ct.Block _) => Ct.HeadsEq x.2.val y.2.val) ?_ (fun _ _ _ => ?_))
  | ct_step)

macro "ct_steps_h" : tactic => `(tactic| repeat' ct_step_h)

end Heads

end Ct
