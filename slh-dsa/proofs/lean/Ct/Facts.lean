import Ct.Leak

/-! Inversion facts about successful Aeneas primitives (lengths of their results), used to
carry "equal length" through the relational proofs. -/

open Aeneas Aeneas.Std

namespace Ct.Facts

theorem push_ok {α : Type u} {v : alloc.vec.Vec α} {x : α} {a : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = Result.ok a) : a.length = v.length + 1 := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; simp [alloc.vec.Vec.length]
  · simp at h

theorem extend_ok {α : Type u} {c : core.clone.Clone α} {v : alloc.vec.Vec α} {s : Slice α}
    {a : alloc.vec.Vec α}
    (h : alloc.vec.Vec.extend_from_slice c v s = Result.ok a) : a.length = v.length + s.length := by
  simp only [alloc.vec.Vec.extend_from_slice] at h
  split at h
  · rw [Aeneas.Std.bind_tc_eq, bind_eq_ok] at h
    obtain ⟨l, -, hl⟩ := h
    simp only [Result.ok.injEq] at hl; subst hl
    simp [alloc.vec.Vec.length, l.property]
  · simp at h

theorem copy_ok {α : Type u} {c : core.marker.Copy α} {s src a : Slice α}
    (h : core.slice.Slice.copy_from_slice c s src = Result.ok a) :
    a = src ∧ s.length = src.length := by
  simp only [core.slice.Slice.copy_from_slice] at h
  split at h
  · simp only [Result.ok.injEq] at h
    rename_i hl
    refine ⟨h.symm, ?_⟩
    have := congrArg UScalar.val hl
    simpa [Slice.len_val] using this
  · simp at h

/-! [api-hardening] The panic-free accessors `get`/`get_mut`: whether the result is `some` is
decided by the bounds (public), and its length by the range. -/

theorem get_usize_ok {α : Type u} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = Result.ok o) :
    o.isSome = decide (i.val < s.length) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, Result.ok.injEq] at h
  subst h
  by_cases hi : i.val < s.length
  · simp [hi, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by simpa [Slice.length] using hi)]
  · simp [hi, Slice.getElem?_Usize_eq, List.getElem?_eq_none (by simp [Slice.length] at hi; omega)]

theorem get_range_ok {α : Type u} {s : Slice α} {r : core.ops.range.Range Usize} {o : Option (Slice α)}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α) s r = Result.ok o) :
    o.isSome = decide (r.start.val ≤ r.end.val ∧ r.end.val ≤ s.length) ∧
      ∀ a, o = some a → a.length = r.end.val - r.start.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    rename_i hc
    simp only [UScalar.le_equiv] at hc
    refine ⟨by simp [hc], fun a ha => ?_⟩
    simp only [Option.some.injEq] at ha; subst ha
    simp [Slice.length, List.slice_length] at hc ⊢
    omega
  · simp only [Result.ok.injEq] at h; subst h
    rename_i hc
    simp only [UScalar.le_equiv] at hc
    simp [hc]

theorem get_range_from_ok {α : Type u} {s : Slice α} {r : core.ops.range.RangeFrom Usize}
    {o : Option (Slice α)}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice α) s r = Result.ok o) :
    o.isSome = decide (r.start.val ≤ s.length) ∧
      ∀ a, o = some a → a.length = s.length - r.start.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    rename_i hc
    refine ⟨by simp [hc], fun a ha => ?_⟩
    simp only [Option.some.injEq] at ha; subst ha
    simp [Slice.drop, Slice.length]
  · simp only [Result.ok.injEq] at h; subst h
    rename_i hc
    simp [hc]

theorem get_mut_range_ok {α : Type u} {s : Slice α} {r : core.ops.range.Range Usize}
    {p : Option (Slice α) × (Option (Slice α) → Slice α)}
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s r = Result.ok p) :
    p.1.isSome = decide (r.start.val ≤ r.end.val ∧ r.end.val ≤ s.length) ∧
      (∀ a, p.1 = some a → a.length = r.end.val - r.start.val) ∧
      ∀ o, (p.2 o).length = s.length := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    rename_i hc
    simp only [UScalar.le_equiv] at hc
    refine ⟨by simp [hc], fun a ha => ?_, fun o => ?_⟩
    · simp only [Option.some.injEq] at ha; subst ha
      simp [Slice.length, List.slice_length] at hc ⊢
      omega
    · rcases o with _ | o
      · rfl
      · dsimp only; split <;> simp [Slice.length]
  · simp only [Result.ok.injEq] at h; subst h
    rename_i hc
    simp only [UScalar.le_equiv] at hc
    exact ⟨by simp [hc], by simp, fun _ => rfl⟩

theorem get_mut_usize_ok {α : Type u} {s : Slice α} {i : Usize}
    {p : Option α × (Option α → Slice α)}
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) s i = Result.ok p) :
    p.1.isSome = decide (i.val < s.length) ∧ ∀ o, (p.2 o).length = s.length := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Result.ok.injEq] at h
  subst h
  refine ⟨?_, fun o => ?_⟩
  · by_cases hi : i.val < s.length
    · simp [hi, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by simpa [Slice.length] using hi)]
    · simp [hi, Slice.getElem?_Usize_eq, List.getElem?_eq_none (by simp [Slice.length] at hi; omega)]
  · simp [Slice.length, Slice.set_opt]

theorem option_expect_ok {α : Type u} {o : Option α} {msg : Str} {a : α}
    (h : core.option.Option.expect o msg = Result.ok a) :
    o = some a := by
  cases o with
  | none => simp [core.option.Option.expect, Result.ofOption] at h
  | some x => simp [core.option.Option.expect, Result.ofOption] at h; subst h; rfl

theorem option_expect_mut_ok {α : Type u} {o : Option α} {msg : Str} {p : α × (α → Option α)}
    (h : core.option.Option.expect_mut o msg = Result.ok p) :
    o = some p.1 ∧ ∀ y, p.2 y = some y := by
  cases o with
  | none => simp [core.option.Option.expect_mut] at h
  | some x =>
    simp only [core.option.Option.expect_mut, Result.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ => rfl⟩

theorem range_ok {α : Type u} {s a : Slice α} {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s r =
      Result.ok a) :
    a.length = r.end.val - r.start.val ∧ r.end.val ≤ s.length := by
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    rename_i hc
    simp only [UScalar.le_equiv] at hc
    simp [Slice.length, List.slice_length] at hc ⊢
    omega
  · simp at h

theorem slice_index_mut_ok {α : Type u} {s : Slice α} {i : Usize} {x : α} {back : α → Slice α}
    (h : Slice.index_mut_usize s i = Result.ok (x, back)) : ∀ y, (back y).length = s.length := by
  simp only [Slice.index_mut_usize, Aeneas.Std.bind_tc_eq, bind_eq_ok] at h
  obtain ⟨_, -, h⟩ := h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  intro y; exact Slice.set_length s i y

theorem array_range_index_mut_ok {α : Type u} {N : Usize} {a : Array α N}
    {r : core.ops.range.Range Usize} {s : Slice α} {back : Slice α → Array α N}
    (h : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a r =
        Result.ok (s, back)) :
    s.length = r.end.val - r.start.val := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut, Aeneas.Std.bind_tc_eq] at h
  split at h
  · rw [bind_ok] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rename_i hc
    simp only [UScalar.le_equiv] at hc
    simp [Slice.length, List.slice_length, Array.to_slice] at hc ⊢
    omega
  · simp at h

theorem array_range_index_ok {α : Type u} {N : Usize} {a : Array α N}
    {r : core.ops.range.Range Usize} {s : Slice α}
    (h : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a r =
        Result.ok s) :
    s.length = r.end.val - r.start.val := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice] at h
  exact (range_ok h).1

theorem slice_len_congr {α : Type u} {β : Type v} {s : Slice α} {s' : Slice β}
    (h : s.length = s'.length) : s.len = s'.len := by
  apply UScalar.eq_of_val_eq; simp [h]

theorem vec_len_congr {α : Type u} {β : Type v} {s : alloc.vec.Vec α} {s' : alloc.vec.Vec β}
    (h : s.length = s'.length) : s.len = s'.len := by
  apply UScalar.eq_of_val_eq; simp [h]

@[simp] theorem deref_length {α : Type u} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).length = v.length := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.length, Slice.length, alloc.vec.Vec.val]

theorem erase_liftM {α : Type} (r : Result α) : (liftM r : Ct.Leak α).erase = r :=
  Ct.Leak.erase_lift r

theorem liftM_run_ok {α : Type} {r : Result α} {a : α} (h : r = Result.ok a) :
    (liftM r : Ct.Leak α).run = Result.ok (a, []) := by
  show (Ct.Leak.prim [] r).run = _
  rw [Ct.Leak.run_prim, h, bind_ok]

end Ct.Facts
