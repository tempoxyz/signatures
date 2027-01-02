import Release.Wire

namespace MlRelease.Batch

/-- A same-length mutable subslice writeback extends the prefix by exactly
the selected group; the old suffix plays no role. -/
theorem write_group {α : Type} (xs : List α) (f : α → Bool) (out : List Bool)
    (i j : Nat) (hi : i ≤ j) (hj : j ≤ xs.length) (hlen : out.length = xs.length)
    (hp : out.take i = (xs.take i).map f) :
    (out.setSlice! i ((xs.slice i j).map f)).take j = (xs.take j).map f := by
  have hl : ((xs.slice i j).map f).length = j-i := by simp [List.slice]; omega
  have h : (out.take i ++ (xs.slice i j).map f).length = j := by
    rw [List.length_append, List.length_take, hl]; omega
  unfold List.setSlice!
  dsimp only
  rw [min_eq_left (by omega), List.take_length, List.take_append_of_le_length h.ge,
    List.take_of_length_le h.le, hp, ← List.map_append]
  have eq := List.take_append_drop i (xs.take j)
  rw [List.take_take, min_eq_left hi, List.drop_take] at eq
  exact congrArg (List.map f) eq

end MlRelease.Batch

open Aeneas Aeneas.Std Result
namespace MlRelease.Batch

theorem slice_read {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with
    | none => fail Error.arrayOutOfBounds | some x => ok x) = _
  rw [List.getElem?_eq_getElem h]

theorem take_group {α : Type} (s : Slice α) (i j : Usize) (h : i.val ≤ j.val)
    (hj : j.val ≤ s.val.length) :
    ∃ sub, Mono.slice_index_range s ⟨i,j⟩ = ok sub ∧ sub.val = s.val.slice i.val j.val := by
  unfold Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  rw [ite_eq_left (And.intro (show i ≤ j from h) hj)]
  exact ⟨_,rfl,by simp only [Slice.from_val]⟩

theorem take_output (s : Slice Bool) (i j : Usize) (h : i.val ≤ j.val)
    (hj : j.val ≤ s.val.length) :
    ∃ sub back, Mono.slice_index_mut_range s ⟨i,j⟩ = ok (sub,back) ∧
      sub.val.length = j.val-i.val ∧ ∀ v, (back v).val = s.val.setSlice! i.val v.val := by
  unfold Mono.slice_index_mut_range core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  rw [ite_eq_left (And.intro (show i ≤ j from h) hj)]
  refine ⟨_,_,rfl,?_,fun _ => by simp only [Slice.from_val]⟩
  simp [List.slice]; omega

end MlRelease.Batch

namespace MlRelease.Batch

/-- The same invariant works for one-at-a-time range iteration and the
outer loop over groups. The progress measure counts unprocessed entries. -/
theorem run_prefix {α σ : Type} (xs : List α) (f : α → Bool)
    (body : σ → Result (ControlFlow σ (Slice Bool)))
    (st : Usize → Slice Bool → σ)
    (finish : ∀ i out, i.val = xs.length → body (st i out) = ok (.done out))
    (step : ∀ (i : Usize) (out : Slice Bool), i.val < xs.length →
      out.val.length = xs.length → out.val.take i.val = (xs.take i.val).map f →
      ∃ (j : Usize) (next : Slice Bool), body (st i out) = ok (.cont (st j next)) ∧
        i.val < j.val ∧ j.val ≤ xs.length ∧ next.val.length = xs.length ∧
        next.val.take j.val = (xs.take j.val).map f)
    (init : Slice Bool) (hlen : init.val.length = xs.length) :
    ∃ result, loop body (st 0#usize init) = ok result ∧ result.val = xs.map f := by
  have go (n : Nat) (i : Usize) (out : Slice Bool) (hn : xs.length - i.val ≤ n)
      (hi : i.val ≤ xs.length) (hl : out.val.length = xs.length)
      (hp : out.val.take i.val = (xs.take i.val).map f) :
      ∃ result, loop body (st i out) = ok result ∧ result.val = xs.map f := by
    induction n generalizing i out with
    | zero =>
      have e : i.val = xs.length := by omega
      rw [loop.eq_1, finish i out e, bind_ok]
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hp
      exact ⟨_,rfl,hp⟩
    | succ n ih =>
      by_cases h : i.val < xs.length
      · obtain ⟨j,next,eq,lt,le,len,pref⟩ := step i out h hl hp
        rw [loop.eq_1,eq,bind_ok]
        exact ih j next (by omega) le len pref
      · exact ih i out (by omega) hi hl hp
  exact go xs.length 0#usize init (by omega) (by simp) hlen (by simp)

end MlRelease.Batch
