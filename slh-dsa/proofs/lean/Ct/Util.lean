import Ct.Funs
import Ct.Heads

/-!
# Constant time: `util.rs` slice helpers

Every helper branches only on bounds checks (the `expect`s and `assert!`s), which depend only on
the slice lengths and the public indices.
-/

open Aeneas Aeneas.Std Ct

namespace Ct.Util

open slhdsa_leak

theorem getElem?_isSome_congr {α β : Type} (s : Slice α) (s' : Slice β) (i : Usize)
    (h : s.length = s'.length) : (s.val[i.val]?).isSome = (s'.val[i.val]?).isSome := by
  simp only [Slice.length] at h
  by_cases hi : i.val < s.val.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl

@[simp] theorem expect_ok {T : Type} (o : Option T) (m : Str) (x : T) :
    Std.core.option.Option.expect o m = Result.ok x ↔ o = some x := by
  cases o <;> simp [Std.core.option.Option.expect, Result.ofOption]

@[simp] theorem expect_mut_ok {T : Type} (o : Option T) (m : Str) (r : T × (T → Option T)) :
    Std.core.option.Option.expect_mut o m = Result.ok r ↔ o = some r.1 ∧ r.2 = some := by
  cases o <;> cases r <;> simp [Std.core.option.Option.expect_mut, eq_comm]

@[ct_rel] theorem option_copied {T : Type} (inst : Aeneas.Std.core.marker.Copy T)
    (o o' : Option T) (h : o.isSome = o'.isSome) :
    Rel (slhdsa_leak.core.option.OptionShared0T.copied inst o) (slhdsa_leak.core.option.OptionShared0T.copied inst o')
      (fun a b => a.isSome = b.isSome) := by
  refine (Rel.prim rfl).mono ?_
  intro a b ⟨ha, hb⟩
  cases o <;> cases o' <;> simp_all [Aeneas.Std.core.option.OptionShared0T.copied]

/-- The branch of `expect` on `s.get(i)` agrees for slices of the same length. -/
macro "ct_get_index" h:term : tactic => `(tactic| (
  rename_i _ _ ho ho'
  simp only [Std.core.slice.Slice.get, Std.core.slice.index.Usize.get, Result.ok.injEq] at ho ho'
  subst ho ho'
  simp only [Slice.getElem?_Usize_eq, List.cons.injEq, and_true, Event.branch.injEq]
  exact getElem?_isSome_congr _ _ _ $h))

@[ct_rel] theorem block (N : Usize) (s s' : Slice U8) (i : Usize) (h : s.length = s'.length) :
    Rel (util.block N s i) (util.block N s' i) (fun _ _ => True) := by
  unfold util.block
  ct_steps

theorem range_back_none {s : Slice U8} {r : core.ops.range.Range Usize} {o : Option (Slice U8)}
    {back : Option (Slice U8) → Slice U8}
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexRangeUsizeSlice U8) s r =
      Result.ok (o, back)) : (back none).val = s.val :=
  (Heads.slice_get_mut_range_ok hp).2.1

theorem range_back_some {s : Slice U8} {r : core.ops.range.Range Usize} {x : Slice U8}
    {back : Option (Slice U8) → Slice U8}
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexRangeUsizeSlice U8) s r =
      Result.ok (some x, back)) (y : Slice U8) :
    (back (some y)).val = s.val ∨ (back (some y)).val = s.val.setSlice! r.start.val y.val := by
  rw [(Heads.slice_get_mut_range_ok hp).2.2 x y rfl]
  split <;> simp

theorem copied_length {p d : Slice U8} {lo : Nat} {s : List U8}
    (h : p.val = d.val ∨ p.val = d.val.setSlice! lo s) : p.length = d.length := by
  rcases h with h | h <;> simp [Slice.length, h]

@[ct_rel] theorem set_block {N : Usize} (d d' : Slice U8) (i : Usize) (src src' : Array U8 N)
    (h : d.length = d'.length) :
    Rel (util.set_block d i src) (util.set_block d' i src') (fun p q => p.length = q.length) := by
  unfold util.set_block
  ct_steps
  ct_facts; ct_facts_get; simp_all

theorem set_length {p d : Slice U8} {i : Nat} {v : U8}
    (h : p.val = d.val ∨ p.val = d.val.set i v) : p.length = d.length := by
  rcases h with h | h <;> simp [Slice.length, h]

end Ct.Util
