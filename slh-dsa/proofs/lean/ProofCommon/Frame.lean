import Aeneas

/-!
# Opaque range-modification frame predicate

Sealed frame predicate `ModifiesRange a b lo hi` stating that list `b` has the same length as
`a` and agrees with `a` at every index outside `[lo, hi)`. Marked `@[irreducible]` so
downstream constant-time and SIMD wrapper proofs reason through the composition and projection
lemmas below without unfolding list-slice internals.
-/

open Aeneas Aeneas.Std

namespace ProofCommon.Frame

/-- `b` has the same length as `a` and agrees with `a` at every index outside `[lo, hi)`. -/
@[irreducible] def ModifiesRange {α : Type u} (a b : List α) (lo hi : Nat) : Prop :=
  a.length = b.length ∧ ∀ i, i < lo ∨ hi ≤ i → b[i]? = a[i]?

theorem ModifiesRange.intro {α : Type u} {a b : List α} {lo hi : Nat}
    (hlen : a.length = b.length) (h : ∀ i, i < lo ∨ hi ≤ i → b[i]? = a[i]?) :
    ModifiesRange a b lo hi := by
  unfold ModifiesRange
  exact ⟨hlen, h⟩

theorem ModifiesRange.length_eq {α : Type u} {a b : List α} {lo hi : Nat}
    (h : ModifiesRange a b lo hi) : a.length = b.length := by
  unfold ModifiesRange at h
  exact h.1

theorem ModifiesRange.getElem?_eq_of_lt {α : Type u} {a b : List α} {lo hi i : Nat}
    (h : ModifiesRange a b lo hi) (hi_lt : i < lo) : b[i]? = a[i]? := by
  unfold ModifiesRange at h
  exact h.2 i (.inl hi_lt)

theorem ModifiesRange.getElem?_eq_of_ge {α : Type u} {a b : List α} {lo hi i : Nat}
    (h : ModifiesRange a b lo hi) (hi_ge : hi ≤ i) : b[i]? = a[i]? := by
  unfold ModifiesRange at h
  exact h.2 i (.inr hi_ge)

theorem ModifiesRange.refl {α : Type u} (a : List α) (lo hi : Nat) :
    ModifiesRange a a lo hi := by
  unfold ModifiesRange
  exact ⟨rfl, fun _ _ => rfl⟩

theorem ModifiesRange.symm {α : Type u} {a b : List α} {lo hi : Nat}
    (h : ModifiesRange a b lo hi) : ModifiesRange b a lo hi := by
  unfold ModifiesRange at *
  exact ⟨h.1.symm, fun i hi' => (h.2 i hi').symm⟩

theorem ModifiesRange.trans {α : Type u} {a b c : List α} {lo hi : Nat}
    (h1 : ModifiesRange a b lo hi) (h2 : ModifiesRange b c lo hi) :
    ModifiesRange a c lo hi := by
  unfold ModifiesRange at *
  exact ⟨h1.1.trans h2.1, fun i hi' => (h2.2 i hi').trans (h1.2 i hi')⟩

theorem ModifiesRange.widen {α : Type u} {a b : List α} {lo lo' hi hi' : Nat}
    (h : ModifiesRange a b lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    ModifiesRange a b lo' hi' := by
  unfold ModifiesRange at *
  refine ⟨h.1, fun i hi' => h.2 i ?_⟩
  rcases hi' with hlt | hge
  · exact .inl (Nat.lt_of_lt_of_le hlt hlo)
  · exact .inr (Nat.le_trans hhi hge)

theorem ModifiesRange.union {α : Type u} {a b c : List α} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : ModifiesRange a b lo1 hi1) (h2 : ModifiesRange b c lo2 hi2) :
    ModifiesRange a c (min lo1 lo2) (max hi1 hi2) :=
  (h1.widen (Nat.min_le_left _ _) (Nat.le_max_left _ _)).trans
    (h2.widen (Nat.min_le_right _ _) (Nat.le_max_right _ _))

theorem ModifiesRange.take_eq_of_le {α : Type u} {a b : List α} {lo hi k : Nat}
    (h : ModifiesRange a b lo hi) (hk : k ≤ lo) :
    b.take k = a.take k := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  · exact h.getElem?_eq_of_lt (Nat.lt_of_lt_of_le ‹i < k› hk)
  · rfl

theorem ModifiesRange.of_set {α : Type u} (a : List α) (i : Nat) (x : α) :
    ModifiesRange a (a.set i x) i (i + 1) := by
  refine ModifiesRange.intro (by simp) (fun j hj => ?_)
  have hne : i ≠ j := by omega
  simp [hne]

theorem ModifiesRange.of_setSlice! {α : Type u} (a s : List α) (lo : Nat) :
    ModifiesRange a (a.setSlice! lo s) lo (lo + s.length) := by
  refine ModifiesRange.intro (by simp) (fun j hj => ?_)
  rcases hj with hlt | hge
  · exact List.setSlice!_getElem?_prefix a s lo j hlt
  · simp only [List.setSlice!]
    by_cases hlo : lo ≤ a.length
    · set k := min s.length (a.length - lo)
      have hlen1 : (a.take lo).length = lo := by simp [List.length_take, hlo]
      have hlen2 : (s.take k).length = k := by simp [List.length_take]; omega
      have hlen12 : (a.take lo ++ s.take k).length = lo + k := by simp [hlen1, hlen2]
      have hk_le : lo + k ≤ j := by omega
      rw [List.append_assoc, List.getElem?_append_right (by simp [hlen1]; omega)]
      rw [List.getElem?_append_right (by simp [hlen2]; omega)]
      simp only [List.getElem?_drop, hlen1, hlen2]
      congr 1
      omega
    · have hk : min s.length (a.length - lo) = 0 := by omega
      have htake : a.take lo = a := List.take_of_length_le (by omega)
      have hdrop : a.drop lo = [] := List.drop_eq_nil_of_le (by omega)
      simp [hk, htake, hdrop]

theorem ModifiesRange.of_ite_setSlice! {α : Type u} (c : Prop) [Decidable c]
    (a s : List α) (lo : Nat) :
    ModifiesRange a (if c then a.setSlice! lo s else a) lo (lo + s.length) := by
  split
  · exact ModifiesRange.of_setSlice! a s lo
  · exact ModifiesRange.refl a lo (lo + s.length)

theorem take_setSlice!_append {α : Type u} (x s : List α) (i : Nat)
    (h : i + s.length ≤ x.length) :
    (x.setSlice! i s).take (i + s.length) = x.take i ++ s := by
  simp only [List.setSlice!, min_eq_left (by omega : s.length ≤ x.length - i), List.take_length]
  have he : i + s.length = (x.take i ++ s).length := by
    simp [List.length_take, min_eq_left (by omega : i ≤ x.length)]
  rw [he, List.take_append_length]

theorem take_setSlice!_chunk {α : Type u} {n k : Usize} (x : Array α n) (a : Array α k)
    (i j : Nat) (he : i + k.val = j) (hj : j ≤ n.val) :
    (x.val.setSlice! i a.val).take j = x.val.take i ++ a.val := by
  have ha : a.val.length = k.val := by scalar_tac
  have hx : x.val.length = n.val := by scalar_tac
  have eqn : j = i + a.val.length := by omega
  exact eqn ▸ take_setSlice!_append x.val a.val i (by omega)

end ProofCommon.Frame
