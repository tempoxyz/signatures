import Release.Arithmetic
import Release.Partial

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.algebra module_lattice.algebra ml_dsa.verifying
open ml_dsa.verifying.PrecomputedValuesMlDsa44
namespace MlRelease.Cache
open Wire DecodeStrict
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

abbrev Row4 (α : Type) := Array α 4#usize
abbrev entry {α : Type} (a : Row4 α) (j : Nat) (hj : j < 4) := a.val[j]'(by simp; omega)

/-- Sequential writes preserve each lane until its turn. -/
theorem rows {α : Type} (start : Row4 α) (run : Usize → Row4 α → Result (Row4 α))
    (post : (j : Nat) → j < 4 → α → Prop)
    (stop : ∀ i : Usize, i.val = 4 → ∀ a, run i a = ok a)
    (step : ∀ (i k : Usize) (hi : i.val < 4) (a : Row4 α),
      Mono.range_next_usize ⟨i,4#usize⟩ = ok (some i,⟨k,4#usize⟩) →
      entry a i.val hi = entry start i.val hi →
      ∃ v, run i a = run k (a.set i v) ∧ post i.val hi v) :
    ∃ out, run 0#usize start = ok out ∧ ∀ j hj, post j hj (entry out j hj) := by
  let inv (n : Nat) (a : Row4 α) := ∀ j (hj : j < 4),
    if j < n then post j hj (entry a j hj) else entry a j hj = entry start j hj
  have go (rem : Nat) (i : Usize) (a : Row4 α) (hr : i.val + rem = 4) (ha : inv i.val a) :
      ∃ out, run i a = ok out ∧ inv 4 out := by
    induction rem generalizing i a with
    | zero =>
      have e : i.val = 4 := by omega
      exact ⟨a,stop i e a,e ▸ ha⟩
    | succ n ih =>
      have hi : i.val < 4 := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt i 4#usize hi
      obtain ⟨v,hv,ev⟩ := step i k hi a hk (by simpa using ha i.val hi)
      rw [hv]
      apply ih k _ (by omega)
      intro j hj
      by_cases h : i.val = j
      · subst j
        rw [ite_eq_left (by omega)]
        simpa only [entry, Array.set_val_eq, List.getElem_set_self] using ev
      · simpa only [entry, Array.set_val_eq, List.getElem_set_ne h,
          show (j < k.val) ↔ (j < i.val) by omega] using ha j hj
  obtain ⟨out,ho,eo⟩ := go 4 0#usize start rfl (by simp [inv])
  exact ⟨out,ho,fun j hj => by simpa only [hj,↓reduceIte] using eo j hj⟩

theorem next_some (s : Slice U32) (i : Nat) (xs : List U32) (x : U32)
    (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ =
      ok (some x,⟨s,i+1⟩,fun it v => match v with
        | none => it | some y => {it with slice := it.slice.setAtNat i y}) := by
  have hi : i < s.val.length := by
    have := congrArg List.length h; simp only [List.length_drop,List.length_cons] at this;omega
  rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at h
  rw [← h.1,core.slice.iter.IteratorIterMut.next,dite_eq_left (by simpa [Slice.len] using hi)]
  dsimp only; congr 3
  funext it v; cases v <;> rfl

theorem next_none (s : Slice U32) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (none,⟨s,i⟩,fun it _ => it) := by
  have hi : ¬ i < s.len.val := by
    have := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at this; simp [Slice.len]; omega
  exact dite_eq_right hi

theorem restore (s : Slice U32) (i : Nat) (xs : List U32) (x y : U32)
    (h : s.val.drop i = x :: xs) (t : Slice U32) (ys : List U32)
    (et : t.val = s.val.take (i+1) ++ ys) :
    (t.setAtNat i y).val = s.val.take i ++ y :: ys := by
  have hi : i < s.val.length := by
    have := congrArg List.length h; simp only [List.length_drop,List.length_cons] at this; omega
  have eq : s.val.take (i+1) = s.val.take i ++ [x] := by
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at h
    rw [List.take_succ_eq_append_getElem hi,h.1]
  rw [Slice.setAtNat,Slice.from_val,et,eq,List.append_assoc,List.singleton_append,
    List.set_append_right _ _ (by simp),List.length_take,Nat.min_eq_left (by omega),Nat.sub_self]
  rfl

abbrev Iter := core.slice.iter.IterMut U32
def write (it : Iter) (i : Nat) (x : U32) : Iter := {it with slice := it.slice.setAtNat i x}

def sh (x : U32) := x.wrapping_shl (IScalar.hcast .U32 13#i32)

private theorem shift_loop (s : Slice U32) (xs : List U32) (i : Nat) (h : s.val.drop i = xs)
    (f : Iter → Iter) :
    ∃ t, shift_left_13_loop ⟨s,i⟩ f = ok (f t) ∧ t.slice.val = s.val.take i ++ xs.map sh := by
  induction xs generalizing i f with
  | nil =>
    refine ⟨⟨s,i⟩,?_,?_⟩
    · unfold shift_left_13_loop
      rw [loop.eq_1]; simp [shift_left_13_loop.body,next_none _ _ h]
    · simpa [h] using (List.take_append_drop i s.val).symm
  | cons x xs ih =>
    let g := fun t => f (write t i (sh x))
    obtain ⟨t,he,et⟩ := ih (i+1) (by rw [← List.drop_drop,h];rfl) g
    refine ⟨write t i (sh x),?_,restore _ _ _ _ _ h _ _ et⟩
    have step : shift_left_13_loop ⟨s,i⟩ f = shift_left_13_loop ⟨s,i+1⟩ g := by
      unfold shift_left_13_loop
      rw [loop.eq_1];simp [shift_left_13_loop.body,next_some _ _ _ _ h,lift,ElemBaseField.new,g,sh,write]
    exact step.trans he

theorem shift (a : Polynomial) :
    ∃ b, shift_left_13 a = ok b ∧ b.val = a.val.map sh := by
  obtain ⟨t,ht,et⟩ := shift_loop a.to_slice a.val 0 (by simp) id
  simp only [List.take_zero,List.nil_append] at et
  have el : t.slice.val.length = (256#usize).val := by simp [et]
  refine ⟨Array.from_slice a t.slice,?_,by rw [Array.from_slice_val _ _ el,et]⟩
  rw [shift_left_13,MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    Sponge.bind_pair,Mono.identity_mut,Sponge.bind_pair]
  apply bind_step ht; rfl

private theorem cloneArray {α : Type} {n : Usize} [inst : Mono.MonoClone α]
    (h : inst.clone = fun x => ok x) (a : Array α n) : Mono.ha_clone a = ok a := by
  have cl (l : List α) : Mono.cloneListLen (fun x : α => ok x) l = ok ⟨l,rfl⟩ := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [Mono.cloneListLen,bind_ok,ih,bind_ok]
  simp only [Mono.ha_clone,Mono.MonoClone.clone] at *
  rw [h,cl,bind_ok]
  congr 1
  apply (Array.eq_iff _ _).mpr;exact Array.from_val _ _

theorem clone_poly (a : Polynomial) : Polynomial.Insts.CoreCloneClone.clone a = ok a := by
  rw [Polynomial.Insts.CoreCloneClone.clone,cloneArray (by rfl) a,bind_ok]

end MlRelease.Cache
