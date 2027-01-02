import Release.Fors

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhSignRelease.Wots
open Direct Sponge
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

abbrev Iter := core.slice.iter.Iter U16
abbrev Chain := core.iter.adapters.chain.Chain Iter Iter
abbrev Digits := Array U32 35#usize
abbrev Signature := Array Node 35#usize

def pending : Option Iter → List U16
  | none => []
  | some i => i.slice.val.drop i.i

def remaining (c : Chain) := pending c.a ++ pending c.b

theorem pull (it : Iter) :
    ∃ (o : Option U16) (n : Iter), core.slice.iter.IteratorSliceIter.next it = ok (o,n) ∧
      pending (some it) = o.toList ++ pending (some n) ∧ (o = none → pending (some n) = []) := by
  obtain ⟨s,i⟩ := it
  by_cases h : i < s.val.length
  · refine ⟨some s.val[i],⟨s,i+1⟩,iter_next _ _ h,?_,by simp⟩
    exact List.drop_eq_getElem_cons h
  · refine ⟨none,⟨s,i⟩,?_,rfl,?_⟩
    · simp [core.slice.iter.IteratorSliceIter.next,Slice.len,h]
    · intro _; exact List.drop_eq_nil_of_le (Nat.le_of_not_lt h)

theorem next (it : Chain) (h : remaining it ≠ []) :
    ∃ (x : U16) (n : Chain), chainNext it = ok (some x,n) ∧ remaining it = x :: remaining n := by
  obtain ⟨a,b⟩ := it
  unfold chainNext Aeneas.Std.core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
  dsimp only
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (h rfl)
    | some b =>
      obtain ⟨o,n,hn,en,e⟩ := pull b
      cases o with
      | none =>
        rw [e rfl] at en
        exact False.elim (h (by simp only [remaining,en];rfl))
      | some y =>
        refine ⟨y,⟨none,some n⟩,?_,en⟩
        dsimp only; rw [hn,bind_ok]; rfl
  | some a =>
    obtain ⟨o,n,hn,en,he⟩ := pull a
    cases o with
    | some y =>
      refine ⟨y,⟨some n,b⟩,?_,?_⟩
      · dsimp only; rw [hn,bind_ok]; rfl
      · simp only [remaining,en]; rfl
    | none =>
      have ea : pending (some a) = [] := by rw [en,he rfl]; rfl
      cases b with
      | none => exact False.elim (h (by simp only [remaining,ea,List.nil_append];rfl))
      | some b =>
        obtain ⟨o,k,hk,ek,eb⟩ := pull b
        cases o with
        | none => exact False.elim (h (by simp only [remaining,ea,ek,eb rfl];rfl))
        | some y =>
          refine ⟨y,⟨none,some k⟩,?_,?_⟩
          · dsimp only; rw [hn,bind_pair]
            dsimp only
            rw [hk,bind_ok]; rfl
          · simp only [remaining,ea,List.nil_append]; exact ek

def digit : StateT Chain Result U32 := fun it => do
  let (o,it') ← chainNext it
  match o with
  | none => fail .panic
  | some x => ok (UScalar.cast .U32 x,it')

def consVector {n : Nat} (x : U32) (v : Vector U32 n) : Vector U32 (n+1) :=
  (#v[x] ++ v).cast (by omega)

theorem collect (n : Nat) (it : Chain) (h : (remaining it).length = n) :
    ∃ (v : Vector U32 n) (tail : Chain),
      StateT.run (Vector.ofFnM (fun _ : Fin n => digit)) it = ok (v,tail) ∧
      v.toList.map UScalar.val = (remaining it).map UScalar.val := by
  induction n generalizing it with
  | zero =>
    refine ⟨#v[],it,?_,by simp [List.eq_nil_of_length_eq_zero h]⟩
    rw [Vector.ofFnM_zero, StateT.run_pure]; rfl
  | succ n ih =>
    obtain ⟨x,k,hk,ek⟩ := next it (by intro e; simp [e] at h)
    have hd : StateT.run digit it = ok (UScalar.cast .U32 x,k) := by
      change Std.bind (chainNext it) _ = _
      rw [hk,bind_ok];rfl
    obtain ⟨v,tail,hv,ev⟩ := ih k (by rw [ek,List.length_cons] at h;omega)
    refine ⟨(consVector (UScalar.cast .U32 x) v),tail,?_,?_⟩
    · rw [Vector.ofFnM_succ',StateT.run_bind,hd,bind_tc_ok,StateT.run_bind]
      dsimp only
      rw [hv,bind_tc_ok,StateT.run_pure];rfl
    · have hx : (UScalar.cast .U32 x).val = x.val := by
        change (x.bv.setWidth 32).toNat = _
        rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by scalar_tac)]
      simp [consVector,Vector.toList_cast,ek,ev,hx]

theorem starts (it : Chain) (h : (remaining it).length = 35) :
    ∃ (a : Digits) (tail : Chain), startArray it = ok (a,tail) ∧
      a.val.map UScalar.val = (remaining it).map UScalar.val := by
  obtain ⟨v,tail,hv,ev⟩ := collect 35 it h
  refine ⟨Array.from v.toList (by simp),tail,?_,?_⟩
  · unfold startArray
    change Std.bind (StateT.run (Vector.ofFnM (fun _ : Fin 35 => digit)) it) _ = _
    rw [hv,bind_ok];rfl
  · rw [Array.from_val,ev]

end SlhSignRelease.Wots
