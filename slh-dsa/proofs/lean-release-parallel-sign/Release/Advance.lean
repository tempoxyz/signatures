import Release.Fors

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.keccak.backends.Backend
open get_par_f1600_first_block_iter.closure_3.Insts.CoreOpsFunctionFnTupleMutArrayArrayU64117U64Usize
namespace SlhSignRelease.Advance
open Sponge Batch Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Mut := core.slice.iter.IterMut U64

def delta : U64 := U64.wrapping_shl 1#u64 (IScalar.hcast .U32 56#i32)

def update (s y : State) : State :=
  {s with l5 := s.l5 + (1#64 <<< 56), l6 := y.l0, l7 := y.l1}

theorem increment (x : U64) :
    ∃ (it : Mut) (f : Mut → Mut),
      call_loop0_loop0 ⟨(singleton x).to_slice,0⟩ id delta = ok (it,f) ∧
      Array.from_slice (singleton x) (f it).slice = singleton (core.num.U64.wrapping_add x delta) := by
  let s := (singleton x).to_slice
  let f (it : Mut) : Mut := {it with slice := it.slice.setAtNat 0 (core.num.U64.wrapping_add x delta)}
  have e : s.val = [x] := by simp [s,singleton,Array.make]
  have first : call_loop0_loop0.body delta ⟨s,0⟩ id = ok (.cont (⟨s,1⟩,f)) := by
    unfold call_loop0_loop0.body core.slice.iter.IteratorIterMut.next
    rw [dite_eq_left (by simp [Slice.len,e]),bind_ok]
    change Std.bind (lift (core.num.U64.wrapping_add (s[0]'(by simp [e])) delta)) _ = _
    have r : (s[0]'(by simp [e])) = x := by rw [Slice.getElem_Nat_eq _ _ (by simp [e])]; simp only [e];rfl
    erw [r,lift,bind_ok]; rfl
  have done : call_loop0_loop0.body delta ⟨s,1⟩ f = ok (.done (⟨s,1⟩,f)) := by
    unfold call_loop0_loop0.body core.slice.iter.IteratorIterMut.next
    rw [dite_eq_right (by simp [Slice.len,e]),bind_ok]; rfl
  refine ⟨⟨s,1⟩,f,?_,?_⟩
  · unfold call_loop0_loop0
    rw [loop.eq_1]; dsimp only; erw [first,bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
  · apply Std.Array.ext
    simp [f,Array.from_slice,Slice.setAtNat,Slice.from_val,e,singleton,Array.make]

theorem copy_out (s y : State) :
    ∃ (buf : Slice (Array U64 1#usize)) (back : Slice (Array U64 1#usize) → Rows),
      Mono.array_index_mut_range (rateColumns s) ⟨6#usize,8#usize⟩ = ok (buf,back) ∧
      Mono.slice_copy_from_slice buf (firstColumns y).to_slice = ok (firstColumns y).to_slice ∧
      back (firstColumns y).to_slice = rateColumns {s with l6 := y.l0,l7 := y.l1} := by
  change ∃ buf back, Std.bind (Mono.slice_index_mut_range (rateColumns s).to_slice ⟨6#usize,8#usize⟩) _ =
    ok (buf,back) ∧ _ ∧ _
  rw [Mono.slice_index_mut_range, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    ite_eq_left (by simp),bind_pair]
  refine ⟨_,_,rfl,?_,?_⟩
  · rw [Mono.slice_copy_from_slice, core.slice.Slice.copy_from_slice, ite_eq_left (by apply UScalar.eq_of_val_eq; simp [Slice.len,List.slice,Slice.from_val])]
  · apply Std.Array.ext
    simp [Array.from_slice,Slice.from_val,List.setSlice!,rateColumns,firstColumns,Array.make]

theorem first (s : State) (d : Two) :
    get_par_f1600_first_block.closure.as_fn (rateColumns s) d =
      ok (firstColumns (keccakF1600 (clearCapacity s))) := by
  have h := first_block_refines s d
  rw [first_block_6,get_par_f1600_first_block.default,bind_ok] at h
  exact h

theorem round (s : State) (d : Two) (i n : Usize) (hi : i.val < n.val) :
    ∃ j : Usize, call_loop0.body delta get_par_f1600_first_block.closure.as_fn
      ⟨i,n⟩ (rateColumns s) d = ok (.cont (⟨j,n⟩,
        rateColumns (update s (keccakF1600 (clearCapacity s))),
        firstColumns (keccakF1600 (clearCapacity s)))) ∧ j.val = i.val + 1 := by
  let y := keccakF1600 (clearCapacity s)
  let b := rateColumns {s with l6 := y.l0,l7 := y.l1}
  obtain ⟨j,hj,ej⟩ := Wire.range_next_lt i n hi
  obtain ⟨buf,back,hb,hc,eb⟩ := copy_out s y
  obtain ⟨it,f,hf,ef⟩ := increment ⟨s.l5⟩
  have add : Usize.wrapping_add 6#usize 2#usize = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hr : Array.index_mut_usize b 5#usize = ok (singleton (⟨s.l5⟩ : U64),b.set 5#usize) := by
    rw [Array.index_mut_usize, read_element _ _ (by decide), bind_tc_ok]; rfl
  refine ⟨j,?_,ej⟩
  rw [call_loop0.body,hj,bind_pair]; dsimp only
  erw [first,bind_ok,lift,add,bind_ok,hb,bind_pair,lift,bind_ok,
    hc,bind_ok,eb,hr,bind_pair,
    MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,bind_pair,
    Mono.identity_mut,bind_pair,hf,bind_pair]
  dsimp only
  erw [ef]
  rfl

def iterate (f : State → State) (s : State) (k : Nat) : State :=
  (fun a => update a (f a))^[k] s

def rounds := iterate (fun s => keccakF1600 (clearCapacity s))

theorem iter_step (s t : State) (d d' : Two) (i j n : Usize) (out : Rows)
    (h : call_loop0.body delta get_par_f1600_first_block.closure.as_fn
      ⟨i,n⟩ (rateColumns s) d = ok (.cont (⟨j,n⟩,rateColumns t,d')))
    (e : call_loop0 ⟨j,n⟩ (rateColumns t) delta get_par_f1600_first_block.closure.as_fn d' = ok out) :
    call_loop0 ⟨i,n⟩ (rateColumns s) delta get_par_f1600_first_block.closure.as_fn d = ok out := by
  unfold call_loop0 at e ⊢
  rw [loop.eq_1]; dsimp only; rw [h,bind_ok]; exact e

theorem iterate_run (f : State → State)
    (step : ∀ s d (i n : Usize), i.val < n.val →
      ∃ j : Usize, call_loop0.body delta get_par_f1600_first_block.closure.as_fn
      ⟨i,n⟩ (rateColumns s) d = ok (.cont (⟨j,n⟩, rateColumns (update s (f s)),
        firstColumns (f s))) ∧ j.val = i.val + 1)
    (s : State) (d : Two) (i n : Usize) (k : Nat) (h : i.val+k = n.val) :
    call_loop0 ⟨i,n⟩ (rateColumns s) delta get_par_f1600_first_block.closure.as_fn d =
      ok (rateColumns (iterate f s k)) := by
  induction k generalizing s d i with
  | zero =>
    have done : call_loop0.body delta get_par_f1600_first_block.closure.as_fn
        ⟨i,n⟩ (rateColumns s) d = ok (.done (rateColumns s)) := by
      rw [call_loop0.body,Wire.range_next_ge _ _ (by omega),bind_ok];rfl
    unfold call_loop0
    rw [loop.eq_1]; dsimp only; rw [done,bind_ok];rfl
  | succ k ih =>
    obtain ⟨j,hj,ej⟩ := step s d i n (by omega)
    have zz : iterate f s (k+1) = iterate f (update s (f s)) k := Function.iterate_succ_apply _ _ _
    rw [zz]
    exact iter_step s (update s (f s)) d (firstColumns (f s)) i j n _ hj
      (ih (update s (f s)) (firstColumns (f s)) j (by omega))

theorem cast_index (k : U32) (h : k.val ≤ 35) : (UScalar.cast .Usize k).val = k.val := by
  simp only [UScalar.cast,UScalar.val,BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt]; change k.val < _; scalar_tac

theorem initial_digest :
    Mono.array_from_fn_mut 2#usize get_par_f1600_first_block_iter.closure_9.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () =
      ok (firstColumns State.zero) := by
  apply tabulate
  intro i hi
  have hd : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U64 1#usize)) = ok (singleton 0#u64) := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default, Mono.MonoDefault.default]; rfl
  rw [get_par_f1600_first_block_iter.closure_9.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut, hd, bind_ok]
  rcases show i.val = 0 ∨ i.val = 1 by simp at hi; omega with h|h
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq h; rfl
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq h; rfl

theorem advance_refines (s : State) (k : U32) (h : k.val ≤ 15) :
    advance_chains_6 (rateColumns s) k = ok (rateColumns (rounds s k.val)) := by
  let n := UScalar.cast .Usize k
  have en : n.val = k.val := cast_index k (by omega)
  have hc : Mono.try_usize k = ok (.Ok n) := by
    rw [Mono.try_usize,core.num.tryFromUScalar,ite_eq_left (by scalar_tac)]
  have init : Mono.array_from_fn_mut 2#usize
      get_par_f1600_first_block_iter.closure_9.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () =
        ok (firstColumns State.zero) := initial_digest
  have call_eq : call () (rateColumns s,delta,n) = ok (rateColumns (rounds s k.val)) := by
    unfold call
    change Std.bind get_par_f1600_first_block.default _ = _
    rw [get_par_f1600_first_block.default,bind_ok,init,bind_ok,Mono.range_into_iter,bind_ok]
    exact iterate_run (fun s => keccakF1600 (clearCapacity s)) round _ _ _ _ _ (by simp [en])
  rw [advance_chains_6,get_par_f1600_first_block_iter_3.default,bind_ok,lift,bind_ok,
    hc,bind_ok,Mono.result_expect,bind_ok,get_par_f1600_first_block_iter.closure.as_fn_3]
  unfold get_par_f1600_first_block_iter.closure_3.Insts.CoreOpsFunctionFnOnceTupleMutArrayArrayU64117U64Usize.call_once
    get_par_f1600_first_block_iter.closure_3.Insts.CoreOpsFunctionFnMutTupleMutArrayArrayU64117U64Usize.call_mut
  erw [call_eq,bind_ok,bind_ok]
  rfl

end SlhSignRelease.Advance
