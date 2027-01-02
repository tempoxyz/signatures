import Release.Keccak

open Aeneas Aeneas.Std Result slh_dsa_gate_b
open Spec.Keccak
open slh_dsa_gate_b.keccak.backends.Backend
namespace SlhSignRelease

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def singleton {α : Type} (x : α) : Array α 1#usize := Array.make 1#usize [x]

private theorem each_single {α : Type} (x y : α) (f : α → Result α) (h : f x = ok y) :
    Mono.iter_mut_for_each ⟨Array.to_slice (singleton x), 0⟩ f =
      ok ⟨Array.to_slice (singleton y), 1⟩ := by
  unfold Mono.iter_mut_for_each
  simp only [singleton, Array.to_slice, Array.make, Slice.from_val, Array.from_val,
    List.drop_zero, List.foldlM_cons, h, bind_ok, List.foldlM_nil, pure_tc_eq, bind_tc_ok]
  rfl

private theorem each_empty {α : Type} (f : α → Result α) :
    Mono.iter_mut_for_each ⟨Slice.new α, 0⟩ f = ok ⟨Slice.new α, 0⟩ := by
  unfold Mono.iter_mut_for_each
  simp only [Slice.new_val, List.drop_zero, List.foldlM_nil, pure_tc_eq, bind_ok]

theorem par_p1600_single (a : Array U64 25#usize) :
    get_par_p1600.closure.as_fn (singleton a) =
      ok (singleton (words (keccakF1600 (state a)))) := by
  have he := each_single _ _ _ (keccak_soft_refines a)
  unfold get_par_p1600.closure.as_fn
    get_par_p1600.closure.Insts.CoreOpsFunctionFnOnceTupleMutArrayArrayU64251.call_once
    get_par_p1600.closure.Insts.CoreOpsFunctionFnMutTupleMutArrayArrayU64251.call_mut
    get_par_p1600.closure.Insts.CoreOpsFunctionFnTupleMutArrayArrayU64251.call
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600,
    bind_ok]
  change Aeneas.Std.bind (Aeneas.Std.bind
    (Aeneas.Std.bind (Mono.iter_mut_for_each ⟨Array.to_slice (singleton a), 0⟩
      keccak.backends.soft.keccak_p) fun it => ok (Array.from_slice (singleton a) it.slice))
    fun b => ok ((), b)) (fun z => ok z.2) = _
  rw [he, bind_ok, bind_ok, bind_ok]
  rfl

private abbrev Block := Array U64 25#usize

theorem par_slice_single (a : Array U64 25#usize) :
    get_par_p1600_slice.closure.as_fn (Array.to_slice (singleton a)) =
      ok (Array.to_slice (singleton (words (keccakF1600 (state a))))) := by
  have he := each_single _ _ _ (par_p1600_single a)
  have hc (h : 0 < (1#usize).val) :
      List.toArrayChunks 1#usize h [a] = ([singleton a], []) := by
    rw [List.toArrayChunks, dite_eq_right (by simp)]
    rw [List.toArrayChunks]
    rfl
  unfold get_par_p1600_slice.closure.as_fn
    get_par_p1600_slice.closure.Insts.CoreOpsFunctionFnOnceTupleMutSliceArrayU6425.call_once
    get_par_p1600_slice.closure.Insts.CoreOpsFunctionFnMutTupleMutSliceArrayU6425.call_mut
    get_par_p1600_slice.closure.Insts.CoreOpsFunctionFnTupleMutSliceArrayU6425.call
  simp only [get_par_p1600.default, keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600,
    hybrid_array.Array_22ArrayU6425UInt_4UTermB1.slice_as_chunks_mut,
    core.slice.Slice.as_chunks_mut, dite_eq_left (show 0 < (1#usize).val by decide),
    core.slice.Slice.iter_mut, bind_ok]
  have hh : (Array.to_slice (singleton a)).val = [a] := rfl
  simp only [hh, hc]
  let f := get_par_p1600.closure.as_fn
  let g := keccak.backends.soft.keccak_p
  let restore := fun (it : core.slice.iter.IterMut (Array Block 1#usize))
      (tail : core.slice.iter.IterMut Block) =>
    if h : it.slice.length = 1 ∧ tail.slice.length = 0 then
      Slice.from ((it.slice.val.flatMap fun a => a.val) ++ tail.slice.val) (by
        simp only [Slice.length] at h
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h.1
        have ht := List.length_eq_zero_iff.mp h.2
        simp [hx, ht, x.property]; scalar_tac)
    else Array.to_slice (singleton a)
  change Aeneas.Std.bind (Aeneas.Std.bind
    (Aeneas.Std.bind (Mono.iter_mut_for_each ⟨Array.to_slice (singleton (singleton a)), 0⟩ f)
      fun it => Aeneas.Std.bind (Mono.iter_mut_for_each ⟨Slice.new _, 0⟩ g)
        fun tail => ok (restore it tail))
    fun b => ok ((), b)) (fun z => ok z.2) = _
  rw [he, bind_ok, each_empty, bind_ok, bind_ok, bind_ok]
  rfl

theorem tabulate {α β : Type} {n : Usize} (call : α → Usize → Result (β × α))
    (a : α) (out : Array β n)
    (h : ∀ (i : Usize) (hi : i.val < n.val), call a i =
      ok (out.val[i.val]'(by rw [out.property]; exact hi), a)) :
    Mono.array_from_fn_mut n call a = ok out := by
  have hu := core.array.from_fn.spec n (Mono.fn_mut call) a
    (fun _ b => b = a) (fun i y => out.val[i]? = some y) rfl (by
      intro i b hi he
      subst b
      change WP.spec (call a i) _
      rw [h i hi, WP.spec_ok]
      exact ⟨List.getElem?_eq_getElem (by rw [out.property]; exact hi), rfl⟩)
  unfold Mono.array_from_fn_mut
  generalize core.array.from_fn n (Mono.fn_mut call) a = r at hu ⊢
  cases r with
  | ret b =>
    have hb := (WP.spec_ok b).mp hu
    apply congrArg Result.ok
    apply Std.Array.ext
    apply List.ext_getElem
    · rw [b.property, out.property]
    intro j hj ho
    exact Option.some.inj ((hb j hj).symm.trans (List.getElem?_eq_getElem ho))
  | vis e k => exact False.elim ((WP.spec_vis e k).mp hu)
  | div => exact False.elim (WP.spec_div.mp hu)

def columns (a : Array U64 25#usize) : Array (Array U64 1#usize) 25#usize :=
  Array.from (a.val.map singleton) (by simp [a.property])

theorem read_element {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

private theorem bind_step_local {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (h : m = ok a) (g : f a = r) : Aeneas.Std.bind m f = r := by
  rw [h, bind_ok, g]

private theorem from_columns (a : Array U64 25#usize) :
    hybrid_array.from_fn.Array_22ArrayU6425UInt_4UTermB1.from_fn (columns a) =
      ok (singleton a) := by
  unfold hybrid_array.from_fn.Array_22ArrayU6425UInt_4UTermB1.from_fn
  apply bind_step_local (a := a)
  · apply tabulate
    intro i hi
    rw [read_element _ i hi, bind_ok]
    simp only [columns, Array.from_val, List.getElem_map]
    have hr (x : U64) : Array.index_usize (singleton x) 0#usize = ok x := rfl
    rw [hr, bind_ok]
  · rfl

private theorem to_columns (a : Array U64 25#usize) :
    Mono.array_from_fn_mut 25#usize
      get_par_f1600_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
      (singleton a) = ok (columns a) := by
  apply tabulate
  intro i hi
  unfold get_par_f1600_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
    hybrid_array.from_fn.Array_18U64UInt_4UTermB1.from_fn_1
  have hr : Array.index_usize (singleton a) 0#usize = ok a := rfl
  simp only [hr, bind_ok, read_element a i hi, columns, Array.from_val, List.getElem_map]
  rfl

/-- The portable one-column path transposes the state, calls the scalar
permutation through the two extracted closures and transposes back. -/
theorem par_lanes_refines (a : Array U64 25#usize) :
    get_par_f1600_lanes.closure.as_fn (columns a) =
      ok (columns (words (keccakF1600 (state a)))) := by
  unfold get_par_f1600_lanes.closure.as_fn
    get_par_f1600_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleMutArrayArrayU64125.call_once
    get_par_f1600_lanes.closure.Insts.CoreOpsFunctionFnMutTupleMutArrayArrayU64125.call_mut
    get_par_f1600_lanes.closure.Insts.CoreOpsFunctionFnTupleMutArrayArrayU64125.call
  simp only [get_par_f1600_slice.default, get_par_p1600_slice.default, from_columns,
    Mono.ha_as_mut_slice, Array.to_slice_mut, bind_ok]
  let out := words (keccakF1600 (state a))
  change Aeneas.Std.bind (Aeneas.Std.bind
    (Aeneas.Std.bind (get_par_p1600_slice.closure.as_fn (Array.to_slice (singleton a)))
      fun s => Mono.array_from_fn_mut 25#usize
        get_par_f1600_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
        (Array.from_slice (singleton a) s))
    fun b => ok ((), b)) (fun z => ok z.2) = _
  rw [par_slice_single, bind_ok]
  have h : Array.from_slice (singleton a) (Array.to_slice (singleton out)) = singleton out := rfl
  rw [h, to_columns, bind_ok, bind_ok]


def rateColumns (s : State) : Array (Array U64 1#usize) 17#usize :=
  Array.make 17#usize [
    singleton ⟨s.l0⟩, singleton ⟨s.l1⟩, singleton ⟨s.l2⟩, singleton ⟨s.l3⟩,
    singleton ⟨s.l4⟩, singleton ⟨s.l5⟩, singleton ⟨s.l6⟩, singleton ⟨s.l7⟩,
    singleton ⟨s.l8⟩, singleton ⟨s.l9⟩, singleton ⟨s.l10⟩, singleton ⟨s.l11⟩,
    singleton ⟨s.l12⟩, singleton ⟨s.l13⟩, singleton ⟨s.l14⟩, singleton ⟨s.l15⟩,
    singleton ⟨s.l16⟩]

def clearCapacity (s : State) : State :=
  { s with l17 := 0, l18 := 0, l19 := 0, l20 := 0, l21 := 0, l22 := 0, l23 := 0, l24 := 0 }

def firstColumns (s : State) : Array (Array U64 1#usize) 2#usize :=
  Array.make 2#usize [singleton ⟨s.l0⟩, singleton ⟨s.l1⟩]

private theorem zero_columns :
    Mono.array_from_fn_mut 25#usize
      get_par_f1600_first_block.closure_3.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () =
      ok (Array.repeat 25#usize (singleton 0#u64)) := by
  apply tabulate
  intro i hi
  unfold get_par_f1600_first_block.closure_3.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
  have hd : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U64 1#usize)) = ok (singleton 0#u64) := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default, Mono.ha_default, Mono.MonoDefault.default]
    rfl
  rw [hd, bind_ok]
  simp only [Array.repeat_val, List.getElem_replicate]

/-- The 17-word rate, zero capacity, and two-word output of the SHAKE-128s
single-block specialization, for every possible input rate. -/
theorem first_block_refines (s : State) (out : Array (Array U64 1#usize) 2#usize) :
    slh_dsa.hashes.shake.first_block_6 (rateColumns s) out =
      ok (firstColumns (keccakF1600 (clearCapacity s))) := by
  unfold slh_dsa.hashes.shake.first_block_6 get_par_f1600_first_block.default
  rw [bind_ok]
  unfold get_par_f1600_first_block.closure.as_fn
    get_par_f1600_first_block.closure.Insts.CoreOpsFunctionFnOncePairSharedArrayArrayU64117MutArrayArrayU6412.call_once
    get_par_f1600_first_block.closure.Insts.CoreOpsFunctionFnMutPairSharedArrayArrayU64117MutArrayArrayU6412.call_mut
    get_par_f1600_first_block.closure.Insts.CoreOpsFunctionFnPairSharedArrayArrayU64117MutArrayArrayU6412.call
  let z := Array.repeat 25#usize (singleton 0#u64)
  have hf : ∃ buf back, Mono.array_index_mut_range_to z {«end» := 17#usize} = ok (buf, back) ∧
      Mono.slice_copy_from_slice buf (Array.to_slice (rateColumns s)) = ok (Array.to_slice (rateColumns s)) ∧
      back (Array.to_slice (rateColumns s)) = columns (words (clearCapacity s)) := by
    let front := Slice.from (List.replicate 17 (singleton 0#u64))
      (by rw [List.length_replicate]; scalar_tac)
    let put := fun (x : Slice (Array U64 1#usize)) =>
      Slice.from (List.setSlice! (Array.to_slice z).val 0 x.val) (by
        rw [List.length_setSlice!]
        exact (Array.to_slice z).property)
    have hi : Mono.slice_index_mut_range_to (Array.to_slice z) {«end» := 17#usize} =
        ok (front, put) := by
      unfold Mono.slice_index_mut_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      rw [ite_eq_left (by simp [Slice.length, Array.to_slice, Slice.from_val, Array.property])]
      rfl
    refine ⟨front, fun x => Array.from_slice z (put x), ?_, ?_, ?_⟩
    · unfold Mono.array_index_mut_range_to Array.to_slice_mut
      change (Mono.slice_index_mut_range_to (Array.to_slice z) {«end» := 17#usize} >>=
        fun p => ok (p.1, fun x => Array.from_slice z (p.2 x))) = _
      rw [hi, bind_tc_ok]
    · unfold Mono.slice_copy_from_slice core.slice.Slice.copy_from_slice
      rw [ite_eq_left (by apply UScalar.eq_of_val_eq; simp [Slice.len, front, Slice.from_val, Array.to_slice, Array.property])]
    · apply Std.Array.ext
      rw [Array.from_slice_val _ _ (by simp [put, Slice.from_val, Array.to_slice, Array.property])]
      simp only [put, Slice.from_val, z, Array.to_slice, Array.repeat_val, List.setSlice!]
      rfl
  obtain ⟨buf, back, hi, hc, hb⟩ := hf
  have ho (a : State) : Mono.array_index_range_to (columns (words a)) {«end» := 2#usize} =
      ok (Array.to_slice (firstColumns a)) := by
    unfold Mono.array_index_range_to Mono.slice_index_range_to
      core.slice.index.SliceIndexRangeToUsizeSlice.index
    rw [ite_eq_left (by simp [Slice.length, Array.to_slice, Slice.from_val, Array.property])]
    rfl
  have hcopy (a : State) :
      Mono.slice_copy_from_slice (Array.to_slice out) (Array.to_slice (firstColumns a)) =
        ok (Array.to_slice (firstColumns a)) := by
    unfold Mono.slice_copy_from_slice core.slice.Slice.copy_from_slice
    rw [ite_eq_left (by apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, Array.property])]
  have hback (a : State) :
      Array.from_slice out (Array.to_slice (firstColumns a)) = firstColumns a := rfl
  unfold z at hi
  simp only [zero_columns, hi, lift, bind_ok, Array.to_slice_mut, get_par_f1600_lanes.default]
  change Aeneas.Std.bind (Aeneas.Std.bind
    (Aeneas.Std.bind (Mono.slice_copy_from_slice buf (Array.to_slice (rateColumns s)))
      fun input => Aeneas.Std.bind (get_par_f1600_lanes.closure.as_fn (back input))
        fun res => Aeneas.Std.bind (Mono.array_index_range_to res {«end» := 2#usize})
          fun first => Aeneas.Std.bind (Mono.slice_copy_from_slice (Array.to_slice out) first)
            fun digest => ok (Array.from_slice out digest))
    fun b => ok ((), b)) (fun z => ok z.2) = _
  rw [hc, bind_ok, hb, par_lanes_refines, state_words, bind_ok, ho, bind_ok, hcopy, bind_ok,
    hback, bind_ok, bind_ok]

end SlhSignRelease

#print axioms SlhSignRelease.each_single
#print axioms SlhSignRelease.each_empty
#print axioms SlhSignRelease.bind_step_local
#print axioms SlhSignRelease.from_columns
#print axioms SlhSignRelease.to_columns
#print axioms SlhSignRelease.zero_columns
