import Release.Keccak

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open Spec.Keccak
open ml_dsa_gate_a.keccak.backends.Backend
namespace MlRelease

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def singleton {α : Type} (x : α) : Array α 1#usize := Array.make 1#usize [x]

private theorem each_single {α : Type} (x y : α) (f : α → Result α) (h : f x = ok y) :
    Mono.iter_mut_for_each ⟨Array.to_slice (singleton x), 0⟩ f =
      ok ⟨Array.to_slice (singleton y), 1⟩ := by
  unfold Mono.iter_mut_for_each
  simp only [singleton, Array.to_slice, Array.make, Slice.from_val, Array.from_val,
    List.drop_zero, List.foldlM_cons, h, bind_tc_ok, List.foldlM_nil, pure_tc_eq, bind_ok]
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
    hybrid_array.Array_66ArrayU6425UInt_11UTermB1.slice_as_chunks_mut,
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
    hybrid_array.from_fn.Array_66ArrayU6425UInt_11UTermB1.from_fn (columns a) =
      ok (singleton a) := by
  unfold hybrid_array.from_fn.Array_66ArrayU6425UInt_11UTermB1.from_fn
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
    hybrid_array.from_fn.Array_58U64UInt_11UTermB1.from_fn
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

end MlRelease
