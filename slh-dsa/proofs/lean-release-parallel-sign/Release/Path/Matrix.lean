import Release.Path.Site

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhSignRelease.Path
open Direct Sponge
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def prefixOf {α : Type} (s : Slice α) (n : Usize) : Slice α :=
  Slice.from (s.val.take n.val) (by scalar_tac)

theorem prefix_read {α : Type} (s : Slice α) (n : Usize) (h : n.val ≤ s.val.length) :
    Mono.slice_index_range_to s ⟨n⟩ = ok (prefixOf s n) := by
  rw [Mono.slice_index_range_to,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    ite_eq_left (by simp [Slice.length,h])]
  apply congrArg Result.ok
  apply Slice.ext
  simp [prefixOf,List.slice]

theorem prefix_mut {α : Type} (s : Slice α) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ f, Mono.slice_index_mut_range_to s ⟨n⟩ = ok (prefixOf s n,f) ∧
      ∀ t : Slice α, t.val.length = n.val → (f t).val.length = s.val.length ∧ prefixOf (f t) n = t := by
  rw [Mono.slice_index_mut_range_to,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    ite_eq_left (by simp [Slice.length,h])]
  refine ⟨fun t => s.setSlice! 0 t.val,?_,?_⟩
  · apply congrArg Result.ok
    apply Prod.ext
    · apply Slice.ext; simp [List.slice,prefixOf]
    · rfl
  · intro t ht
    constructor
    · simp [Slice.setSlice!]
    apply Slice.ext
    simp [prefixOf,Slice.setSlice!,List.setSlice!,ht,Nat.min_eq_left h]

def counters (v : U32) (n : Usize) := prefixOf (flatten (digits v)) n

theorem counters_eq (v : U32) (n : Usize) (hn : n.val ≤ 280) :
    (counters v n).val = List.replicate n.val v := by
  rw [counters,prefixOf,Slice.from_val,all_digits,List.take_replicate,Nat.min_eq_left hn]

def inputs (n : Usize) := prefixOf (flatten blankMatrix) n

theorem input_len (n : Usize) (hn : n.val ≤ 280) : (inputs n).val.length = n.val := by
  simp [inputs,prefixOf,flatten_rows,hn]

/-- The indexed batch writes only 245 of the 280 matrix entries. Reading a
    completed row never observes the unused tail. -/
theorem group_rows (n count : Usize) (hn : n.val = 35 * count.val) (a : Matrix)
    (s t : Slice Node) (hs : s.val.length = 280) (ht : prefixOf s n = t)
    (j : Nat) (hj : j < count.val) (hc : count.val ≤ 8)
    (v : Nat → Bytes) (hv : ∀ i (hi : i < t.val.length), Split.bytes t.val[i] = v i) :
    ((prefixOf (restore a s).to_slice count).val[j]'(by simp [prefixOf];omega)).val.flatMap Split.bytes =
      (List.range 35).flatMap fun k => v (35*j+k) := by
  subst t
  let r := ((restore a s).val[j]'(by simp;omega))
  have e : r.val = (List.range 35).map fun k => r.val[k]?.getD (Array.repeat 16#usize 0#u8) := by
    apply List.ext_getElem
    · simp
    intro i hi _
    simp only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi,Option.getD_some]
  simp only [prefixOf,Slice.from_val,List.getElem_take,Array.val_to_slice]
  change r.val.flatMap _ = _
  rw [e,List.flatMap_map]
  apply List.flatMap_congr
  intro k hk
  have h := List.mem_range.mp hk
  have f := hv (35*j+k) (by simp [prefixOf,hs];omega)
  simp only [prefixOf,Slice.from_val,List.getElem_take] at f
  simp only [List.getElem?_eq_getElem (show k < r.val.length by simp [h]),Option.getD_some]
  simp only [r,restore_row a s hs j (by omega),List.getElem_take,List.getElem_drop]
  exact f

end SlhSignRelease.Path
