import Release.Climb
import Release.Base

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.fors.ForsParams.fors_pk_from_sig
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease.Recovery
open Direct Batch Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def secrets (fs : Forest) : Roots :=
  Array.from (fs.val.map slh_dsa.fors.ForsMTSig.sk) (by simp)

theorem gather (fs : Forest) :
    hybrid_array.from_fn.Array_9ArrayU816UInt_12UInt_7UInt_8UInt_4UTermB1B1B1B0.from_fn fs =
      ok (secrets fs) := by
  unfold hybrid_array.from_fn.Array_9ArrayU816UInt_12UInt_7UInt_8UInt_4UTermB1B1B1B0.from_fn
  apply tabulate
  intro i hi
  erw [read_element fs i hi,bind_ok]
  simp only [secrets, Array.from_val, List.getElem_map]

theorem leaves (s : Suite) (seed : Bytes) (hs : Prepared s seed) (base : Tree)
    (idx : Indices) (fs : Forest) :
    ∃ out, f_many s {base with tree_height := ⟨0#u32⟩} idx (secrets fs).to_slice = ok out ∧
      Nodes seed base fs idx 0 (Array.from_slice (secrets fs) out) := by
  obtain ⟨out,ho,hl,he⟩ := f_many_refines s seed hs {base with tree_height := ⟨0#u32⟩} idx
    (secrets fs).to_slice (by simp)
  have ol : out.val.length = 14 := by simpa using hl
  refine ⟨out,ho,?_⟩
  intro i hi
  have eq := he i (by simp;omega) (by omega)
  simp only [secrets, Array.val_to_slice, Array.from_val, List.getElem_map, fValue, leaf,
    List.getElem?_eq_getElem (by simp;omega : i < idx.val.length)] at eq
  simp only [Split.bytes, Array.from_slice_val _ _ (show out.val.length = (14#usize).val from ol), eq]
  rfl

theorem range32 (i n : U32) (h : i.val < n.val) :
    ∃ j : U32, Mono.range_next_u32 ⟨i,n⟩ = ok (some i,⟨j,n⟩) ∧
      j.val = i.val + 1 ∧ U32.wrapping_add i 1#u32 = j := by
  obtain ⟨j,hj,ej⟩ := success (r := i + 1#u32) (p := fun j : U32 => j.val = i.val+1)
    (by step; omega)
  refine ⟨j,?_,ej,?_⟩
  · rw [Mono.range_next_u32,ite_eq_left (show i < n from h),hj,bind_ok]
  · apply UScalar.eq_of_val_eq
    rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac),ej]; rfl

theorem levels (s : Suite) (seed : Bytes) (hs : Prepared s seed) (base : Tree)
    (idx : Indices) (fs : Forest) (roots : Roots) (hr : Nodes seed base fs idx 0 roots) :
    ∃ (u : zerocopy.byteorder.U32) (out : Roots),
      default_loop ⟨0#u32,12#u32⟩ s fs base.layer_adrs base.tree_adrs_high base.tree_adrs_low
        base.type_const base.key_pair_adrs ⟨0#u32⟩ base.tree_index idx roots = ok (u,out) ∧
      Nodes seed base fs idx 12 out := by
  let body := default_loop.body s fs base.layer_adrs base.tree_adrs_high base.tree_adrs_low
    base.type_const base.key_pair_adrs base.tree_index idx
  have go (n : Nat) (j : U32) (u : zerocopy.byteorder.U32) (r : Roots)
      (hj : j.val + n = 12) (h : Nodes seed base fs idx j.val r) :
      ∃ (v : zerocopy.byteorder.U32) (out : Roots),
        loop (fun (it,k,a) => body it k a) (⟨j,12#u32⟩,u,r) = ok (v,out) ∧
        Nodes seed base fs idx 12 out := by
    induction n generalizing j u r with
    | zero =>
      have ej : j.val = 12 := by omega
      rw [ej] at h
      have done : body ⟨j,12#u32⟩ u r = ok (.done (u,r)) := by
        unfold body
        rw [default_loop.body,Mono.range_next_u32,
          ite_eq_right (show ¬j < 12#u32 by change ¬j.val < 12;omega),bind_ok]; rfl
      refine ⟨u,r,?_,h⟩
      rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
    | succ n ih =>
      have lt : j.val < 12 := by omega
      obtain ⟨k,hk,ek,ak⟩ := range32 j 12#u32 lt
      let ft := {base with tree_height := ⟨U32.wrapping_add j 1#u32⟩}
      obtain ⟨buf,hb,hl,he⟩ := h_many_refines s seed hs ft idx j fs lt r.to_slice (by simp)
      let next := Array.from_slice r buf
      have hn : Nodes seed base fs idx k.val next := by
        rw [ek]
        intro i hi
        have eq := he i (by simp;omega) (by simp at hl;omega)
        simp only [Array.val_to_slice] at eq
        have len : buf.val.length = (14#usize).val := by simp at hl; exact hl
        simp only [next,Split.bytes, Array.from_slice_val _ _ len,eq]
        exact step_node seed base fs idx j lt r h i hi
      have step : body ⟨j,12#u32⟩ u r = ok (.cont (⟨k,12#u32⟩,⟨k⟩,next)) := by
        unfold body
        rw [default_loop.body,hk,bind_pair]
        dsimp only
        rw [lift,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
          Mono.ha_as_mut_slice,Array.to_slice_mut,bind_pair]
        erw [hb,bind_ok,ak]
      obtain ⟨v,out,ho,eo⟩ := ih k ⟨k⟩ next (by omega) hn
      refine ⟨v,out,?_,eo⟩
      rw [loop.eq_1]; dsimp only; rw [step,bind_ok]; exact ho
  exact go 12 0#u32 ⟨0#u32⟩ roots rfl hr

end SlhSignRelease.Recovery
