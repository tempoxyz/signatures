import MlReleaseAvx2.Round

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open keccak.backends.x86.times4 Lanes.Insts
namespace MlReleaseAvx2.Keccak
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

abbrev Pair := Array Reg 2#usize

private theorem empty_next {α : Type} (it : core.slice.iter.Iter α)
    (h : it.slice.val.drop it.i = []) :
    core.slice.iter.IteratorSliceIter.next it = ok (none,it) := by
  have hge : ¬ it.i < it.slice.len.val := by
    have h' := List.drop_eq_nil_iff.mp h
    simpa [Slice.len] using (Nat.not_lt.mpr h')
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right hge]

private theorem pair_rounds (h : Features) (sse : target_feature_enabled "sse2" = true)
    (xs : List Pair) (it : core.slice.iter.Iter Pair) (s : States) (cs : List (BitVec 64))
    (hit : it.slice.val.drop it.i = xs)
    (hc : (xs.flatMap fun a => a.val) = cs.map (fun c => pack fun _ => c)) :
    permute_loop0 it (registers s) =
      ok (registers fun k => cs.foldl Spec.Keccak.round (s k)) := by
  induction xs generalizing it s cs with
  | nil =>
    have e : cs = [] := by simpa using (congrArg List.length hc.symm)
    subst cs
    unfold permute_loop0
    rw [loop.eq_1]; simp [permute_loop0.body,empty_next it hit]
  | cons a xs ih =>
    have hi : it.i < it.slice.val.length := by
      have hh := congrArg List.length hit
      simp only [List.length_drop,List.length_cons] at hh; omega
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at hit
    let it' := {it with i := it.i + 1}
    have hn : core.slice.iter.IteratorSliceIter.next it = ok (some a,it') := by
      have hl : it.i < it.slice.len.val := by simpa [Slice.len] using hi
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left hl,← hit.1]; rfl
    have len : a.val.length = 2 := a.property
    have cl := congrArg List.length hc
    simp only [List.flatMap_cons,List.length_append,len,List.length_map] at cl
    match cs with
    | [] => simp at cl
    | [_] => simp at cl; omega
    | c :: d :: cs =>
      have eq : a = Array.make 2#usize [pack fun _ => c, pack fun _ => d] := by
        apply Std.Array.ext
        have eq := congrArg (List.take a.val.length) hc
        rw [List.flatMap_cons, List.take_left] at eq
        rw [len] at eq
        simpa using eq
      rw [List.flatMap_cons,eq,Array.make_val] at hc
      simp only [List.cons_append,List.nil_append,List.map_cons,List.cons.injEq,true_and] at hc
      let s' := fun k => Spec.Keccak.round (Spec.Keccak.round (s k) c) d
      have step : permute_loop0.body it (registers s) = ok (.cont (it',registers s')) := by
        rw [permute_loop0.body,hn,bind_ok]
        have h0 : Array.index_usize a 0#usize = ok (pack fun _ => c) := by rw [eq]; rfl
        have h1 : Array.index_usize a 1#usize = ok (pack fun _ => d) := by rw [eq]; rfl
        change Aeneas.Std.bind (Array.index_usize a 0#usize) (fun x =>
          Aeneas.Std.bind (Array.index_usize a 1#usize) (fun y =>
            Aeneas.Std.bind (keccak.backends.x86.times4.round (registers s) x) (fun r =>
              Aeneas.Std.bind (keccak.backends.x86.times4.round r y) (fun t => ok (ControlFlow.cont (β := Array Reg 25#usize) (it',t)))))) = _
        simp only [h0,h1,bind_ok,round_refines h sse,s']
      have tail := ih it' s' cs hit.2 hc
      unfold permute_loop0 at tail ⊢
      rw [loop.eq_1]; dsimp only; rw [step,bind_ok]; exact tail

private theorem split_constants :
    ∃ (ps : Slice Pair) (rest : Slice Reg), core.slice.Slice.as_chunks 2#usize (Array.to_slice constants) = ok (ps,rest) ∧
      rest.val = [] ∧ (ps.val.flatMap fun a => a.val) =
        Spec.Keccak.rc.map (fun c => pack fun _ => c) := by
  have spec := core.slice.Slice.as_chunks.spec 2#usize (Array.to_slice constants) (by decide)
  generalize core.slice.Slice.as_chunks 2#usize (Array.to_slice constants) = r at spec ⊢
  cases r with
  | vis ev k => exact False.elim ((Std.WP.spec_vis ev k).mp spec)
  | div => exact False.elim (Std.WP.spec_div.mp spec)
  | ret v =>
    obtain ⟨ps,rest⟩ := v
    obtain ⟨l,b,e⟩ := (Std.WP.spec_ok _).mp spec
    have le : ps.val.length * 2 + rest.val.length = 24 := by simpa [Slice.length] using l
    have lr : rest.val.length < 2 := b
    have er : rest.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨ps,rest,rfl,er,?_⟩
    rw [er,List.append_nil] at e
    exact e

/-- All 24 rounds, with the two-round chunking of the extracted permutation.
The four inputs are independent and may be different. -/
theorem permute_refines (h : Features) (sse : target_feature_enabled "sse2" = true) (s : States) :
    permute (registers s) = ok (registers fun k => Spec.Keccak.keccakF1600 (s k)) := by
  obtain ⟨ps,rest,hs,er,ep⟩ := split_constants
  have hc := pair_rounds h sse ps.val ⟨ps,0⟩ s Spec.Keccak.rc (by simp) ep
  have hi : Mono.slice_index_range_from (Array.to_slice constants) ⟨0#usize⟩ =
      ok (Array.to_slice constants) := by rfl
  have ez : Usize.wrapping_sub keccak.consts.F1600_ROUNDS 24#usize = 0#usize := by
    unfold keccak.consts.F1600_ROUNDS
    change (⟨(24#usize).bv - (24#usize).bv⟩ : Usize) = _
    rw [BitVec.sub_self]; rfl
  unfold permute
  simp only [constants_spec h sse,bind_ok,lift,ez,hi,hs,core.slice.Slice.iter]
  change Aeneas.Std.bind (permute_loop0 ⟨ps,0⟩ (registers s)) (fun r => permute_loop1 ⟨rest,0⟩ r) = _
  rw [hc,bind_ok]
  unfold permute_loop1
  have hn := empty_next (⟨rest,0⟩ : core.slice.iter.Iter Reg) (by simp [er])
  have done (r : Array Reg 25#usize) :
      permute_loop1.body ⟨rest,0⟩ r = ok (.done r) := by
    rw [permute_loop1.body,hn,bind_ok]; rfl
  rw [loop.eq_1]; dsimp only; rw [done,bind_ok]; rfl

end MlReleaseAvx2.Keccak
