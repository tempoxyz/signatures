import Release.BoundedStep

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204 Spec.Keccak
open ml_dsa.sampling module_lattice.algebra
namespace MlRelease.Bounded
open Wire DecodeStrict Rejection
set_option maxHeartbeats 550000
set_option maxRecDepth 4000

private def run (a : Polynomial) (n : Usize) (data : Slice U8) (i : Usize) :
    Result (Usize × Polynomial) := do
  let (b,k,j) ← rej_bounded_coeffs_loop0 a .Four n data i
  rej_bounded_coeffs_loop1 b .Four k data j

private theorem skip (a : Polynomial) (n : Usize) (data : Slice U8) (i : Usize)
    (hn : n.val ≤ 256) (h : 255 ≤ n.val ∨ data.val.length ≤ i.val) :
    run a n data i = rej_bounded_coeffs_loop1 a .Four n data i := by
  obtain ⟨j,hj,ej⟩ := wrapping_add_ok n 1#usize (by scalar_tac)
  have done : rej_bounded_coeffs_loop0.body .Four data a n i = ok (.done (a,n,i)) := by
    simp only [rej_bounded_coeffs_loop0.body,lift,bind_ok,hj]
    by_cases lt : j < a.to_slice.len
    · have jl : j.val < 256 := by simpa [Slice.len] using (show j.val < a.to_slice.len.val from lt)
      have il : ¬ i < data.len := by change ¬ i.val < data.len.val; simp [Slice.len];scalar_tac
      rw [ite_eq_left lt,ite_eq_right il]
    · rw [ite_eq_right lt]
  unfold run rej_bounded_coeffs_loop0
  rw [loop.eq_1]; dsimp only; rw [done,bind_ok,bind_ok];rfl

private theorem stop (a : Polynomial) (n : Usize) (data : Slice U8) (i : Usize)
    (hn : n.val ≤ 256) (h : n.val = 256 ∨ data.val.length ≤ i.val) :
    run a n data i = ok (n,a) := by
  rw [skip _ _ _ _ hn (by omega)]
  have done : rej_bounded_coeffs_loop1.body .Four data a n i = ok (.done (n,a)) := by
    simp only [rej_bounded_coeffs_loop1.body,lift,bind_ok,bne_iff_ne]
    by_cases e : n = a.to_slice.len
    · rw [ite_eq_right (not_not.mpr e)]
    · have ne : n.val ≠ 256 := fun he => e (UScalar.eq_of_val_eq (by simp [Slice.len,he]))
      have il : ¬ i < data.len := by change ¬ i.val < data.len.val; simp [Slice.len];omega
      rw [ite_eq_left e,ite_eq_right il]
  unfold rej_bounded_coeffs_loop1
  rw [loop.eq_1]; dsimp only;rw [done,bind_ok]

private theorem advance (a : Polynomial) (n : Usize) (data : Slice U8) (i : Usize)
    (hn : n.val < 256) (hi : i.val < data.val.length) :
    ∃ b k j, run a n data i = run b k data j ∧ k.val ≤ 256 ∧ j.val = i.val+1 ∧
      accepted b k = draw (accepted a n) (byte data.val[i.val]) := by
  by_cases h : n.val + 1 < 256
  · obtain ⟨b,k,j,hs,hk,hj,ea⟩ := pair_step a n h data i hi
    refine ⟨b,k,j,?_,hk,hj,ea⟩
    unfold run rej_bounded_coeffs_loop0
    rw [loop.eq_1];dsimp only;rw [hs,bind_ok]
  · obtain ⟨b,k,j,hs,hl,hk,hj,ea⟩ := final_step a n (by omega) data i hi
    refine ⟨b,k,j,?_,hk,hj,ea⟩
    rw [skip _ _ _ _ (by omega) (by omega),skip _ _ _ _ hk (Or.inl hl)]
    unfold rej_bounded_coeffs_loop1
    rw [loop.eq_1];dsimp only;rw [hs,bind_ok]

private theorem full (fuel : Nat) (x : XofState) (a : Spec.Ntt.Poly) (h : a.size = 256) :
    rejBoundedPolyLoop 4 fuel x a = some a := by
  cases fuel <;> simp [rejBoundedPolyLoop,h]

theorem next (fuel : Nat) (x : XofState) (a : Spec.Ntt.Poly) (h : a.size < 256) :
    rejBoundedPolyLoop 4 (fuel+1) x a =
      rejBoundedPolyLoop 4 fuel x.nextByte.2 (draw a x.nextByte.1) := by
  rw [rejBoundedPolyLoop,ite_eq_right (by omega : a.size ≠ 256)]
  rfl

private theorem run_refines (data : Slice U8) (i : Usize) (count : Nat)
    (len : i.val + count = data.val.length) (x : XofState)
    (he : (data.val.drop i.val).map byte = (x.takeBytes count).1)
    (a : Polynomial) (n : Usize) (hn : n.val ≤ 256) :
    ∃ k b, run a n data i = ok (k,b) ∧ k.val ≤ 256 ∧
      ∀ fuel, rejBoundedPolyLoop 4 (fuel+count) x (accepted a n) =
        rejBoundedPolyLoop 4 fuel (x.takeBytes count).2 (accepted b k) := by
  induction count generalizing i x a n with
  | zero => exact ⟨n,a,stop _ _ _ _ hn (by omega),hn,fun _ => rfl⟩
  | succ count ih =>
    by_cases h : n.val = 256
    · refine ⟨n,a,stop _ _ _ _ hn (Or.inl h),hn,?_⟩
      intro fuel
      have e := (accepted_size a n hn).trans h
      rw [full _ _ _ e,full _ _ _ e]
    have hi : i.val < data.val.length := by omega
    obtain ⟨a',n',i',hs,hn',ei,ea⟩ := advance a n data i (by omega) hi
    rw [List.drop_eq_getElem_cons hi,List.map_cons,XofState.takeBytes] at he
    have head : byte data.val[i.val] = x.nextByte.1 := (List.cons.inj he).1
    have tail : (data.val.drop i'.val).map byte = (x.nextByte.2.takeBytes count).1 := by
      rw [ei]; exact (List.cons.inj he).2
    obtain ⟨k,b,hb,hk,eb⟩ := ih i' (by omega) x.nextByte.2 tail a' n' hn'
    refine ⟨k,b,hs.trans hb,hk,?_⟩
    intro fuel
    rw [← Nat.add_assoc,next _ _ _ (by rw [accepted_size _ _ hn];omega)]
    rw [ea,head] at eb
    exact eb fuel

theorem coeffs_refines (a : Polynomial) (n : Usize) (hn : n.val ≤ 256)
    (data : Slice U8) (x : XofState) (count : Nat)
    (hl : data.val.length = count) (he : bytes data = (x.takeBytes count).1) :
    ∃ k b, rej_bounded_coeffs a n data .Four = ok (k,b) ∧ k.val ≤ 256 ∧
      ∀ fuel, rejBoundedPolyLoop 4 (fuel+count) x (accepted a n) =
        rejBoundedPolyLoop 4 fuel (x.takeBytes count).2 (accepted b k) := by
  obtain ⟨k,b,hb,hk,eb⟩ := run_refines data 0#usize count (by simp [hl])
    x (by simpa [bytes] using he) a n hn
  have simd : rejection.rej_bounded_coeffs_simd a n data .Four = ok ((n,0#usize),a) := by
    rw [rejection.rej_bounded_coeffs_simd,lift,bind_ok]
    dsimp only
    split
    · rw [Rejection.portable,bind_ok]; rfl
    · rfl
  have sl : Mono.slice_index_range_from data ⟨0#usize⟩ = ok data := by
    unfold Mono.slice_index_range_from core.slice.index.SliceIndexRangeFromUsizeSlice.index
    simp only [show (0#usize).val = 0 by rfl,Nat.zero_le,↓reduceIte]
    congr 1
    apply (Slice.eq_iff _ _).mpr
    simp [Slice.drop]
  refine ⟨k,b,?_,hk,eb⟩
  rw [rej_bounded_coeffs]
  apply bind_step simd
  apply bind_step sl
  exact hb

end MlRelease.Bounded
