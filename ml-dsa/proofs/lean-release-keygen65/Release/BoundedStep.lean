import Release.HalfByte
import Release.Rejection

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling module_lattice.algebra
namespace MlRelease.Bounded
open Wire DecodeStrict Rejection
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

def push (a : Spec.Ntt.Poly) (n : Nat) : Spec.Ntt.Poly :=
  match coeffFromHalfByte n 4 with
  | some c => a.push (intToModQ c)
  | none => a

def draw (a : Spec.Ntt.Poly) (b : UInt8) : Spec.Ntt.Poly :=
  let a' := push a (b.toNat % 16)
  if a'.size < 256 then push a' (b.toNat / 16) else a'

private theorem nibble (b : U8) (n : Nat) (e : b.val = n) (h : n < 16) :
    ∃ z okBit, coeff_from_half_byte b .Four = ok (z,okBit) ∧
      ∀ a, push a n = if okBit then a.push z.val else a := by
  subst n
  obtain ⟨hc,he⟩ := half_byte_refines b h
  refine ⟨_,_,hc,?_⟩
  intro a
  unfold push
  cases ho : coeffFromHalfByte b.val 4 <;> rw [ho] at he <;>
    by_cases ht : b.val < 9 <;> simp [ht] at he ⊢
  rw [he]

theorem nibbles (b : U8) :
    ∃ z w lo hi,
      coeff_from_half_byte (b &&& 15#u8) .Four = ok (z,lo) ∧
      coeff_from_half_byte (b.wrapping_shr (IScalar.hcast .U32 4#i32)) .Four = ok (w,hi) ∧
      ∀ a, draw a (byte b) =
        let a' := if lo then a.push z.val else a
        if a'.size < 256 then (if hi then a'.push w.val else a') else a' := by
  have lb : b.val < 256 := b.hBounds
  have el : (b &&& 15#u8 : U8).val = b.val % 16 := by
    have e : (b &&& 15#u8 : U8).val = b.val &&& (15#u8).val := BitVec.toNat_and _ _
    rw [e,show (15#u8).val = 2^4-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  have eh : (b.wrapping_shr (IScalar.hcast .U32 4#i32)).val = b.val / 16 := by
    change (b.bv >>> (4 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];rfl
  obtain ⟨z,lo,hz,ez⟩ := nibble _ _ el (by omega)
  obtain ⟨w,hi,hw,ew⟩ := nibble _ _ eh (by omega)
  refine ⟨z,w,lo,hi,hz,hw,?_⟩
  intro a
  simp only [draw,show (byte b).toNat = b.val by rfl,ez,ew]

private theorem store (a : Polynomial) (n : Usize) (hn : n.val < 256) (z : Elem) (b : Bool) :
    ∃ k, n.wrapping_add (core.convert.num.FromUsizeBool.from b) = k ∧
      k.val = n.val + (if b then 1 else 0) ∧
      accepted (a.set n z) k = if b then (accepted a n).push z.val else accepted a n := by
  have ev : (core.convert.num.FromUsizeBool.from b).val = if b then 1 else 0 := by
    cases b <;> rfl
  obtain ⟨k,hk,ek⟩ := wrapping_add_ok n (core.convert.num.FromUsizeBool.from b) (by rw [ev]; split <;> scalar_tac)
  rw [ev] at ek
  refine ⟨k,hk,ek,?_⟩
  rw [accepted,Array.set_val_eq,ek]
  split
  · rw [prefix_write _ _ _ (by simp;omega)]
    simp [accepted]
  · have e : (a.val.set n.val z).take n.val = a.val.take n.val := by
      apply List.ext_getElem (by simp)
      intro j hj _
      have lj : j < n.val := by simp at hj; omega
      rw [List.getElem_take,List.getElem_set_ne (by omega),List.getElem_take]
    simp only [Nat.add_zero,e];rfl

theorem pair_step (a : Polynomial) (n : Usize) (hn : n.val + 1 < 256)
    (data : Slice U8) (i : Usize) (hi : i.val < data.val.length) :
    ∃ a' n' i', rej_bounded_coeffs_loop0.body .Four data a n i = ok (.cont (a',n',i')) ∧
      n'.val ≤ 256 ∧ i'.val = i.val+1 ∧
      accepted a' n' = draw (accepted a n) (byte data.val[i.val]) := by
  obtain ⟨z,w,l,h,hz,hw,ed⟩ := nibbles data.val[i.val]
  obtain ⟨k,hk,ek⟩ := wrapping_add_ok i 1#usize (by have := data.property;scalar_tac)
  obtain ⟨j,hj,ej⟩ := wrapping_add_ok n 1#usize (by scalar_tac)
  have lt : j < a.to_slice.len := by change j.val < a.to_slice.len.val; simp [Slice.len,ej,hn]
  have il : i < data.len := by change i.val < data.len.val; simpa [Slice.len] using hi
  obtain ⟨m,hm,em,am⟩ := store a n (by omega) z l
  have ml : m.val < 256 := by split at em <;> omega
  obtain ⟨p,hp,ep,ap⟩ := store (a.set n z) m ml w h
  refine ⟨(a.set n z).set m w,p,k,?_,by split at ep <;> omega,ek,?_⟩
  · simp only [rej_bounded_coeffs_loop0.body,lift,bind_ok,hj,lt,il,↓reduceIte,
      slice_index_ok _ _ hi,hk,hz,hw,array_index_mut_ok a n (by change n.val < 256;omega)]
    change Std.bind (Array.index_mut_usize (a.set n z)
      (n.wrapping_add (core.convert.num.FromUsizeBool.from l))) _ = _
    rw [hm,array_index_mut_ok _ _ ml,bind_ok,hp]; rfl
  · rw [ed,← am,ite_eq_left (by rw [accepted_size _ _ (by omega)];exact ml),ap]

theorem final_step (a : Polynomial) (n : Usize) (hn : n.val = 255)
    (data : Slice U8) (i : Usize) (hi : i.val < data.val.length) :
    ∃ a' n' i', rej_bounded_coeffs_loop1.body .Four data a n i = ok (.cont (a',n',i')) ∧
      255 ≤ n'.val ∧ n'.val ≤ 256 ∧ i'.val = i.val+1 ∧
      accepted a' n' = draw (accepted a n) (byte data.val[i.val]) := by
  obtain ⟨z,w,l,h,hz,hw,ed⟩ := nibbles data.val[i.val]
  obtain ⟨k,hk,ek⟩ := wrapping_add_ok i 1#usize (by have := data.property;scalar_tac)
  have ne : n ≠ a.to_slice.len := by intro e; have := congrArg UScalar.val e; simp [Slice.len,hn] at this
  have il : i < data.len := by change i.val < data.len.val; simpa [Slice.len] using hi
  have sz := (accepted_size a n (by omega)).trans hn
  have add (v : Elem) : ∃ m, n.wrapping_add 1#usize = m ∧ m.val = 256 ∧
      accepted (a.set n v) m = (accepted a n).push v.val := by
    obtain ⟨m,hm,em,am⟩ := store a n (by omega) v true
    exact ⟨m,hm,by simp [em,hn],am⟩
  have ix := array_index_mut_ok a n (by change n.val < 256;omega)
  cases l
  · cases h
    · refine ⟨a,n,k,?_,by omega,by omega,ek,?_⟩
      · simp only [rej_bounded_coeffs_loop1.body,lift,bind_ok,bne_iff_ne,il,↓reduceIte,slice_index_ok _ _ hi,hk,hz,hw]; rw [ite_eq_left ne]; rfl
      · simp [ed]
    · obtain ⟨m,hm,em,am⟩ := add w
      refine ⟨a.set n w,m,k,?_,by omega,by omega,ek,?_⟩
      · simp only [rej_bounded_coeffs_loop1.body,lift,bind_ok,bne_iff_ne,il,↓reduceIte,slice_index_ok _ _ hi,hk,hz,hw,ix,hm]; rw [ite_eq_left ne]; rfl
      · simp [ed,am,sz]
  · obtain ⟨m,hm,em,am⟩ := add z
    refine ⟨a.set n z,m,k,?_,by omega,by omega,ek,?_⟩
    · simp only [rej_bounded_coeffs_loop1.body,lift,bind_ok,bne_iff_ne,il,↓reduceIte,slice_index_ok _ _ hi,hk,hz,hw,ix,hm]; rw [ite_eq_left ne]; rfl
    · simp [ed,am,sz]

end MlRelease.Bounded
