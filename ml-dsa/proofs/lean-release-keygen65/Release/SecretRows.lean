import Release.BoundedPoly

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling ml_dsa.sampling.parallel module_lattice.algebra
open sample.Sample_1.Insts.KeccakBackendsBackendClosure
open sample.BackendClosureSample_1RejBoundedFour.call_once.closure_2.Insts.CoreOpsFunctionFnTupleUsize
namespace MlRelease.Secret
open Wire DecodeStrict Bounded
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

abbrev Rows := Slice Polynomial
abbrev Poly := Spec.Ntt.Poly
abbrev Vec := _root_.Array Poly
def Good (p : Polynomial) := canonicalPoly p ∧ ∀ v ∈ residues p, Small v

private def nonce (i : Nat) : U16 := ⟨BitVec.ofNat 16 i⟩

private theorem nonce_eq (i : Usize) :
    call 0#u16 i = ok (core.num.U16.to_le_bytes (nonce i.val)) := by
  let m := core.convert.num.FromUsizeU16.from core.num.U16.MAX
  have cast : UScalar.cast .U16 (i &&& m) = nonce i.val := by
    apply UScalar.eq_of_val_eq
    change ((i.bv &&& m.bv).setWidth 16).toNat = (BitVec.ofNat 16 i.val).toNat
    have em : m.val = 2^16-1 := by
      rw [show m = _ from rfl,core.convert.num.FromUsizeU16.from_val_eq];rfl
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,UScalar.bv_toNat,UScalar.bv_toNat,
      em,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod,BitVec.toNat_ofNat]
  have zero : core.num.U16.wrapping_add 0#u16 (nonce i.val) = nonce i.val := by
    apply UScalar.eq_of_val_eq
    change ((0 : BitVec 16) + (nonce i.val).bv).toNat = _
    rw [zero_add];rfl
  simp only [call,U16.Insts.Module_latticeTruncateTruncateUsize.truncate,lift,bind_ok]
  rw [cast,zero]

private theorem nonce_spec (i : Nat) (hi : i < 11) :
    nonceBytes (core.num.U16.from_le_bytes (core.num.U16.to_le_bytes (nonce i))) = twoBytesLE i := by
  have le (x : U16) : (core.num.U16.to_le_bytes x).val =
      [⟨x.bv.setWidth 8⟩,⟨((x.bv >>> 8).setWidth 8).setWidth 8⟩] := by
    rw [core.num.U16.to_le_bytes,Array.from_val,BitVec.toLEBytes,ite_eq_left (by decide),
      BitVec.toLEBytes,ite_eq_left (by decide),BitVec.toLEBytes,ite_eq_right (by decide)]
    rfl
  have value (a : Array U8 2#usize) : (core.num.U16.from_le_bytes a).val = leBytesNat a.val := by
    unfold core.num.U16.from_le_bytes
    simp only [UScalar.val,BitVec.toNat_cast,bitvec_fromLEBytes_toNat]
  have tab : ∀ j : Fin 11, nonceBytes (core.num.U16.from_le_bytes
      (core.num.U16.to_le_bytes (nonce j.val))) = twoBytesLE j.val := by
    intro j
    have e : core.num.U16.from_le_bytes (core.num.U16.to_le_bytes (nonce j.val)) = nonce j.val := by
      apply UScalar.eq_of_val_eq
      rw [value,le]
      fin_cases j <;> rfl
    rw [e,nonceBytes,bytes,Array.val_to_slice,le]
    fin_cases j <;> rfl
  exact tab ⟨i,hi⟩

private theorem output (u v : Rows) (lu : u.val.length = 5) (lv : v.val.length = 6)
    (i : Usize) (hi : i.val < 11) :
    ∃ a put, output_coeffs u v i = ok (a,put) ∧ ∀ p,
      (put p).1.val.length = 5 ∧ (put p).2.val.length = 6 ∧
      (put p).1.val ++ (put p).2.val = (u.val ++ v.val).set i.val p := by
  have len : u.len.val = 5 := by simp [Slice.len,lu]
  by_cases h : i < u.len
  · have il : i.val < u.val.length := by simpa [Slice.len] using (show i.val < u.len.val from h)
    refine ⟨u.val[i.val],fun p => (u.set i p,v),?_,?_⟩
    · rw [output_coeffs,ite_eq_left h,Slice.index_mut_usize,slice_index_ok u i il,bind_tc_ok]
      simp only [Mono.identity_mut,bind_ok];rfl
    · intro p; simp [lu,lv,List.set_append_left _ _ il]
  · have le : u.val.length ≤ i.val := by simpa [Slice.len] using (show ¬ i.val < u.len.val from h)
    let j := i.wrapping_sub u.len
    have ej : j.val = i.val - u.val.length := by
      exact (wrapping_sub_val i u.len (by omega)).trans (by simp [Slice.len])
    have jl : j.val < v.val.length := by omega
    refine ⟨v.val[j.val],fun p => (u,v.set j p),?_,?_⟩
    · rw [output_coeffs,ite_eq_right h]
      simp only [lift,bind_ok]
      change Std.bind (Slice.index_mut_usize v j) _ = _
      rw [Slice.index_mut_usize,slice_index_ok v j jl,bind_tc_ok]
      simp only [Mono.identity_mut,bind_ok];rfl
    · intro p; simp [lu,lv,List.set_append_right _ _ le,ej]

theorem run (rho : Slice U8) (ps : List Poly) (len : ps.length = 11)
    (samples : ∀ i (hi : i < ps.length), rejBoundedPoly (bytes rho ++ twoBytesLE i) 4 = some ps[i])
    (u v : Rows) (lu : u.val.length = 5) (lv : v.val.length = 6) :
    ∃ a b, call_once_loop1_2 ⟨0#usize,11#usize⟩ rho u 0#u16 v = ok (a,b) ∧
      a.val.length = 5 ∧ b.val.length = 6 ∧ (∀ p ∈ a.val ++ b.val, Good p) ∧
      (a.val ++ b.val).map residues = ps := by
  let inv (a b : Rows) (i : Nat) := a.val.length = 5 ∧ b.val.length = 6 ∧
    (∀ p ∈ (a.val ++ b.val).take i, Good p) ∧
    ((a.val ++ b.val).take i).map residues = ps.take i
  have go (rem : Nat) (i : Usize) (hr : i.val + rem = 11) (a b : Rows) (h : inv a b i.val) :
      ∃ c d, call_once_loop1_2 ⟨i,11#usize⟩ rho a 0#u16 b = ok (c,d) ∧ inv c d 11 := by
    induction rem generalizing i a b with
    | zero =>
      have e : i.val = 11 := by omega
      refine ⟨a,b,?_,e ▸ h⟩
      unfold call_once_loop1_2
      rw [loop.eq_1];simp [call_once_loop1.body_2,range_next_ge i 11#usize (by simp [e])]
    | succ n ih =>
      obtain ⟨la,lb,good,eq⟩ := h
      have hi : i.val < 11 := by omega
      have il : i.val < ps.length := by omega
      obtain ⟨j,hj,ej⟩ := range_next_lt i 11#usize hi
      obtain ⟨x,put,hx,ex⟩ := output a b la lb i hi
      let z := core.num.U16.to_le_bytes (nonce i.val)
      obtain ⟨p,hp,cp,ep,sp⟩ := rej_bounded_poly_refines rho (core.num.U16.from_le_bytes z)
        ps[i.val] (by unfold z; rw [nonce_spec _ hi];exact samples _ il)
      have samp : RejBoundedFour.Insts.Ml_dsaSamplingParallelSampler.sample rho (x,z) = ok p := by
        simp [RejBoundedFour.Insts.Ml_dsaSamplingParallelSampler.sample,lift,hp,
          Mono.into,Mono.MonoFrom.fromVal]
      have step : call_once_loop1.body_2 rho 0#u16 ⟨i,11#usize⟩ a b =
          ok (.cont (⟨j,11#usize⟩,(put p).1,(put p).2)) := by
        rw [call_once_loop1.body_2,hj,Sponge.bind_pair]; dsimp only
        apply bind_step hx
        apply bind_step (nonce_eq i)
        apply bind_step samp; rfl
      obtain ⟨lc,ld,ee⟩ := ex p
      have h' : inv (put p).1 (put p).2 j.val := by
        refine ⟨lc,ld,?_⟩
        rw [ee,ej,prefix_write _ _ _ (by simp [la,lb,hi]),List.take_succ_eq_append_getElem il]
        constructor
        · simp only [List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq]
          exact ⟨good,cp,by rw [ep];exact sp⟩
        · simp only [List.map_append,List.map_singleton,eq,ep]
      obtain ⟨c,d,hc,hcd⟩ := ih j (by omega) _ _ h'
      refine ⟨c,d,?_,hcd⟩
      unfold call_once_loop1_2 at hc ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hc
  obtain ⟨a,b,h,la,lb,g,e⟩ := go 11 0#usize rfl u v (by simp [inv,lu,lv])
  have l : (a.val ++ b.val).length ≤ 11 := by simp [la,lb]
  rw [List.take_of_length_le l] at g e
  rw [List.take_of_length_le len.le] at e
  exact ⟨a,b,h,la,lb,g,e⟩

end MlRelease.Secret
