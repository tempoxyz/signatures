import Release.ZArithmetic
import Release.Verify
import Release.Partial

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa.sampling.rejection module_lattice.algebra
namespace MlRelease.Rejection
open Wire DecodeStrict

set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

private theorem portable : avx2_cpuid.get = ok false := by
  have e : avx2_cpuid.init_get = ok ((),false) := by
    unfold avx2_cpuid.init_get avx2_cpuid.STORAGE Mono.atomic_u8_new
    rw [bind_ok]
    unfold core.sync.atomic.AtomicU8.load ReleaseAdapters.loadPortable
    rw [bind_ok, ite_eq_right (by unfold avx2_cpuid.UNINIT; decide)]
    rfl
  rw [avx2_cpuid.get,e,bind_ok]; rfl

private def candidate (a b c : U8) : U32 :=
  core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,0#u8]) &&& 8388607#u32

theorem coeff_refines (a b c : U8) :
    let z := core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,0#u8]) &&& 8388607#u32
    (if z < 8380417#u32 then some z.val else none) = coeffFromThreeBytes (byte a) (byte b) (byte c) := by
  let x := core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,0#u8])
  let z : U32 := x &&& 8388607#u32
  have ex : x.val = a.val + 256*b.val + 65536*c.val := by
    unfold x core.num.U32.from_le_bytes
    simp only [UScalar.val,BitVec.toNat_cast,bitvec_fromLEBytes_toNat,Array.make_val,leBytesNat]
    change a.val + 256*(b.val + 256*(c.val+256*(0+256*0))) = a.val + 256*b.val + 65536*c.val
    omega
  have ez : z.val = c.val % 128 * 65536 + b.val * 256 + a.val := by
    have e : z.val = x.val &&& (8388607#u32).val := BitVec.toNat_and _ _
    rw [e,show (8388607#u32).val = 2^23-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,ex]
    have ha : a.val < 256 := a.hBounds
    have hb : b.val < 256 := b.hBounds
    have hm : c.val % 128 * 65536 + b.val * 256 + a.val < 8388608 := by omega
    have eq : a.val + 256*b.val + 65536*c.val =
        c.val % 128 * 65536 + b.val * 256 + a.val + 8388608*(c.val/128) := by omega
    rw [eq,show 2^23 = 8388608 by decide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
  change (if z < 8380417#u32 then some z.val else none) =
    (if c.val % 128 * 65536 + b.val * 256 + a.val < 8380417 then
      some (c.val % 128 * 65536 + b.val * 256 + a.val) else none)
  rw [← ez]; rfl

def accepted (a : NttPolynomial) (n : Usize) : Spec.Ntt.Poly :=
  ((a.val.take n.val).map (·.val)).toArray

theorem accepted_size (a : NttPolynomial) (n : Usize) (hn : n.val ≤ 256) :
    (accepted a n).size = n.val := by simp [accepted,hn]

private theorem accept_step (a : NttPolynomial) (n : Usize) (hn : n.val < 256)
    (chunk : Slice U8) (cs : List (Slice U8)) (tail : Slice U8) (x y z : U8)
    (h : chunk.val = [x,y,z]) :
    ∃ b k, rej_ntt_coeffs_portable_loop.body a n ⟨chunk::cs,tail⟩ =
        ok (.cont (b,k,⟨cs,tail⟩)) ∧ k.val ≤ 256 ∧
      accepted b k = match coeffFromThreeBytes (byte x) (byte y) (byte z) with
        | some v => (accepted a n).push v
        | none => accepted a n := by
  have e0 : Slice.index_usize chunk 0#usize = ok x := by rw [slice_index_ok _ _ (by simp [h])]; simp [h]
  have e1 : Slice.index_usize chunk 1#usize = ok y := by rw [slice_index_ok _ _ (by simp [h])]; simp [h]
  have e2 : Slice.index_usize chunk 2#usize = ok z := by rw [slice_index_ok _ _ (by simp [h])]; simp [h]
  let v := candidate x y z
  let f := core.convert.num.FromUsizeBool.from (decide (v < 8380417#u32))
  have ef : f.val = if v < 8380417#u32 then 1 else 0 := by
    unfold f core.convert.num.FromUsizeBool.from; split <;> simp_all
  obtain ⟨k,hk,ek⟩ := wrapping_add_ok n f (by split at ef <;> scalar_tac)
  refine ⟨a.set n v,k,?_,by split at ef <;> omega,?_⟩
  · have lt : n < a.to_slice.len := by change n.val < a.to_slice.len.val; simpa [Slice.len] using hn
    simp only [rej_ntt_coeffs_portable_loop.body,lift,bind_ok,lt,↓reduceIte]
    rw [core.slice.iter.IteratorChunksExact.next,Sponge.bind_pair]
    simp only [bind_ok,e0,e1,e2,ElemBaseField.new,array_index_mut_ok a n hn,
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q]
    rw [← hk]; rfl
  · have eq : coeffFromThreeBytes (byte x) (byte y) (byte z) =
        if v < 8380417#u32 then some v.val else none := (coeff_refines x y z).symm
    rw [eq,accepted,Array.set_val_eq,ek,ef]
    split
    · rw [prefix_write _ _ _ (by simp;omega)]
      simp [accepted]
    · have e : (a.val.set n.val v).take n.val = a.val.take n.val := by
        apply List.ext_getElem (by simp)
        intro j hj _
        have lj : j < n.val := by simp at hj; omega
        rw [List.getElem_take,List.getElem_set_ne (by omega),List.getElem_take]
      simp only [Nat.add_zero,e];rfl

private theorem partition (data : Slice U8) :
    ∃ it : core.slice.iter.ChunksExact U8, core.slice.Slice.chunks_exact data 3#usize = ok it ∧
      (∀ c ∈ it.chunks, c.val.length = 3) ∧ it.remainder.val.length < 3 ∧
      it.chunks.flatMap Slice.val ++ it.remainder.val = data.val := by
  have go (xs : List U8) :
      let cs := Std.List.toChunksExact 3 (by decide) xs
      (∀ c ∈ cs.1, c.length = 3) ∧ cs.2.length < 3 ∧ cs.1.flatten ++ cs.2 = xs := by
    induction xs using (measure List.length).wf.induction with
    | h xs ih =>
      dsimp only
      rw [Std.List.toChunksExact]
      split
      · simp; assumption
      · have e := ih (xs.drop 3) (by
          change (xs.drop 3).length < xs.length
          rw [List.length_drop]; omega)
        simp only [List.mem_cons, List.flatten_cons, List.append_assoc, e.2.2,
          List.take_append_drop, and_true]
        refine ⟨?_, e.2.1⟩
        rintro c (rfl|hc)
        · simp; omega
        · exact e.1 _ hc
  unfold core.slice.Slice.chunks_exact
  rw [dite_eq_left (by decide)]
  refine ⟨_, rfl, ?_, by rw [Slice.from_val]; exact (go data.val).2.1, ?_⟩
  · intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨x, _, rfl⟩ := hc
    rw [Slice.from_val]; exact (go data.val).1 x.val x.property
  · simp only [Slice.from_val, List.flatMap_def, List.map_map, Function.comp_def,
      List.attach_map_subtype_val]
    exact (go data.val).2.2

private theorem full (fuel : Nat) (x : XofState) (a : Spec.Ntt.Poly) (h : a.size = 256) :
    rejNTTPolyLoop fuel x a = some a := by
  cases fuel <;> simp [rejNTTPolyLoop,h]

private theorem loop_refines (cs : List (Slice U8)) (tail : Slice U8)
    (hc : ∀ c ∈ cs, c.val.length = 3) (x : XofState)
    (he : (cs.flatMap Slice.val).map byte = (x.takeBytes (3*cs.length)).1)
    (a : NttPolynomial) (n : Usize) (hn : n.val ≤ 256) :
    ∃ k b, rej_ntt_coeffs_portable_loop a n ⟨cs,tail⟩ = ok (k,b) ∧ k.val ≤ 256 ∧
      ∀ fuel, rejNTTPolyLoop (fuel+cs.length) x (accepted a n) =
        rejNTTPolyLoop fuel (x.takeBytes (3*cs.length)).2 (accepted b k) := by
  induction cs generalizing x a n with
  | nil =>
    refine ⟨n,a,?_,hn,fun _ => rfl⟩
    unfold rej_ntt_coeffs_portable_loop
    rw [loop.eq_1]; dsimp only
    rw [rej_ntt_coeffs_portable_loop.body,lift,bind_ok]; dsimp only
    split <;> simp [core.slice.iter.IteratorChunksExact.next]
  | cons c cs ih =>
    by_cases h : n.val = 256
    · have lt : ¬ n < a.to_slice.len := by change ¬ n.val < a.to_slice.len.val; simp [Slice.len,h]
      refine ⟨n,a,?_,hn,?_⟩
      · unfold rej_ntt_coeffs_portable_loop
        rw [loop.eq_1]; dsimp only
        rw [rej_ntt_coeffs_portable_loop.body,lift,bind_ok]; dsimp only; rw [ite_eq_right lt,bind_ok]
      · intro fuel
        have e := (accepted_size a n hn).trans h
        rw [full _ _ _ e,full _ _ _ e]
    have lt : n.val < 256 := by omega
    obtain ⟨u,v,w,ec⟩ : ∃ u v w, c.val = [u,v,w] := by
      have len := hc c (by simp)
      generalize c.val = l at *
      match l with
      | [u,v,w] => exact ⟨u,v,w,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
    let x1 := x.nextByte.2
    let x2 := x1.nextByte.2
    let x3 := x2.nextByte.2
    have e : x.takeBytes (3*(c::cs).length) =
        (x.nextByte.1 :: x1.nextByte.1 :: x2.nextByte.1 :: (x3.takeBytes (3*cs.length)).1,
          (x3.takeBytes (3*cs.length)).2) := by
      rw [List.length_cons,Nat.mul_succ,XofState.takeBytes]
      simp only [XofState.takeBytes,x1,x2,x3]
    rw [e] at he
    simp only [List.flatMap_cons,ec,List.cons_append,List.nil_append,List.map_cons,
      List.cons.injEq] at he
    obtain ⟨eu,ev,ew,etail⟩ := he
    obtain ⟨a',n',hs,hn',ea⟩ := accept_step a n lt c cs tail u v w ec
    obtain ⟨k,b,hb,hk,eb⟩ := ih (fun d hd => hc d (by simp [hd])) x3 etail a' n' hn'
    refine ⟨k,b,?_,hk,?_⟩
    · unfold rej_ntt_coeffs_portable_loop at hb ⊢
      rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact hb
    · intro fuel
      rw [e,List.length_cons,← Nat.add_assoc,rejNTTPolyLoop,
        ite_eq_right (show (accepted a n).size ≠ 256 by rw [accepted_size a n hn];omega)]
      rw [ea,eu,ev,ew] at eb
      dsimp only
      specialize eb fuel
      unfold x3 x2 x1 at eb ⊢
      cases hopt : coeffFromThreeBytes x.nextByte.1 x.nextByte.2.nextByte.1
          x.nextByte.2.nextByte.2.nextByte.1 <;> rw [hopt] at eb <;> exact eb

/-- Any whole number of three-byte draws, starting at an arbitrary
unfinished polynomial. The unused suffix is immaterial after coefficient 256. -/
theorem coeffs_refines (a : NttPolynomial) (n : Usize) (hn : n.val ≤ 256)
    (data : Slice U8) (x : XofState) (count : Nat)
    (hl : data.val.length = 3*count) (he : bytes data = (x.takeBytes (3*count)).1) :
    ∃ k b, rej_ntt_coeffs a n data = ok (k,b) ∧ k.val ≤ 256 ∧
      ∀ fuel, rejNTTPolyLoop (fuel+count) x (accepted a n) =
        rejNTTPolyLoop fuel (x.takeBytes (3*count)).2 (accepted b k) := by
  obtain ⟨it,hi,hc,ht,el⟩ := partition data
  have size (cs : List (Slice U8)) (h : ∀ c ∈ cs, c.val.length = 3) :
      (cs.flatMap Slice.val).length = 3*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.flatMap_cons,List.length_append,h c (by simp),ih (fun d hd => h d (by simp [hd])),
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  have e := congrArg List.length el
  rw [List.length_append,size _ hc,hl] at e
  have en : it.chunks.length = count := by omega
  rw [List.eq_nil_of_length_eq_zero (show it.remainder.val.length = 0 by omega),List.append_nil] at el
  obtain ⟨k,b,hb,hk,eb⟩ := loop_refines it.chunks it.remainder hc x (by rw [el,en]; exact he) a n hn
  rw [en] at eb
  have le : n ≤ a.to_slice.len := by change n.val ≤ a.to_slice.len.val; simpa [Slice.len] using hn
  refine ⟨k,b,?_,hk,eb⟩
  simp only [rej_ntt_coeffs,lift,bind_ok,le,↓reduceIte,portable,Bool.false_eq_true]
  exact (show rej_ntt_coeffs_portable a n data = _ by rw [rej_ntt_coeffs_portable,hi,bind_ok];exact hb)

end MlRelease.Rejection
