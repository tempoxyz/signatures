import Release.Mask
import Release.MatVec

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling ml_dsa.sampling.parallel module_lattice.algebra
open sample.Sample.Insts.KeccakBackendsBackendClosure
open ml_dsa.sampling.parallel.sample.BackendClosureSampleMaskUInt_51UInt_52UInt_53UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.call_once.closure_2.Insts.CoreOpsFunctionFnTupleUsize
namespace MlRelease87.Mask
open Wire DecodeStrict Signing KeyMath
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

abbrev Rows := Slice Polynomial

/-- One indexed component of the specification's Algorithm 34. -/
def component (rho : Bytes) (n : Nat) : Spec.Ntt.Poly :=
  ((unpackPoly mlDsa87.zBits (Spec.Keccak.shake256 (rho ++ twoBytesLE n)
    (32*mlDsa87.zBits))).map fun c => intToModQ ((mlDsa87.gamma1 : Int) - (c : Int))).toArray

private theorem nonce_eq (base : U16) (i : Usize) (hi : base.val + i.val < 65536) :
    ∃ n, call base i = ok n ∧ (core.num.U16.from_le_bytes n).val = base.val+i.val := by
  let m := core.convert.num.FromUsizeU16.from core.num.U16.MAX
  let x : U16 := UScalar.cast .U16 (i &&& m)
  have cast : x.val = i.val := by
    change ((i.bv &&& m.bv).setWidth 16).toNat = _
    have em : m.val = 2^16-1 := by
      rw [show m = _ from rfl,core.convert.num.FromUsizeU16.from_val_eq];rfl
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,UScalar.bv_toNat,UScalar.bv_toNat,
      em,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  let r := core.num.U16.wrapping_add base x
  have er : r.val = base.val+i.val := by
    change (base.bv+x.bv).toNat = _
    rw [BitVec.toNat_add,UScalar.bv_toNat,UScalar.bv_toNat,cast,Nat.mod_eq_of_lt hi]
  refine ⟨core.num.U16.to_le_bytes r,?_,?_⟩
  · simp only [call,U16.Insts.Module_latticeTruncateTruncateUsize.truncate,lift,bind_ok]
    rfl
  · have le : (core.num.U16.to_le_bytes r).val =
        [⟨r.bv.setWidth 8⟩,⟨((r.bv >>> 8).setWidth 8).setWidth 8⟩] := by
      rw [core.num.U16.to_le_bytes,Array.from_val,BitVec.toLEBytes,ite_eq_left (by decide),
        BitVec.toLEBytes,ite_eq_left (by decide),BitVec.toLEBytes,ite_eq_right (by decide)]
      rfl
    have value (a : Array U8 2#usize) : (core.num.U16.from_le_bytes a).val = leBytesNat a.val := by
      unfold core.num.U16.from_le_bytes
      simp only [UScalar.val,BitVec.toNat_cast,bitvec_fromLEBytes_toNat]
    rw [value,le]
    change (r.bv.setWidth 8).toNat + 256 * ((((r.bv >>> 8).setWidth 8).setWidth 8).toNat + 256*0) = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,UScalar.bv_toNat,er]
    omega

def Correct (rho : Bytes) (start : Nat) (p : Polynomial) :=
  canonicalPoly p ∧ residues p = component rho start

private theorem run (rho : Slice U8) (base : U16) (n : Usize) (limit : base.val+n.val ≤ 65536)
    (u v : Rows) (lu : u.val.length = n.val) :
    ∃ a, call_once_loop1_2 ⟨0#usize,n⟩ rho u base v = ok (a,v) ∧
      a.val.length = n.val ∧ ∀ j (hj : j < a.val.length), Correct (bytes rho) (base.val+j) a.val[j] := by
  let inv (a : Rows) (i : Nat) := a.val.length = n.val ∧
    ∀ j (hj : j < a.val.length), j < i → Correct (bytes rho) (base.val+j) a.val[j]
  have go (rem : Nat) (i : Usize) (hr : i.val+rem = n.val) (a : Rows) (h : inv a i.val) :
      ∃ b, call_once_loop1_2 ⟨i,n⟩ rho a base v = ok (b,v) ∧ inv b n.val := by
    induction rem generalizing i a with
    | zero =>
      have e : i.val = n.val := by omega
      refine ⟨a,?_,e ▸ h⟩
      unfold call_once_loop1_2
      rw [loop.eq_1];simp [call_once_loop1.body_2,range_next_ge i n (by omega)]
    | succ rem ih =>
      obtain ⟨la,good⟩ := h
      have il : i.val < a.val.length := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt i n (by omega)
      obtain ⟨z,hz,ez⟩ := nonce_eq base i (by omega)
      have out : output_coeffs a v i = ok (a.val[i.val],fun p => (a.set i p,v)) := by
        have lt : i < a.len := by change i.val < a.len.val;simpa [Slice.len] using il
        rw [output_coeffs,ite_eq_left lt,Slice.index_mut_usize,slice_index_ok a i il,bind_tc_ok]
        simp only [Mono.identity_mut,bind_ok];rfl
      obtain ⟨p,hp,cp,ep⟩ := mask_sample_refines rho a.val[i.val] z
      rw [ez] at ep
      have step : call_once_loop1.body_2 rho base ⟨i,n⟩ a v =
          ok (.cont (⟨k,n⟩,a.set i p,v)) := by
        rw [call_once_loop1.body_2,hk,Sponge.bind_pair];dsimp only
        apply bind_step out;apply bind_step hz;apply bind_step hp;rfl
      have h' : inv (a.set i p) k.val := by
        refine ⟨by simp [la],?_⟩
        intro j _ hj
        by_cases e : i.val = j
        · subst j;simpa using (show Correct (bytes rho) (base.val+i.val) p from ⟨cp,ep⟩)
        · simpa only [Slice.set_val_eq,List.getElem_set_ne e] using good j (by omega) (by omega)
      obtain ⟨b,hb,eb⟩ := ih k (by omega) _ h'
      refine ⟨b,?_,eb⟩
      unfold call_once_loop1_2 at hb ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hb
  obtain ⟨a,h,la,g⟩ := go n.val 0#usize (by simp) u (by simp [inv,lu])
  exact ⟨a,h,la,fun j hj => g j hj (by omega)⟩

theorem serial (rho : Slice U8) (base : U16) (n : Usize) (limit : base.val+n.val ≤ 65536)
    (u : Rows) (lu : u.val.length = n.val) :
    ∃ a, sample rho u none base = ok (a,none) ∧ a.val.length = n.val ∧
      ∀ j (hj : j < a.val.length), Correct (bytes rho) (base.val+j) a.val[j] := by
  let v := Slice.new Polynomial
  obtain ⟨a,he,la,g⟩ := run rho base n limit u v lu
  let f : sample.Sample := ⟨rho,u,none,base,()⟩
  have count : u.len.wrapping_add v.len = n := by
    have lv : v.len.val = 0 := rfl
    obtain ⟨w,hw,ew⟩ := wrapping_add_ok u.len v.len (by rw [lv,Nat.add_zero];scalar_tac)
    rw [hw]
    apply UScalar.eq_of_val_eq
    rw [ew,lv,Nat.add_zero];simp [Slice.len,lu]
  have stop : call_once_loop0_2 rho u base 1#usize false v n 0#usize = ok (u,v,0#usize) := by
    unfold call_once_loop0_2
    rw [loop.eq_1];simp [call_once_loop0.body_2]
  have soft : call_once_2 f = ok ({f with first := a},f) := by
    rw [call_once_2,typenum.uint.UInt_5.Insts.TypenumMarker_traitsUnsigned.USIZE,
      ite_eq_right (by decide),bind_ok]
    simp only [f,Mono.unwrap_or_default_mut_slice,lift,bind_ok]
    rw [← count] at stop
    apply bind_step stop
    apply bind_step (show Mono.range_into_iter ⟨0#usize,u.len.wrapping_add v.len⟩ =
        ok ⟨0#usize,n⟩ by rw [count];rfl)
    apply bind_step he;rfl
  refine ⟨a,?_,la,g⟩
  rw [sample,new_portable,bind_ok,keccak.Keccak.with_backend_2,avx512_get,bind_ok,
    ite_eq_right (by decide),avx2_get,bind_ok,ite_eq_right (by decide)]
  erw [soft]
  simp [f]

end MlRelease87.Mask
