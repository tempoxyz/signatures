import Release.Xmss

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Fips205
open slh_dsa_gate_a.slh_dsa.hypertree.HypertreeParams.ht_verify

namespace SlhRelease.Ht
open Direct Sponge
set_option maxHeartbeats 100000
set_option maxRecDepth 5000

abbrev Sig := Array slh_dsa.xmss.XmssSig 7#usize
abbrev Word := zerocopy.byteorder.U32
abbrev Long := zerocopy.byteorder.U64
def zero : Word := ⟨0#u32⟩

def addr (j : U32) (tree : U64) : Wots.Address :=
  ⟨⟨j⟩,zero,⟨tree⟩,zero,zero,zero,zero⟩

def stateAt (seed : Bytes) (sig : Sig) (x : Node) (tree : U64) (leaf : U32) (n : Nat) :=
  (List.range n).foldl (fun (st : Bytes × Nat × Nat) j =>
    let (node,t,l) := st
    let a := {Adrs.zero with layer := j,tree := t}
    let chunk := ((htBytes sig).drop (j*704)).take 704
    (xmssPkFromSig shake_128s l chunk node seed a,t >>> 9,t % 512))
    (Split.bytes x,tree.val,leaf.val)

theorem level (s : Suite) (seed : Bytes) (hs : Prepared s seed) (sig : Sig)
    (x : Node) (tree : U64) (leaf : U32) (j : U32) (hj : j.val < 7)
    (r : Node) (t : U64) (l : U32)
    (e : stateAt seed sig x tree leaf j.val = (Split.bytes r,t.val,l.val)) :
    ∃ y, slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default s l
        (sig.val[j.val]'(by simp;omega)) r (addr j t) = ok y ∧
      stateAt seed sig x tree leaf (j.val+1) = (Split.bytes y,t.val / 512,t.val % 512) := by
  obtain ⟨y,hy,ey⟩ := xmss_pk_from_sig_refines s seed hs (sig.val[j.val]'(by simp;omega))
    l r (addr j t) rfl rfl rfl
  have ev : Wots.view (addr j t) = {Adrs.zero with layer := j.val,tree := t.val} := by
    simp [Wots.view,addr,zero,Adrs.zero]
  rw [ev] at ey
  have chunk : ((htBytes sig).drop (j.val*704)).take 704 = xmssBytes (sig.val[j.val]'(by simp;omega)) :=
    fixed_chunk sig.val xmssBytes 704 xmss_length _ (by simp;omega)
  refine ⟨y,hy,?_⟩
  unfold stateAt at e ⊢
  rw [List.range_succ,List.foldl_append,e,List.foldl_cons,List.foldl_nil]
  dsimp only
  rw [chunk,ey,Nat.shiftRight_eq_div_pow]

def mask (t : U64) :=
  t &&& U64.wrapping_sub (U64.wrapping_shl 1#u64 9#u32) 1#u64

def up (t : U64) := U64.wrapping_shr t (UScalar.cast .U32 9#u64)

theorem indices (t : U64) :
    Mono.try_u32 (mask t) = ok (.Ok (UScalar.cast .U32 (mask t))) ∧
    (UScalar.cast .U32 (mask t)).val = t.val % 512 ∧ (up t).val = t.val / 512 := by
  have em : (mask t).val = t.val % 512 := by
    change (t.bv &&& 511#64).toNat = _
    rw [BitVec.toNat_and,UScalar.bv_toNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 9
  have hb : (mask t).val < 512 := by rw [em];omega
  refine ⟨?_,?_,?_⟩
  · rw [Mono.try_u32,core.num.tryFromUScalar,ite_eq_left (by scalar_tac)]
  · change ((mask t).bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega),em]
  · change (t.bv >>> (9 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,UScalar.bv_toNat]

theorem pass (s : Suite) (seed : Bytes) (hs : Prepared s seed) (sig : Sig)
    (x : Node) (tree : U64) (leaf : U32) (j k : U32) (hj : j.val < 7)
    (hk : Mono.range_next_u32 ⟨j,7#u32⟩ = ok (some j,⟨k,7#u32⟩))
    (r : Node) (t : U64) (l : U32) (u : Word) (v : Long)
    (e : stateAt seed sig x tree leaf j.val = (Split.bytes r,t.val / 512,t.val % 512)) :
    ∃ (y : Node) (nt : U64) (nl : U32),
      default_loop.body s sig zero zero zero zero zero ⟨j,7#u32⟩ t l u v r =
        ok (.cont (⟨k,7#u32⟩,nt,nl,⟨j⟩,⟨nt⟩,y)) ∧
      stateAt seed sig x tree leaf (j.val+1) = (Split.bytes y,nt.val / 512,nt.val % 512) := by
  obtain ⟨ht,el,et⟩ := indices t
  rw [← et,← el] at e
  obtain ⟨y,hy,ey⟩ := level s seed hs sig x tree leaf j hj r (up t) (UScalar.cast .U32 (mask t)) e
  let i := UScalar.cast .Usize j
  have ei : i.val = j.val := Advance.cast_index j (by omega)
  have read : Mono.ha_index_usize sig i = ok (sig.val[j.val]'(by simp;omega)) := by
    rw [Mono.ha_index_usize,read_element _ _ (by simp;omega)];simp only [ei]
  refine ⟨y,up t,UScalar.cast .U32 (mask t),?_,ey⟩
  rw [default_loop.body,hk,bind_pair]; dsimp only
  simp only [typenum.uint.UInt_12.Insts.TypenumMarker_traitsUnsigned.U32,
    typenum.uint.UInt_12.Insts.TypenumMarker_traitsUnsigned.U64,lift,bind_ok]
  erw [ht,bind_ok,Mono.result_expect,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
    zerocopy.byteorder.U64BigEndian.set,bind_ok,read,bind_ok,hy,bind_ok]
  rfl

end SlhRelease.Ht
