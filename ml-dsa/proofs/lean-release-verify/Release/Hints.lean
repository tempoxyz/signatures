import Release.HintRows

/-! The ML-DSA-44 Hint::bit_unpack specialization consumes fixed-width
arrays. Refinement includes the rejection cases and the entire logical matrix. -/

namespace MlRelease.DecodeStrict
open MlRelease.Wire
open Aeneas Aeneas.Std Result ml_dsa_gate_a MlRelease.HintFacts

theorem split_eq {n m k : Usize} (a : Array Std.U8 n) (hs : m.val + k.val = n.val) :
    ∃ x y, ReleaseAdapters.splitRef a hs = ok (x,y) ∧ x.val = a.val.take m.val ∧ y.val = a.val.drop m.val := by
  unfold ReleaseAdapters.splitRef
  exact ⟨_, _, rfl, Array.from_val _ _, Array.from_val _ _⟩

theorem empty_eq {n : Usize} :
    Mono.ha_default = ok (Array.repeat n zeroRow) := by
  simp [Mono.ha_default, Mono.MonoDefault.default, zeroRow]

theorem unpack_eq (p : Spec.Fips204.Params) {n m k : Usize} (a : Array Std.U8 n)
    (hs : m.val + k.val = n.val) (ho : p.omega = m.val) (hk : p.k = k.val) :
    ∃ (x : Array Std.U8 m) (y : Array Std.U8 k) (b : Bool) (out : Rows),
      ReleaseAdapters.splitRef a hs = ok (x,y) ∧
      ml_dsa.hint.unpack_rows x.to_slice y.to_slice (Array.repeat k zeroRow).to_slice = ok (b,out) ∧
      Spec.Fips204.hintBitUnpack p (wire a) =
        if b then some (rowsView (Array.from_slice (Array.repeat k zeroRow) out).val) else none := by
  obtain ⟨x,y,he,hx,hy⟩ := split_eq a hs
  have hlen : (wire a).length = p.omega + p.k := by simp [wire, a.property, ho, hk, hs]
  have htake : (wire a).take p.omega = x.to_slice.val.map byte := by
    simp [wire, ho, Array.to_slice, hx]
  have hdrop : (wire a).drop p.omega = y.to_slice.val.map byte := by
    simp [wire, ho, Array.to_slice, hy]
  obtain ⟨b,out,hout,hl,hv⟩ := loop_spec p _ _ _ hlen htake hdrop p.k 0#usize 0#usize
    [] (Array.repeat k zeroRow).to_slice (by simp) (by simp) (by simp)
    (by simp only [Array.to_slice, Slice.from_val, Array.repeat_val, hk, List.nil_append]) rfl
  refine ⟨x,y,b,out,he,hout,?_⟩
  rw [Array.from_slice_val _ _ (hl.trans hk)]
  exact hv

theorem hint44_refines (a : Array Std.U8 84#usize) :
    ∃ o, ml_dsa.hint.HintMlDsa44.bit_unpack a = ok o ∧
      o.map (fun h => rowsView h.inner.val) = Spec.Fips204.hintBitUnpack Spec.Fips204.mlDsa44 (wire a) := by
  obtain ⟨x,y,b,out,hs,hr,hv⟩ := unpack_eq Spec.Fips204.mlDsa44
    (m := 80#usize) (k := 4#usize) a (by decide) rfl rfl
  unfold ml_dsa.hint.HintMlDsa44.bit_unpack
  unfold ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.split_hint
    hybrid_array.Array_12U8UInt_46UInt_47UInt_48UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B1B0B0.split_ref
    ml_dsa.hint.Hint.Insts.CoreDefaultDefault.default
    module_lattice.maybe_box.MaybeBox_3ArrayArrayBool2564.new
    module_lattice.maybe_box.MaybeBox_3.Insts.CoreOpsDerefDerefMut.deref_mut
  cases b <;> simp only [hs, empty_eq, bind_ok, Mono.ha_as_slice, Mono.ha_as_mut_slice,
    Array.to_slice_mut, Bool.false_eq_true, ↓reduceIte, hv] <;> simp [hr]

end MlRelease.DecodeStrict
