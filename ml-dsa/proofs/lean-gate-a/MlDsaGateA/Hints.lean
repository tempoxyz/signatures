import MlDsaGateA.HintRows

/-! The three production Hint::bit_unpack specializations consume fixed-width
arrays. Refinement includes the rejection cases and the entire logical matrix. -/

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ml_dsa_gate_a MlDsaGateA.HintFacts

theorem split_eq {n m k : Usize} (a : Array Std.U8 n) (hs : m.val + k.val = n.val) :
    ∃ x y, splitRef a hs = ok (x,y) ∧ x.val = a.val.take m.val ∧ y.val = a.val.drop m.val := by
  unfold splitRef
  exact ⟨_, _, rfl, Array.from_val _ _, Array.from_val _ _⟩

theorem empty_eq {n : Usize} :
    Mono.ha_default = ok (Array.repeat n zeroRow) := by
  simp [Mono.ha_default, Mono.MonoDefault.default, zeroRow]

theorem unpack_eq (p : Spec.Fips204.Params) {n m k : Usize} (a : Array Std.U8 n)
    (hs : m.val + k.val = n.val) (ho : p.omega = m.val) (hk : p.k = k.val) :
    ∃ (x : Array Std.U8 m) (y : Array Std.U8 k) (b : Bool) (out : Rows),
      splitRef a hs = ok (x,y) ∧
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
    hybrid_array.Array_11U8UInt_71UInt_72UInt_73UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B1B0B0.split_ref
    ml_dsa.hint.Hint.Insts.CoreDefaultDefault.default
    module_lattice.maybe_box.MaybeBox_11ArrayArrayBool2564.new
    module_lattice.maybe_box.MaybeBox_11.Insts.CoreOpsDerefDerefMut.deref_mut
  cases b <;> simp only [hs, empty_eq, bind_ok, Mono.ha_as_slice, Mono.ha_as_mut_slice,
    Array.to_slice_mut, Bool.false_eq_true, ↓reduceIte, hv] <;> simp [hr]

theorem hint44_strict (a b : Array Std.U8 84#usize) (h : ml_dsa.hint.Hint)
    (ha : ml_dsa.hint.HintMlDsa44.bit_unpack a = ok (some h))
    (hb : ml_dsa.hint.HintMlDsa44.bit_unpack b = ok (some h)) : a = b := by
  obtain ⟨x,hx,hv⟩ := hint44_refines a
  obtain ⟨y,hy,hw⟩ := hint44_refines b
  rw [ha, Result.ok.injEq] at hx
  rw [hb, Result.ok.injEq] at hy
  subst x; subst y
  exact wire_injective (spec_strict Spec.Fips204.mlDsa44 (by decide) _ _ _ hv.symm hw.symm)

theorem hint65_refines (a : Array Std.U8 61#usize) :
    ∃ o, ml_dsa.hint.Hint_1MlDsa65.bit_unpack a = ok o ∧
      o.map (fun h => rowsView h.inner.val) = Spec.Fips204.hintBitUnpack Spec.Fips204.mlDsa65 (wire a) := by
  obtain ⟨x,y,b,out,hs,hr,hv⟩ := unpack_eq Spec.Fips204.mlDsa65
    (m := 55#usize) (k := 6#usize) a (by decide) rfl rfl
  unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack
  unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_hint
    hybrid_array.Array_15U8UInt_26UInt_27UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B0B1.split_ref
    ml_dsa.hint.Hint_1.Insts.CoreDefaultDefault.default
    module_lattice.maybe_box.MaybeBox_12ArrayArrayBool2566.new
    module_lattice.maybe_box.MaybeBox_12.Insts.CoreOpsDerefDerefMut.deref_mut
  cases b <;> simp only [hs, empty_eq, bind_ok, Mono.ha_as_slice, Mono.ha_as_mut_slice,
    Array.to_slice_mut, Bool.false_eq_true, ↓reduceIte, hv] <;> simp [hr]

theorem hint65_strict (a b : Array Std.U8 61#usize) (h : ml_dsa.hint.Hint_1)
    (ha : ml_dsa.hint.Hint_1MlDsa65.bit_unpack a = ok (some h))
    (hb : ml_dsa.hint.Hint_1MlDsa65.bit_unpack b = ok (some h)) : a = b := by
  obtain ⟨x,hx,hv⟩ := hint65_refines a
  obtain ⟨y,hy,hw⟩ := hint65_refines b
  rw [ha, Result.ok.injEq] at hx
  rw [hb, Result.ok.injEq] at hy
  subst x; subst y
  exact wire_injective (spec_strict Spec.Fips204.mlDsa65 (by decide) _ _ _ hv.symm hw.symm)

theorem hint87_refines (a : Array Std.U8 83#usize) :
    ∃ o, ml_dsa.hint.Hint_2MlDsa87.bit_unpack a = ok o ∧
      o.map (fun h => rowsView h.inner.val) = Spec.Fips204.hintBitUnpack Spec.Fips204.mlDsa87 (wire a) := by
  obtain ⟨x,y,b,out,hs,hr,hv⟩ := unpack_eq Spec.Fips204.mlDsa87
    (m := 75#usize) (k := 8#usize) a (by decide) rfl rfl
  unfold ml_dsa.hint.Hint_2MlDsa87.bit_unpack
  unfold ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.split_hint
    hybrid_array.Array_18U8UInt_99UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B1B1.split_ref
    ml_dsa.hint.Hint_2.Insts.CoreDefaultDefault.default
    module_lattice.maybe_box.MaybeBox_13ArrayArrayBool2568.new
    module_lattice.maybe_box.MaybeBox_13.Insts.CoreOpsDerefDerefMut.deref_mut
  cases b <;> simp only [hs, empty_eq, bind_ok, Mono.ha_as_slice, Mono.ha_as_mut_slice,
    Array.to_slice_mut, Bool.false_eq_true, ↓reduceIte, hv] <;> simp [hr]

theorem hint87_strict (a b : Array Std.U8 83#usize) (h : ml_dsa.hint.Hint_2)
    (ha : ml_dsa.hint.Hint_2MlDsa87.bit_unpack a = ok (some h))
    (hb : ml_dsa.hint.Hint_2MlDsa87.bit_unpack b = ok (some h)) : a = b := by
  obtain ⟨x,hx,hv⟩ := hint87_refines a
  obtain ⟨y,hy,hw⟩ := hint87_refines b
  rw [ha, Result.ok.injEq] at hx
  rw [hb, Result.ok.injEq] at hy
  subst x; subst y
  exact wire_injective (spec_strict Spec.Fips204.mlDsa87 (by decide) _ _ _ hv.symm hw.symm)

end MlDsaGateA.DecodeStrict
