import MlDsaGateA.ZPolys

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a module_lattice.algebra
set_option linter.concreteInstances false

theorem z_append (p : Spec.Fips204.Params) (ys : List UInt8) (j : Nat)
    (xs : List Polynomial) (x : Polynomial) (h : zFold p ys j = some (zView xs))
    (hx : Spec.Fips204.bitUnpackZPoly p ys.toArray (p.lambdaBytes + j*p.zPolyBytes) =
      some (x.val.map center).toArray) :
    zFold p ys (j+1) = some (zView (xs ++ [x])) := by
  unfold zFold at h ⊢
  rw [List.range_succ, List.foldl_append, h]
  simp [zView, hx]

/-- The vector loop consumes exactly one fixed-width block per iteration.
The two loop equations below are discharged by unfolding the generated bodies. -/
theorem z_vector_loop {n w N : Usize} (p : Spec.Fips204.Params) (enc : Array Std.U8 N)
    (ys : List UInt8) (hn : n.val = p.l) (hw : w.val = p.zPolyBytes) (hN : N.val = n.val * w.val)
    (he : wire enc = (ys.drop p.lambdaBytes).take (p.l * p.zPolyBytes))
    (hl : ys.length = p.sigBytes)
    (decode : Array Std.U8 w → Result Polynomial) (hd : PolyAgreement p decode)
    (body : Range → Vec n → Result (ControlFlow (Range × Vec n) (Vec n)))
    (doneCase : ∀ (i : Usize) out, ¬ i.val < n.val →
      body {start := i, «end» := n} out = ok (done out))
    (step : ∀ (i i' : Usize) (out : Vec n) (_ : i.val < n.val)
      (a b : Usize) (s : Slice Std.U8) (hsize : s.val.length = w.val) (poly : Polynomial),
      Mono.range_next_usize {start := i, «end» := n} = ok (some i, {start := i', «end» := n}) →
      Usize.wrapping_mul i w = a → Usize.wrapping_add a w = b →
      Mono.array_index_range enc {start := a, «end» := b} = ok s →
      decode (Array.from s.val hsize) = ok poly →
      body {start := i, «end» := n} out = ok (cont ({start := i', «end» := n}, out.set i poly)))
    (rem : Nat) (i : Usize) (hrem : i.val + rem = n.val) (out : Vec n)
    (hc : ∀ x ∈ out.val.take i.val, canonicalPoly x)
    (hp : zFold p ys i.val = some (zView (out.val.take i.val))) :
    ∃ v, loop (fun (it, v) => body it v) ({start := i, «end» := n}, out) = ok v ∧
      (∀ x ∈ v.val, canonicalPoly x) ∧ zFold p ys p.l = some (zView v.val) := by
  induction rem generalizing i out with
  | zero =>
    have hi : i.val = n.val := by omega
    rw [hi, List.take_of_length_le (by rw [out.property])] at hc hp
    refine ⟨out,?_,hc,hn ▸ hp⟩
    rw [loop]; dsimp only; rw [doneCase i out (by omega), bind_ok]
  | succ rem ih =>
    have hil : i.val < n.val := by omega
    obtain ⟨i',hnext,hi'⟩ := range_next_lt i n hil
    have hlim : i.val * w.val + w.val ≤ N.val := by
      rw [hN, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hil
    have hmax : N.val ≤ Usize.max := by scalar_tac
    obtain ⟨a,ha,hva⟩ := wrapping_mul_ok i w (by omega)
    obtain ⟨b,hb,hvb⟩ := wrapping_add_ok a w (by omega)
    obtain ⟨s,hs,hsv⟩ := array_index_range_ok enc a b (by omega) (by omega)
    have hsize : s.val.length = w.val := by
      rw [hsv,List.length_take,List.length_drop,enc.property]; omega
    rw [hn,hw] at hN
    rw [hw] at hlim hva hvb
    have hslice : (Array.from s.val hsize).val.map byte =
        (ys.drop (p.lambdaBytes + i.val*p.zPolyBytes)).take p.zPolyBytes := by
      unfold wire at he
      rw [Array.from_val, hsv, List.map_take, List.map_drop, he, List.drop_take, List.drop_drop,
        List.take_take, show b.val-a.val = p.zPolyBytes by omega, hva, Nat.min_eq_left (by omega)]
    obtain ⟨poly,hpoly,hc',hv⟩ := hd _ ys _ hslice (by unfold Spec.Fips204.Params.sigBytes at hl; omega)
    have hbody := step i i' out hil a b s hsize poly hnext ha hb hs hpoly
    have hwrite : (out.set i poly).val.take i'.val = out.val.take i.val ++ [poly] := by
      rw [hi',Array.set_val_eq,prefix_write _ _ _ (by rw [out.property]; exact hil)]
    obtain ⟨res,hr,hres⟩ := ih i' (by omega) (out.set i poly)
      (by rw [hwrite]; simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]; exact ⟨hc,hc'⟩)
      (by rw [hwrite,hi']; exact z_append p ys _ _ _ hp hv)
    refine ⟨res,?_,hres⟩
    rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hr

variable [calls : Calls]

theorem z44_agrees : ZAgreement (n := 4#usize) Spec.Fips204.mlDsa44
    ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.decode_z := by
  intro enc ys hl he
  obtain ⟨out,hd⟩ := vec_default (n := 4#usize)
  obtain ⟨v,hv,hspec⟩ := z_vector_loop (n := 4#usize) (w := 576#usize) Spec.Fips204.mlDsa44 enc ys
    rfl rfl (by decide) he hl poly18 (poly18_eq _ rfl)
    (module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body enc 576#usize)
    (fun i out h => by
      simp [module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body, range_next_ge i 4#usize h])
    (fun i i' out hil a b s hsize poly hn ha hb hs hpoly => by
      unfold module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body
      unfold poly18 at hpoly
      have hlen : s.len = 576#usize := UScalar.eq_of_val_eq ((Slice.len_val s).trans hsize)
      simp [hn, ha, hb, lift, hs, hlen, ha_index_mut_ok out i hil, Mono.try_shared_array,
        core.array.TryFromSharedArraySlice.try_from, Mono.result_expect, hpoly])
    4 0#usize rfl out (by simp) (by simp [zFold,zView])
  refine ⟨v,?_,hspec⟩
  unfold ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.decode_z
    module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop
    typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE
    typenum.uint.UInt_69.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [hd, Mono.range_into_iter, bind_ok]
  apply bind_step hv; rfl

theorem z65_agrees : ZAgreement (n := 5#usize) Spec.Fips204.mlDsa65
    ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z := by
  intro enc ys hl he
  obtain ⟨out,hd⟩ := vec_default (n := 5#usize)
  obtain ⟨v,hv,hspec⟩ := z_vector_loop (n := 5#usize) (w := 640#usize) Spec.Fips204.mlDsa65 enc ys
    rfl rfl (by decide) he hl poly20 (poly20_eq _ rfl)
    (module_lattice.algebra.Vector_2.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body enc 640#usize)
    (fun i out h => by
      simp [module_lattice.algebra.Vector_2.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body, range_next_ge i 5#usize h])
    (fun i i' out hil a b s hsize poly hn ha hb hs hpoly => by
      unfold module_lattice.algebra.Vector_2.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body
      unfold poly20 at hpoly
      have hlen : s.len = 640#usize := UScalar.eq_of_val_eq ((Slice.len_val s).trans hsize)
      simp [hn, ha, hb, lift, hs, hlen, ha_index_mut_ok out i hil, Mono.try_shared_array,
        core.array.TryFromSharedArraySlice.try_from, Mono.result_expect, hpoly])
    5 0#usize rfl out (by simp) (by simp [zFold,zView])
  refine ⟨v,?_,hspec⟩
  unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z
    module_lattice.algebra.Vector_2.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    module_lattice.algebra.Vector_2.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop
    typenum.uint.UInt_8.Insts.TypenumMarker_traitsUnsigned.USIZE
    typenum.uint.UInt_63.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [hd, Mono.range_into_iter, bind_ok]
  apply bind_step hv; rfl

theorem z87_agrees : ZAgreement (n := 7#usize) Spec.Fips204.mlDsa87
    ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.decode_z := by
  intro enc ys hl he
  obtain ⟨out,hd⟩ := vec_default (n := 7#usize)
  obtain ⟨v,hv,hspec⟩ := z_vector_loop (n := 7#usize) (w := 640#usize) Spec.Fips204.mlDsa87 enc ys
    rfl rfl (by decide) he hl poly20 (poly20_eq _ rfl)
    (module_lattice.algebra.Vector_4.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body enc 640#usize)
    (fun i out h => by
      simp [module_lattice.algebra.Vector_4.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body, range_next_ge i 7#usize h])
    (fun i i' out hil a b s hsize poly hn ha hb hs hpoly => by
      unfold module_lattice.algebra.Vector_4.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body
      unfold poly20 at hpoly
      have hlen : s.len = 640#usize := UScalar.eq_of_val_eq ((Slice.len_val s).trans hsize)
      simp [hn, ha, hb, lift, hs, hlen, ha_index_mut_ok out i hil, Mono.try_shared_array,
        core.array.TryFromSharedArraySlice.try_from, Mono.result_expect, hpoly])
    7 0#usize rfl out (by simp) (by simp [zFold,zView])
  refine ⟨v,?_,hspec⟩
  unfold ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.decode_z
    module_lattice.algebra.Vector_4.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    module_lattice.algebra.Vector_4.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop
    typenum.uint.UInt_29.Insts.TypenumMarker_traitsUnsigned.USIZE
    typenum.uint.UInt_63.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [hd, Mono.range_into_iter, bind_ok]
  apply bind_step hv; rfl

end MlDsaGateA.DecodeStrict
