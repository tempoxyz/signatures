import Release.SecretPack

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.signing ml_dsa.MlDsa44.Insts.Ml_dsaParamSigningKeyParams
namespace MlRelease.Codec
open Wire DecodeStrict Power KeyMath
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

def SmallVec (v : Vec) := ∀ p ∈ v.val, Secret.Good p

theorem eta_rows (v : Vec) (hv : SmallVec v) :
    ∃ out, encode_s1 v = ok out ∧ encode_s2 v = ok out ∧
      wire out = (List.range 4).flatMap fun j => bitPackEtaPoly mlDsa44 (vectorView v)[j]! := by
  have good : All (inRange 2 2) v := by
    intro p hp x hx
    have e := (hv p hp).2 x.val (by
      rw [residues,List.mem_toArray];exact List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact e
  obtain ⟨rows,out,hr,ho,eo⟩ := collect_refines 3 2 2 96#usize 384#usize (by decide) rfl rfl v good
  have h : encode_s1 v = ok out := by
    rw [encode_s1,module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_4UInt_5UTermB1B0UInt_4UInt_5UTermB1B0.pack,Mono.ha_iter,core.slice.Slice.iter,bind_ok,Mono.iter_map,bind_ok,
      core.iter.traits.iterator.Iterator.collect_from_iter.default]
    apply bind_step hr;exact ho
  exact ⟨out,h,h,eo⟩

theorem low_rows (v : Vec) (hv : All Low v) :
    ∃ out, encode_t0 v = ok out ∧
      wire out = (List.range 4).flatMap fun j => bitPackT0Poly (vectorView v)[j]! := by
  obtain ⟨rows,out,hr,ho,eo⟩ := collect_refines 13 4095 4096 416#usize 1664#usize
    (by decide) rfl rfl v hv
  refine ⟨out,?_,eo⟩
  rw [encode_t0,module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_41UInt_42UInt_43UInt_44UInt_45UInt_46UInt_47UInt_48UInt_49UInt_50UInt_32UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1UInt_51UInt_52UInt_53UInt_54UInt_22UInt_23UInt_24UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0.pack,Mono.ha_iter,core.slice.Slice.iter,bind_ok,Mono.iter_map,bind_ok,
    core.iter.traits.iterator.Iterator.collect_from_iter_1.default]
  apply bind_step hr;exact ho

theorem encode_sk_refines (key : ExpandedSigningKey) (h1 : SmallVec key.s1)
    (h2 : SmallVec key.s2) (h0 : All Low key.t0) :
    ∃ out, ExpandedSigningKeyMlDsa44.to_expanded key = ok out ∧
      wire out = encodeSk mlDsa44 (wire key.rho) (wire key.K) (wire key.tr)
        (vectorView key.s1) (vectorView key.s2) (vectorView key.t0) := by
  obtain ⟨s,hs,_,es⟩ := eta_rows _ h1
  obtain ⟨t,_,ht,et⟩ := eta_rows _ h2
  obtain ⟨u,hu,eu⟩ := low_rows _ h0
  obtain ⟨a,ha,ea⟩ := concat key.rho key.K
  obtain ⟨b,hb,eb⟩ := concat a key.tr
  obtain ⟨c,hc,ec⟩ := concat b s
  obtain ⟨d,hd,ed⟩ := concat c t
  obtain ⟨out,ho,eo⟩ := concat d u
  refine ⟨out,?_,?_⟩
  · simp only [ExpandedSigningKeyMlDsa44.to_expanded,hs,ht,hu,ha_clone_u8_ok,bind_ok,concat_sk]
    apply bind_step ha
    apply bind_step hb
    apply bind_step hc
    apply bind_step hd
    exact ho
  · rw [eo,ed,ec,eb,ea,es,et,eu]; rfl

end MlRelease.Codec
