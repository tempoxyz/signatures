import Release.SecretPack

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.signing ml_dsa.MlDsa65.Insts.Ml_dsaParamSigningKeyParams
namespace MlRelease.Codec
open Wire DecodeStrict Power KeyMath
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

def SmallVec {r : Usize} (v : Array Polynomial r) := ∀ p ∈ v.val, Secret.Good p

theorem eta_s1 (v : module_lattice.algebra.Vector) (hv : SmallVec v) :
    ∃ out, encode_s1 v = ok out ∧
      wire out = (List.range 5).flatMap fun j => bitPackEtaPoly mlDsa65 (vectorView v)[j]! := by
  have good : All (inRange 4 4) v := by
    intro p hp x hx
    have e := (hv p hp).2 x.val (by
      rw [residues,List.mem_toArray];exact List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact e
  obtain ⟨rows,out,hr,ho,eo⟩ := collect_refines 4 4 4 128#usize 640#usize (by decide) rfl rfl v good
  have h : encode_s1 v = ok out := by
    rw [encode_s1,module_lattice.algebra.Vector.Insts.Ml_dsaEncodeBitPackUInt_3UInt_4UInt_5UTermB1B0B0UInt_3UInt_4UInt_5UTermB1B0B0.pack,Mono.ha_iter,core.slice.Slice.iter,bind_ok,Mono.iter_map,bind_ok,
      core.iter.traits.iterator.Iterator.collect_from_iter.default]
    apply bind_step hr;exact ho
  exact ⟨out,h,eo⟩

theorem eta_s2 (v : Vec) (hv : SmallVec v) :
    ∃ out, encode_s2 v = ok out ∧
      wire out = (List.range 6).flatMap fun j => bitPackEtaPoly mlDsa65 (vectorView v)[j]! := by
  have good : All (inRange 4 4) v := by
    intro p hp x hx
    have e := (hv p hp).2 x.val (by
      rw [residues,List.mem_toArray];exact List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact e
  obtain ⟨rows,out,hr,ho,eo⟩ := collect_refines 4 4 4 128#usize 768#usize (by decide) rfl rfl v good
  have h : encode_s2 v = ok out := by
    rw [encode_s2,module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_3UInt_4UInt_5UTermB1B0B0UInt_3UInt_4UInt_5UTermB1B0B0.pack,Mono.ha_iter,core.slice.Slice.iter,bind_ok,Mono.iter_map,bind_ok,
      core.iter.traits.iterator.Iterator.collect_from_iter_1.default]
    apply bind_step hr;exact ho
  exact ⟨out,h,eo⟩

theorem low_rows (v : Vec) (hv : All Low v) :
    ∃ out, encode_t0 v = ok out ∧
      wire out = (List.range 6).flatMap fun j => bitPackT0Poly (vectorView v)[j]! := by
  obtain ⟨rows,out,hr,ho,eo⟩ := collect_refines 13 4095 4096 416#usize 2496#usize
    (by decide) rfl rfl v hv
  refine ⟨out,?_,eo⟩
  rw [encode_t0,module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_58UInt_59UInt_60UInt_61UInt_62UInt_63UInt_22UInt_23UInt_13UInt_14UInt_15UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1UInt_64UInt_65UInt_66UInt_67UInt_24UInt_25UInt_26UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0.pack,Mono.ha_iter,core.slice.Slice.iter,bind_ok,Mono.iter_map,bind_ok,
    core.iter.traits.iterator.Iterator.collect_from_iter_2.default]
  apply bind_step hr;exact ho

theorem encode_sk_refines (key : ExpandedSigningKey) (h1 : SmallVec key.s1)
    (h2 : SmallVec key.s2) (h0 : All Low key.t0) :
    ∃ out, ExpandedSigningKeyMlDsa65.to_expanded key = ok out ∧
      wire out = encodeSk mlDsa65 (wire key.rho) (wire key.K) (wire key.tr)
        (vectorView key.s1) (vectorView key.s2) (vectorView key.t0) := by
  obtain ⟨s,hs,es⟩ := eta_s1 _ h1
  obtain ⟨t,ht,et⟩ := eta_s2 _ h2
  obtain ⟨u,hu,eu⟩ := low_rows _ h0
  obtain ⟨a,ha,ea⟩ := concat key.rho key.K
  obtain ⟨b,hb,eb⟩ := concat a key.tr
  obtain ⟨c,hc,ec⟩ := concat b s
  obtain ⟨d,hd,ed⟩ := concat c t
  obtain ⟨out,ho,eo⟩ := concat d u
  refine ⟨out,?_,?_⟩
  · simp only [ExpandedSigningKeyMlDsa65.to_expanded,hs,ht,hu,ha_clone_u8_ok,bind_ok,concat_sk]
    apply bind_step ha
    apply bind_step hb
    apply bind_step hc
    apply bind_step hd
    exact ho
  · rw [eo,ed,ec,eb,ea,es,et,eu]; rfl

end MlRelease.Codec
