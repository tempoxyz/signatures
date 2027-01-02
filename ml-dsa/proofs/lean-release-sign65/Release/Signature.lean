import Release.ResponsePack
import Release.HintPack
import MlDsaGateB.Codec

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.hint ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams
namespace MlRelease65
open DecodeStrict Wire KeyMath Codec
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

theorem HintPack.weight_eq (h : Hint) :
    hintWeight (HintPack.view h) = (HintPack.positions h 6).length := by
  apply MlDsaGateB.Codec.hintWeight_eq (HintPack.view h) 6 (by simp [HintPack.view])
  intro i hi
  rw [getElem!_pos (HintPack.view h) _ (by simp [HintPack.view,hi])]
  simp [HintPack.view]

theorem HintPack.weight_refines (h : Hint) :
    ∃ k, HintMlDsa65.hamming_weight h = ok k ∧
      k.val = hintWeight (HintPack.view h) := by
  have lim : hintWeight (HintPack.view h) ≤ 1536 := by
    rw [HintPack.weight_eq,HintPack.positions,List.length_flatMap]
    have bound (is : List Nat) :
        (is.map (fun i => (HintPack.columns h i 256).length)).sum ≤ is.length * 256 := by
      induction is with
      | nil => simp
      | cons i is ih =>
        have t : (HintPack.columns h i 256).length ≤ 256 := by
          exact (List.length_filter_le _ _).trans (by simp)
        simp only [List.map_cons,List.sum_cons,List.length_cons];omega
    exact (bound (List.range 6)).trans (by simp)
  have eq : HintMlDsa65.hamming_weight h = UScalar.tryMk .Usize (hintWeight (HintPack.view h)) := by
    simp only [HintMlDsa65.hamming_weight,module_lattice.maybe_box.MaybeBox_2.Insts.CoreOpsDerefDeref.deref,
      Mono.ha_iter,core.slice.Slice.iter,Mono.iter_map,bind_ok,
      core.iter.traits.iterator.Iterator.sum_from_iter.default,Array.val_to_slice,List.drop_zero,
      HintPack.view,hintWeight,← _root_.Array.foldl_toList,List.foldl_map]
  rw [eq]
  have t := UScalar.tryMkOpt_eq .Usize (hintWeight (HintPack.view h))
  unfold UScalar.tryMk
  cases e : UScalar.tryMkOpt .Usize (hintWeight (HintPack.view h)) with
  | none => rw [e] at t;exfalso;apply t;unfold UScalar.inBounds;scalar_tac
  | some k => rw [e] at t;exact ⟨_,rfl,t.1⟩

def signatureBytes (s : ml_dsa.Signature) : Bytes :=
  encodeSig mlDsa65 (wire s.c_tilde)
    ((vectorView s.z.inner).map fun p => p.map centeredModQ) (HintPack.view s.h)

/-- Algorithm 26, including the two nested loops of HintBitPack. -/
theorem encode_sig_refines (s : ml_dsa.Signature)
    (hz : All (inRange 524287 524288) s.z.inner)
    (hh : hintWeight (HintPack.view s.h) ≤ mlDsa65.omega) :
    ∃ out, ml_dsa.SignatureMlDsa65.encode s = ok out ∧ wire out = signatureBytes s := by
  obtain ⟨z,hz',ez⟩ := encode_z_refines _ hz
  rw [HintPack.weight_eq] at hh
  obtain ⟨h,hh',eh⟩ := HintPack.bit_pack_refines s.h hh
  obtain ⟨a,ha,ea⟩ := concat s.c_tilde z
  obtain ⟨out,ho,eo⟩ := concat a h
  refine ⟨out,?_,?_⟩
  · rw [ml_dsa.SignatureMlDsa65.encode,ha_clone_u8_ok,bind_ok,
      module_lattice.maybe_box.MaybeBox_1.Insts.CoreOpsDerefDeref.deref,bind_ok,hz',bind_ok,
      hh',bind_ok,concat_sig]
    apply bind_step ha; exact ho
  · rw [eo,ea,ez,eh];rfl

end MlRelease65
