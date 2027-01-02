import Release.Montgomery
import Release.Parallel

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery module_lattice.algebra
namespace MlRelease.Montgomery
set_option maxHeartbeats 2500000

theorem params_ok : params = ok
    { q := 8380417#i32, qinv := 58728449#i32, r_mod_q := 4193792#u32,
      r2 := 2365951#i32, r2_qinv := 2145647103#i32, q_i64 := 8380417#i64 } := by
  unfold params
  rw [montgomery_constants, bind_ok]
  unfold I32.Insts.Module_latticeMontgomeryLane.from_unsigned
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
  rw [show UScalar.hcast .I32 8380417#u32 = 8380417#i32 by decide]
  simp only [bind_ok, Mono.partial_eq_eq, Mono.MonoPartialEq.eq,
    beq_self_eq_true, massert, ↓reduceIte]

/-- Both transforms start from the same signed coefficients. -/
theorem signed_input (f : Array Elem 256#usize)
    (hf : ∀ x ∈ f.val, x.val < Spec.Ntt.q) :
    ∃ a : Array I32 256#usize,
      Mono.array_from_fn_mut 256#usize
        ntt.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut f = ok a ∧
      Mono.array_from_fn_mut 256#usize
        ntt_inverse.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut f = ok a ∧
      a.val.map (·.val) = f.val.map (fun x => (x.val : Int)) := by
  let a : Array I32 256#usize := Array.from (f.val.map (UScalar.hcast .I32)) (by simp)
  refine ⟨a, ?_, ?_, ?_⟩
  · apply tabulate
    intro i hi
    simp only [ntt.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut, Mono.ha_index_usize,
      read_element f i hi, bind_ok, signed, I32.Insts.Module_latticeMontgomeryLane.from_unsigned,
      a, Array.from_val, List.getElem_map]
  · apply tabulate
    intro i hi
    simp only [ntt_inverse.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut, Mono.ha_index_usize,
      read_element f i hi, bind_ok, signed, I32.Insts.Module_latticeMontgomeryLane.from_unsigned,
      a, Array.from_val, List.getElem_map]
  · simp only [a, Array.from_val, List.map_map]
    apply List.map_congr_left
    intro x hx
    have h := hf x hx
    change x.bv.toNat < 8380417 at h
    change x.bv.toInt = (x.bv.toNat : Int)
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by change 2 * x.bv.toNat < 2^32; omega)]

private theorem canonical_lane (x : BitVec 32)
    (hx : -8380417 ≤ x.toInt ∧ x.toInt < 8380417) :
    ((x + (x.sshiftRight 31 &&& 8380417#32)).toNat : Int) = x.toInt % (Spec.Ntt.q : Int) := by
  change _ = x.toInt % 8380417
  by_cases h : x.toInt < 0
  · have em : x.sshiftRight 31 = BitVec.allOnes 32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      change _ = (-1 : Int); omega
    rw [em, BitVec.allOnes_and, BitVec.toNat_add, show (8380417#32).toNat = 8380417 by decide]
    have hlt := x.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hx h ⊢
    split <;> omega
  · have em : x.sshiftRight 31 = 0#32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      change _ = (0 : Int); omega
    rw [em, BitVec.zero_and, BitVec.add_zero, Int.emod_eq_of_lt (by omega) hx.2]
    have hlt := x.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    split <;> omega

/-- The shared final array conversion gives the unique canonical residue
of every bounded signed lane. -/
theorem canonicalize_refines (f : Array I32 256#usize)
    (hf : ∀ x ∈ f.val, -8380417 ≤ x.val ∧ x.val < 8380417) :
    ∃ out, canonicalize f = ok out ∧
      out.val.map (fun x => (x.val : Int)) = f.val.map (fun x => x.val % (Spec.Ntt.q : Int)) := by
  let masks : Array I32 256#usize := Array.from
    (f.val.map fun x => (⟨x.bv.sshiftRight 31⟩ : I32)) (by simp)
  have hm : Mono.array_from_fn_mut 256#usize
      canonicalize.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut f = ok masks := by
    apply tabulate
    intro i hi
    simp only [canonicalize.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,
      read_element f i hi, bind_ok, I32.Insts.Module_latticeMontgomeryLane.sign_mask,
      core.num.I32.BITS, lift, masks, Array.from_val, List.getElem_map]
    rfl
  let out : Array Elem 256#usize := Array.from
    (f.val.map fun (x : I32) => (⟨(x.bv : BitVec 32) + ((x.bv : BitVec 32).sshiftRight 31 &&& 8380417#32)⟩ : U32)) (by simp)
  refine ⟨out, ?_, ?_⟩
  · rw [canonicalize, params_ok, bind_ok, hm, bind_ok, Mono.identity_mut, bind_ok]
    unfold hybrid_array.from_fn.Array_6ElemBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.from_fn
    apply tabulate
    intro i hi
    simp only [id_eq, read_element f i hi, read_element masks i hi, bind_ok, out, masks,
      Array.from_val, List.getElem_map]
    rfl
  · simp only [out, Array.from_val, List.map_map]
    apply List.map_congr_left
    exact fun x hx => canonical_lane x.bv (hf x hx)

end MlRelease.Montgomery
