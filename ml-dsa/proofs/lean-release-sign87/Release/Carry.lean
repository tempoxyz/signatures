import Release.Decompose
import Release.Norm
import Release.Signature
import MlDsaGateB.SignCorrect

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.hint module_lattice.algebra MlDsaGateB.RoundingLemmas
namespace MlRelease87.Carry
open KeyMath DecodeStrict Wide
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

private theorem lane (x w : U32) (hx : x.val < 8380417) (hw : w.val < 16) :
    let outside := U32.wrapping_sub 261888#u32 x &&& U32.wrapping_sub x 8118529#u32
    let edge := U32.wrapping_sub (x ^^^ 8118529#u32) 1#u32 &&& U32.wrapping_sub 0#u32 w
    (outside ||| edge).bv.getLsbD 31 = lowBitsCarry 261888 x.val w.val := by
  have hor (a b : U32) : (a ||| b : U32).val = a.val ||| b.val := BitVec.toNat_or _ _
  have hand (a b : U32) : (a &&& b : U32).val = a.val &&& b.val := BitVec.toNat_and _ _
  have sub (a b : U32) (ha : a.val < 2^31) (hb : b.val < 2^31) :
      (U32.wrapping_sub a b).val.testBit 31 = decide (a.val < b.val) := Norm.sub_bit a b ha hb
  have ex : (x ^^^ 8118529#u32 : U32).val = x.val ^^^ 8118529 := BitVec.toNat_xor _ _
  have lim : (x ^^^ 8118529#u32 : U32).val < 2^31 := by
    rw [ex];apply Nat.xor_lt_two_pow <;> omega
  have eq : (x ^^^ 8118529#u32 : U32).val < (1#u32).val ↔ x.val = 8118529 := by
    rw [ex,show (1#u32).val = 1 by rfl,Nat.lt_one_iff,Nat.xor_eq_zero_iff]
  intro outside edge
  change (outside ||| edge : U32).val.testBit 31 = _
  rw [hor,Nat.testBit_or]
  unfold outside edge
  rw [hand,hand,Nat.testBit_and,Nat.testBit_and,sub 261888#u32 x (by decide) (by omega),
    sub x 8118529#u32 (by omega) (by decide),sub _ 1#u32 lim (by decide),sub 0#u32 w (by decide) (by omega),
    decide_eq_decide.mpr eq]
  simp only [lowBitsCarry,Spec.Rounding.q,show (261888#u32).val = 261888 by rfl,
    show (8118529#u32).val = 8118529 by rfl,show (0#u32).val = 0 by rfl]
  change (decide (261888 < x.val) && decide (x.val < 8118529) || (decide (x.val = 8118529) && decide (0 < w.val))) =
    (decide (261888 < x.val ∧ x.val < 8118529) || (decide (x.val = 8118529) && (w.val != 0)))
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  omega

private def row (x w : Polynomial) : Array Bool 256#usize :=
  Array.from (List.ofFn fun j : Fin 256 =>
    lowBitsCarry 261888 (get x j.val j.isLt).val (get w j.val j.isLt).val) (by rw [List.length_ofFn];rfl)

private theorem row_eq (x w : Polynomial) (hx : canonicalPoly x) (hw : ∀ y ∈ w.val, y.val < 16) :
    ReleaseAdapters.hintRow x w = ok (row x w) := by
  unfold ReleaseAdapters.hintRow
  apply tabulate
  intro i hi
  simp only [array_index_ok x i hi,array_index_ok w i hi,bind_ok,row,Array.from_val,List.getElem_ofFn]
  exact congrArg (fun b => ok (b,(x,w))) (lane (get x i.val hi) (get w i.val hi)
    (hx _ (List.getElem_mem _)) (hw _ (List.getElem_mem _)))

def flags (x w : _root_.Array Spec.Ntt.Poly) : _root_.Array (_root_.Array Bool) :=
  _root_.Array.ofFn fun i : Fin 8 => _root_.Array.ofFn fun j : Fin 256 =>
    lowBitsCarry 261888 ((x[i.val]!)[j.val]!) ((w[i.val]!)[j.val]!)

theorem flags_refines (x w : Vec) (hx : CanonicalVec x)
    (hw : ∀ p ∈ w.val, ∀ y ∈ p.val, y.val < 16) :
    ∃ h, HintMlDsa87.from_low_bits x w = ok h ∧
      HintPack.view h = flags (vectorView x) (vectorView w) := by
  let h : Array (Array Bool 256#usize) 8#usize :=
    Array.from (List.ofFn fun i : Fin 8 => row (entry x i.val i.isLt) (entry w i.val i.isLt)) (by rw [List.length_ofFn];rfl)
  have e : hybrid_array.from_fn.Array_12ArrayBool256UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn (x,w) =
      ok h := by
    unfold hybrid_array.from_fn.Array_12ArrayBool256UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn
    apply tabulate
    intro i hi
    simp only [array_index_ok x i hi,array_index_ok w i hi,bind_ok,h,Array.from_val,List.getElem_ofFn]
    apply bind_step (row_eq (entry x i.val hi) (entry w i.val hi)
      (hx _ (List.getElem_mem _)) (hw _ (List.getElem_mem _)))
    rfl
  refine ⟨⟨h⟩,?_,?_⟩
  · rw [HintMlDsa87.from_low_bits,e,bind_ok,module_lattice.maybe_box.MaybeBox_2ArrayArrayBool2568.new,bind_ok]
  · apply _root_.Array.ext
    · simp [HintPack.view,flags]
    intro i _ hi
    have il : i < 8 := by simpa [flags] using hi
    simp only [HintPack.view,List.getElem_toArray,List.getElem_map,h,Array.from_val,
      List.getElem_ofFn,flags,_root_.Array.getElem_ofFn,view_at x i il,view_at w i il]
    apply _root_.Array.ext
    · simp
    intro j _ hj
    have jl : j < 256 := by simpa using hj
    simp only [row,Array.from_val,List.getElem_toArray,List.getElem_ofFn,
      _root_.Array.getElem_ofFn,residue_at _ j jl]

end MlRelease87.Carry
