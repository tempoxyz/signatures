import Release.WotsDigits
import Release.Starts

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhSignRelease.Wots
open Direct Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem digit_bound (xs : Bytes) (b n : Nat) :
    ∀ d ∈ base2b xs b n, d < 2^b := by
  suffices ∀ i k t, ∀ d ∈ base2bGo xs b n i k t, d < 2^b from this 0 0 0
  induction n with
  | zero => simp [base2bGo]
  | succ n ih =>
    intro i k t d hd
    rw [base2bGo] at hd
    generalize base2bFill xs b i k t = u at hd
    rcases u with ⟨i',k',t'⟩
    rcases List.mem_cons.mp hd with e|e
    · rw [e]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ _ _ _ e

def sum (xs : List U16) :=
  xs.foldl (fun acc d => U16.wrapping_add acc (U16.wrapping_sub 15#u16 d)) 0#u16

theorem checksum (xs : List U16) (hl : xs.length = 32) (h : ∀ x ∈ xs, x.val < 16) :
    (sum xs).val = (xs.map UScalar.val).foldl (fun c d => c + (15-d)) 0 ∧
    (sum xs).val ≤ 480 := by
  have go (ys : List U16) (a : U16) (hb : a.val + 15*ys.length ≤ 480)
      (hy : ∀ y ∈ ys,y.val < 16) :
      let z := ys.foldl (fun acc d => U16.wrapping_add acc (U16.wrapping_sub 15#u16 d)) a
      z.val = (ys.map UScalar.val).foldl (fun c d => c + (15-d)) a.val ∧ z.val ≤ 480 := by
    induction ys generalizing a with
    | nil => simp at hb; exact ⟨rfl,hb⟩
    | cons y ys ih =>
      have hx := hy y (by simp)
      simp only [List.length_cons] at hb
      let v := U16.wrapping_add a (U16.wrapping_sub 15#u16 y)
      have ev : v.val = a.val + (15-y.val) := by
        simp [v,UScalar.size_def]; omega
      have e := ih v (by omega) (fun u hu => hy u (by simp [hu]))
      dsimp only at e
      rw [ev] at e
      exact e
  exact go xs 0#u16 (by simp [hl]) h

def checkBytes (ds : List Nat) := toByte ((ds.foldl (fun c d => c + (15-d)) 0) <<< 4) 2

theorem checksum_bytes (xs : List U16) (hl : xs.length = 32) (h : ∀ x ∈ xs, x.val < 16) :
    Wire.bytes (core.num.U16.to_be_bytes
      (U16.wrapping_shl (sum xs) (IScalar.hcast .U32 4#i32))).to_slice =
      checkBytes (xs.map UScalar.val) := by
  obtain ⟨e,b⟩ := checksum xs hl h
  let v := U16.wrapping_shl (sum xs) (IScalar.hcast .U32 4#i32)
  have ev : v.val = (sum xs).val <<< 4 := by
    change ((sum xs).bv <<< 4).toNat = _
    rw [BitVec.toNat_shiftLeft,UScalar.bv_toNat,Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq];omega)]
  rw [checkBytes,← e,← ev]
  change Wire.bytes (core.num.U16.to_be_bytes v).to_slice = _
  simp [Wire.bytes,core.num.U16.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, Wire.byte,
    Spec.Fips205.toByte,List.range_succ]
  repeat' apply And.intro
  all_goals
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    simp only [UInt8.toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, UScalar.bv_toNat]
    omega

def Valid (start steps : Slice U32) (n : Nat) :=
  start.val.length = n ∧ steps.val.length = n ∧
    ∀ i (hi : i < start.val.length) (hj : i < steps.val.length),
      start.val[i].val + steps.val[i].val ≤ 15

theorem steps_array (start : Digits) (h : ∀ d ∈ start.val, d.val < 16) :
    ∃ steps : Digits,
      hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_4 start =
        ok steps ∧ Valid start.to_slice steps.to_slice 35 := by
  let steps : Digits := Array.from (start.val.map (U32.wrapping_sub 15#u32)) (by simp)
  refine ⟨steps,?_,by simp,by simp,?_⟩
  · unfold hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_4
    apply tabulate
    intro i hi
    erw [read_element _ i hi,bind_ok]
    simp only [steps,Array.from_val,List.getElem_map]; rfl
  · intro i hi hj
    have il : i < start.val.length := by simpa using hi
    have hd := h _ (List.getElem_mem il)
    simp [steps,Array.from_val,UScalar.size_def]; omega

def combined (a : Array U16 32#usize) (b : Array U16 3#usize) : Chain :=
  ⟨some ⟨a.to_slice,0⟩,some ⟨b.to_slice,0⟩⟩

theorem wots_starts (x : Node) :
    ∃ (ds : Array U16 32#usize) (cs : Array U16 3#usize) (start steps : Digits) (tail : Chain),
      slh_dsa.util.base_2b_1 x.to_slice = ok ds ∧
      slh_dsa.util.base_2b_2 (core.num.U16.to_be_bytes
        (U16.wrapping_shl (sum ds.val) (IScalar.hcast .U32 4#i32))).to_slice = ok cs ∧
      startArray (combined ds cs) = ok (start,tail) ∧
      hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_4 start =
        ok steps ∧ Valid start.to_slice steps.to_slice 35 ∧
      start.val.map UScalar.val = wotsDigits shake_128s (Split.bytes x) := by
  obtain ⟨ds,hd,ed⟩ := SlhSignRelease.Digits.wots_digits x.to_slice (by simp)
  have bd : ∀ d ∈ ds.val, d.val < 16 := by
    intro d h
    have e := List.mem_map_of_mem (f := UScalar.val) h
    rw [ed] at e
    exact digit_bound _ _ _ _ e
  obtain ⟨cs,hc,ec⟩ := SlhSignRelease.Digits.checksum_digits
    (core.num.U16.to_be_bytes (U16.wrapping_shl (sum ds.val) (IScalar.hcast .U32 4#i32))).to_slice
    (by simp)
  rw [checksum_bytes _ (by simp) bd,ed] at ec
  have er : remaining (combined ds cs) = ds.val ++ cs.val := by simp [combined,remaining,pending]
  obtain ⟨a,tail,ha,ea⟩ := starts (combined ds cs) (by simp [er])
  rw [er,List.map_append,ed,ec] at ea
  obtain ⟨steps,hs,es⟩ := steps_array a (by
    intro d h
    have e := List.mem_map_of_mem (f := UScalar.val) h
    rw [ea,List.mem_append] at e
    rcases e with e|e <;> exact digit_bound _ _ _ _ e)
  refine ⟨ds,cs,a,steps,tail,hd,hc,ha,hs,es,?_⟩
  rw [ea,Wire.bytes,Array.val_to_slice]; rfl

end SlhSignRelease.Wots
