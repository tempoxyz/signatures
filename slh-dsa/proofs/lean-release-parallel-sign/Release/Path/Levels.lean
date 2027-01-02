import Release.ByteView

open Aeneas Aeneas.Std Result
namespace SlhSignRelease.Path.Xmss
open Sponge

abbrev Levels := core.ops.range.RangeInclusive U32
abbrev advance := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepU32

theorem more (i j n : U32) (h : i.val < n.val) (hj : j.val = i.val+1) :
    advance ⟨i,n,false⟩ = ok (some i,⟨j,n,false⟩) := by
  obtain ⟨⟨o,⟨v,e,b⟩⟩,he,hv⟩ := success
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U32_spec ⟨i,n,false⟩)
  simp only [Bool.false_eq_true, false_or, ite_eq_right (Nat.not_lt_of_ge h.le), ite_eq_left h] at hv
  rcases hv with ⟨rfl,hv,rfl,rfl⟩
  rw [show j = v from UScalar.eq_of_val_eq (hj.trans hv.symm)]
  exact he

theorem last (n : U32) :
    advance ⟨n,n,false⟩ = ok (some n,⟨n,n,true⟩) := by
  obtain ⟨⟨o,⟨v,e,b⟩⟩,he,hv⟩ := success
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U32_spec ⟨n,n,false⟩)
  simp at hv
  rcases hv with ⟨rfl,rfl,rfl,rfl⟩
  exact he

theorem stop (n : U32) :
    advance ⟨n,n,true⟩ = ok (none,⟨n,n,true⟩) := by
  obtain ⟨⟨o,r⟩,he,hv⟩ := success
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U32_spec ⟨n,n,true⟩)
  simp at hv
  rcases hv with ⟨rfl,rfl⟩
  exact he

theorem count_shift (n k : Usize) (z : U32) (hz : z.val ≤ 9)
    (h : k.val = n.val / 2^z.val) : n.wrapping_shr z = k := by
  apply UScalar.eq_of_val_eq
  change (n.bv >>> (z.val % UScalarTy.Usize.numBits)).toNat = k.val
  rw [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (show z.val < UScalarTy.Usize.numBits by change z.val < System.Platform.numBits; rcases System.Platform.numBits_eq with e|e <;> omega), Nat.shiftRight_eq_div_pow,
    UScalar.bv_toNat,h]

theorem unit_shift (n : Usize) (z : U32) (hz : z.val ≤ 9)
    (h : n.val = 2^z.val) : Usize.wrapping_shl 1#usize z = n := by
  apply UScalar.eq_of_val_eq
  change ((1#usize).bv <<< (z.val % UScalarTy.Usize.numBits)).toNat = n.val
  rw [BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt (show z.val < UScalarTy.Usize.numBits by change z.val < System.Platform.numBits; rcases System.Platform.numBits_eq with e|e <;> omega), Nat.shiftLeft_eq,
    UScalar.bv_toNat, show (1#usize).val = 1 by rfl, one_mul, ← h, Nat.mod_eq_of_lt n.hBounds]

end SlhSignRelease.Path.Xmss
