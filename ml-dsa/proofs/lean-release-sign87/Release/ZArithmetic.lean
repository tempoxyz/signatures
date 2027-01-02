import Release.Arithmetic
import Release.ZBits

namespace MlRelease87.DecodeStrict
open MlRelease87.Wire
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra

/-- The numerical interpretation of the coefficient and its delayed correction mask
between the two passes of unpack_z_coeffs_inline. -/
def adjust (x neg : Std.U32) : Std.U32 :=
  core.num.U32.wrapping_add x (neg &&& 8380417#u32)

theorem raw_coeff (v mask : Std.U64) (bits : Nat) (hb : bits ≤ 20) (hm : mask.val = 2^bits - 1) :
    ∃ u, U32.Insts.Module_latticeTruncateTruncateU64.truncate (v &&& mask) = ok u ∧
    u.val = v.val % 2^bits := by
  let y : Std.U64 := v &&& mask
  have hy : y.val = v.val % 2^bits := by
    have he : y.val = v.val &&& mask.val := BitVec.toNat_and v.bv mask.bv
    rw [he, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : y.val < 2^32 := by
    rw [hy]; exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))
  let m := core.convert.num.FromU64U32.from core.num.U32.MAX
  have hmask : (y &&& m : Std.U64) = y := by
    apply UScalar.eq_of_val_eq
    have he : (y &&& m : Std.U64).val = y.val &&& m.val := BitVec.toNat_and y.bv m.bv
    rw [he, show m.val = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_of_lt_two_pow hlt]
  refine ⟨UScalar.cast .U32 y, ?_, ?_⟩
  · unfold U32.Insts.Module_latticeTruncateTruncateU64.truncate
    rw [show lift (core.convert.num.FromU64U32.from core.num.U32.MAX) = ok m from rfl, bind_ok]
    change (do let i ← lift (y &&& m); ok (UScalar.cast .U32 i)) = _
    simp [hmask, lift]
  · change (y.bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    change y.val % 2^32 = _
    rw [Nat.mod_eq_of_lt hlt, hy]

theorem z_coeff_eq (v mask : Std.U64) (b : Std.U32) (bits : Nat)
    (hb : bits ≤ 20) (hm : mask.val = 2^bits - 1) (hgamma : 2^bits = 2 * b.val) :
    ∃ x n, z_coeff v mask b = ok (x,n) ∧ (adjust x n).val < 8380417 ∧
      center (adjust x n) = (b.val : Int) - (v.val % 2^bits : Nat) := by
  obtain ⟨u,hu,hv⟩ := raw_coeff v mask bits hb hm
  have hpow : 2^bits ≤ 2^20 := Nat.pow_le_pow_right (by decide) hb
  have hlim : u.val < 2^bits := hv.symm ▸ Nat.mod_lt v.val (Nat.two_pow_pos bits)
  let d := core.num.U32.wrapping_sub b u
  have hd : d.val = (2^32 - u.val + b.val) % 2^32 := by
    change (b.bv - u.bv).toNat = _
    rw [BitVec.toNat_sub]; rfl
  obtain ⟨s,hs,hsv⟩ := u32_shr_ok d (IScalar.hcast .U32 31#i32) (by decide)
  change s.val = d.val / 2^31 at hsv
  refine ⟨d, core.num.U32.wrapping_sub 0#u32 s, ?_, ?_⟩
  · unfold z_coeff
    simp [lift, hu, ElemBaseField.new, ← show d = core.num.U32.wrapping_sub b u from rfl, hs]
  · rw [← hv]
    by_cases h : u.val ≤ b.val
    · have hs0 : s = 0#u32 := UScalar.eq_of_val_eq (by change s.val = 0; omega)
      have he : (adjust d (core.num.U32.wrapping_sub 0#u32 s)).val = d.val := by
        rw [hs0]
        change (d.bv + 0#32).toNat = d.bv.toNat
        simp
      unfold center
      rw [he]; split <;> omega
    · have hs1 : s = 1#u32 := UScalar.eq_of_val_eq (by change s.val = 1; omega)
      have he : (adjust d (core.num.U32.wrapping_sub 0#u32 s)).val = (d.val + 8380417) % 2^32 := by
        rw [hs1]
        change (d.bv + 8380417#32).toNat = _
        rw [BitVec.toNat_add]; rfl
      unfold center
      rw [he]; split <;> omega

end MlRelease87.DecodeStrict
