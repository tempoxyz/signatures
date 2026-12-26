import Platform.Funs
import ProofCommon.Sha256LaneGeneric

open Aeneas Aeneas.Std Result
open core.core_arch.x86.avx512f
namespace slhdsa.X86

theorem xor3 {n : Nat} (a b c : BitVec n) : ternary 150 a b c = a ^^^ b ^^^ c := by
  change (selectWord a (selectWord b (selectWord c (BitVec.allOnes n) 0#n) (selectWord c 0#n (BitVec.allOnes n))) (selectWord b (selectWord c 0#n (BitVec.allOnes n)) (selectWord c (BitVec.allOnes n) 0#n))) = _
  ext i hi
  simp only [selectWord, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_xor, BitVec.getElem_zero,
    BitVec.getElem_allOnes]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem chooseWord {n : Nat} (a b c : BitVec n) : ternary 202 a b c = (a &&& b) ^^^ (~~~a &&& c) := by
  change (selectWord a (selectWord b (selectWord c (BitVec.allOnes n) (BitVec.allOnes n)) (selectWord c 0#n 0#n)) (selectWord b (selectWord c (BitVec.allOnes n) 0#n) (selectWord c (BitVec.allOnes n) 0#n))) = _
  ext i hi
  simp only [selectWord, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_xor, BitVec.getElem_zero,
    BitVec.getElem_allOnes]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem majorityWord {n : Nat} (a b c : BitVec n) : ternary 232 a b c = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  change (selectWord a (selectWord b (selectWord c (BitVec.allOnes n) (BitVec.allOnes n)) (selectWord c (BitVec.allOnes n) 0#n)) (selectWord b (selectWord c (BitVec.allOnes n) 0#n) (selectWord c 0#n 0#n))) = _
  ext i hi
  simp only [selectWord, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_xor, BitVec.getElem_zero,
    BitVec.getElem_allOnes]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem choose (a b c : BitVec 32) : ternary 202 a b c = Spec.SHA256.ch a b c := chooseWord a b c
theorem majority (a b c : BitVec 32) : ternary 232 a b c = Spec.SHA256.maj a b c := majorityWord a b c

open Spec.SHA256
abbrev Reg := core.core_arch.x86.__m512i

export ProofCommon.Sha256LaneGeneric (laneState laneState_make)

theorem read_lane (a : Array Reg 8#usize) (i : Usize) (h : i.val < 8) :
    a.index_usize i = ok (a.val[i.val]!) :=
  ProofCommon.Sha256LaneGeneric.readSlotOk a i h

/-- Each register lane performs the FIPS 180-4 step for its own message schedule. -/
theorem round_spec (a : Array Reg 8#usize) (w : Reg) (k : U32)
    (W : Fin 16 → List Word) (t : Nat) (hk : k.bv = K[t]!) (hw : ∀ j, w j = (W j)[t]!) :
    PlatformRust.sha256.x86.avx512.round a w k ⦃ out => ∀ j,
      laneState out j = Spec.SHA256.round (W j) (laneState a j) t ⦄ := by
  simp (disch := decide) only [PlatformRust.sha256.x86.avx512.round, read_lane, _mm512_ror_epi32,
    _mm512_ternarylogic_epi32, _mm512_add_epi32, _mm512_set1_epi32, lift, bind_ok, step_simps]
  intro j
  rw [laneState_make]
  simp only [ProofCommon.Sha256LaneGeneric.laneState, Spec.SHA256.round, bsig0, bsig1,
    show (2#i32).bv.toNat % 32 = 2 by decide,
    show (13#i32).bv.toNat % 32 = 13 by decide,
    show (22#i32).bv.toNat % 32 = 22 by decide,
    show (6#i32).bv.toNat % 32 = 6 by decide,
    show (11#i32).bv.toNat % 32 = 11 by decide,
    show (25#i32).bv.toNat % 32 = 25 by decide,
    show (150#i32).bv.toNat % 256 = 150 by decide,
    show (202#i32).bv.toNat % 256 = 202 by decide,
    show (232#i32).bv.toNat % 256 = 232 by decide,
    show (0#usize).val = 0 by rfl,
    show (1#usize).val = 1 by rfl,
    show (2#usize).val = 2 by rfl,
    show (3#usize).val = 3 by rfl,
    show (4#usize).val = 4 by rfl,
    show (5#usize).val = 5 by rfl,
    show (6#usize).val = 6 by rfl,
    show (7#usize).val = 7 by rfl, xor3, choose, majority,
    show (UScalar.hcast .I32 k).bv = k.bv by rfl, hk, hw]
  congr 1 <;> ac_rfl

#print axioms round_spec
end slhdsa.X86
