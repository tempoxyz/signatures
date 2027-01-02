import MlReleaseAvx2.Lanes

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open module_lattice.simd.avx2 ml_dsa.ntt.kernel.avx2

namespace MlReleaseAvx2
set_option linter.internalConstructors false
set_option maxRecDepth 4000

/-- Read back the two 32-bit words of a 64-bit chunk in register order. -/
private theorem lane_of_wide {a b : Reg} {i j : Nat} (e : wide a i = wide b j) (d : Nat)
    (hd : d < 2) : lane a (2*i+d) = lane b (2*j+d) := by
  suffices h : (lane a (2*i+d)).bv = (lane b (2*j+d)).bv from
    congrArg (fun bits => (⟨bits⟩ : I32)) h
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [Nat.add_zero,wide_even,e]
  · simp only [wide_odd,e]

/-- `swap_middle` exchanges the middle two qwords, preserving word order in each. -/
theorem swap_middle_refines (h : Features) (a : Reg) :
    ∃ r, swap_middle a = ok r ∧ ∀ i, i < 8 →
      lane r i = lane a (2 * (([0,2,1,3] : List Nat)[i/2]?.getD 0) + i%2) := by
  simp [swap_middle,core.core_arch.x86.avx2._mm256_permute4x64_epi64,
    TargetFeature.require,h.avx2,massert]
  intro i hi
  have hk : i/2 < 4 := by omega
  have e : (0xd8 / 4^(i/2))%4 = (([0,2,1,3] : List Nat)[i/2]?.getD 0) := by
    generalize i / 2 = k at *
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  have hw : wide (⟨packLanes 256 64 4 fun k => getLane a.bits 64 ((0xd8/4^k)%4)⟩ : Reg) (i/2)
      = wide a ((([0,2,1,3] : List Nat)[i/2]?.getD 0)) := by
    unfold wide
    rw [getLane_packLanes _ _ hk (by omega),e]
  simpa only [Nat.div_add_mod, List.getElem!_eq_getElem?_getD] using lane_of_wide hw (i%2) (by omega)

/-- Both outputs of a SIMD interleave. Within each group of 2*n words the
low result interleaves the first n words of a and b, the high the last n. -/
def Interleaves (n : Nat) (a b lo hi : Reg) : Prop :=
  ∀ i, i < 8 →
    let src := if i / n % 2 = 0 then a else b
    let j := 2*n*(i/(2*n)) + i%n
    lane lo i = lane src j ∧ lane hi i = lane src (j+n)

theorem interleave_64_refines (h : Features) (a b : Reg) :
    ∃ lo hi, interleave_64 a b = ok (lo,hi) ∧ Interleaves 2 a b lo hi := by
  simp [interleave_64,core.core_arch.x86.avx2._mm256_unpacklo_epi64,
    core.core_arch.x86.avx2._mm256_unpackhi_epi64,TargetFeature.require,h.avx2,massert]
  intro i hi
  let k := i/2
  let src := if k%2 = 0 then a else b
  have e : (if k%2 = 0 then a.bits else b.bits) = src.bits := by dsimp [src]; split <;> rfl
  have hk : k < 4 := by dsimp [k]; omega
  have part (d : Nat) :
      wide (⟨packLanes 256 64 4 fun j => getLane (if j%2 = 0 then a.bits else b.bits) 64
        (2*(j/2)+d)⟩ : Reg) k = wide src (2*(k/2)+d) := by
    unfold wide
    rw [getLane_packLanes _ _ hk (by omega),e]
  have low := lane_of_wide (part 0) (i%2) (by omega)
  have high := lane_of_wide (part 1) (i%2) (by omega)
  dsimp only [k] at low high
  rw [Nat.div_add_mod] at low high
  constructor
  · convert low using 1; congr 1; omega
  · convert high using 1; congr 1; omega

theorem swap_halves_refines (h : Features) (a b : Reg) :
    ∃ lo hi, swap_halves a b = ok (lo,hi) ∧ Interleaves 4 a b lo hi := by
  simp [swap_halves,core.core_arch.x86.avx2._mm256_permute2x128_si256,
    core.core_arch.x86.avx2._mm256_permute2x128_si256_1,TargetFeature.require,h.avx2,massert]
  intro i hi
  have half (d : Nat) (hd : d < 2) :
      lane (⟨getLane b.bits 128 d ++ getLane a.bits 128 d⟩ : Reg) i =
      lane (if i < 4 then a else b) (4*d+i%4) := by
    suffices e : (lane (⟨getLane b.bits 128 d ++ getLane a.bits 128 d⟩ : Reg) i).bv =
        (lane (if i < 4 then a else b) (4*d+i%4)).bv from congrArg (fun x => (⟨x⟩ : I32)) e
    unfold lane getLane
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [I32.bv,BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and,
      BitVec.getLsbD_append]
    split <;> rename_i hc
    · rw [ite_eq_left (by omega : i < 4)]
      simp [show i*32+j < 128 by omega,show i%4=i by omega]; congr 1; omega
    · rw [ite_eq_right (by omega : ¬ i < 4)]
      simp only [show i*32+j-128 < 128 by omega, decide_true, Bool.true_and]; apply congrArg; omega
  have e : (if i/4%2=0 then a else b) = (if i<4 then a else b) := by split <;> split <;> first | rfl | omega
  dsimp only
  rw [e]
  simpa only [show i/8=0 by omega,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_comm 4] using
    And.intro (half 0 (by decide)) (half 1 (by decide))

end MlReleaseAvx2
