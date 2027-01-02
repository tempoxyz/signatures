import MlReleaseAvx2.Lanes
import Spec.Keccak

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open keccak.backends.x86.times4 Lanes.Insts

namespace MlReleaseAvx2.Keccak
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

abbrev Word := Fin 4 → BitVec 64

def pack (f : Word) : Reg :=
  { bits := packLanes 256 64 4 fun i => if hi : i < 4 then f ⟨i,hi⟩ else 0 }

theorem project (f : Word) (k : Fin 4) : wide (pack f) k.val = f k := by
  unfold wide pack
  rw [getLane_packLanes _ _ k.isLt (by omega), dite_eq_left k.isLt]

theorem pack_ext (v : Reg) (f : Word) (hv : ∀ k : Fin 4, wide v k.val = f k) :
    v = pack f := by
  have he : v.bits = (pack f).bits := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    let k : Fin 4 := ⟨j/64,by omega⟩
    have e := (hv k).trans (project f k).symm
    have e' := congrArg (fun w => w.getLsbD (j%64)) e
    simp only [wide,getLane,BitVec.getLsbD_extractLsb',Nat.mod_lt _ (by decide : 0 < 64),
      decide_true,Bool.true_and,show k.val * 64 + j%64 = j by unfold k; dsimp; omega] at e'
    exact e'
  exact congrArg (fun b => ({bits := b} : Reg)) he

theorem xor4 (h : Features) (a b : Word) :
    CoreOpsBitBitXorLanes.bitxor (pack a) (pack b) = ok (pack fun k => a k ^^^ b k) := by
  simp [CoreOpsBitBitXorLanes.bitxor, CoreArch.core.core_arch.x86.avx2._mm256_xor_si256,
    TargetFeature.require,h.avx2]
  apply pack_ext
  intro k
  rw [← project a k,← project b k]
  exact BitVec.extractLsb'_xor

theorem and4 (h : Features) (a b : Word) :
    CoreOpsBitBitAndLanes.bitand (pack a) (pack b) = ok (pack fun k => a k &&& b k) := by
  simp [CoreOpsBitBitAndLanes.bitand, CoreArch.core.core_arch.x86.avx2._mm256_and_si256,
    TargetFeature.require,h.avx2]
  apply pack_ext
  intro k
  rw [← project a k,← project b k]
  exact BitVec.extractLsb'_and

theorem not4 (h : Features) (a : Word) :
    CoreOpsBitNot.not (pack a) = ok (pack fun k => ~~~(a k)) := by
  simp [CoreOpsBitNot.not,CoreArch.core.core_arch.x86.avx._mm256_set1_epi64x,
    CoreArch.core.core_arch.x86.avx2._mm256_xor_si256,TargetFeature.require,h.avx2,h.avx]
  apply pack_ext
  intro k
  rw [← project a k]
  unfold wide X86.mm256_xor_si256 getLane
  rw [BitVec.extractLsb'_xor]
  have e : getLane (X86.mm256_set1_epi64x 18446744073709551615#64) 64 k.val = BitVec.allOnes 64 := by
    fin_cases k <;> rfl
  unfold getLane at e
  rw [e,BitVec.xor_allOnes]

theorem zero4 (h : Features) :
    CoreDefaultDefault.default = ok (pack fun _ => 0) := by
  simp [CoreDefaultDefault.default,CoreArch.core.core_arch.x86.avx._mm256_setzero_si256,
    TargetFeature.require,h.avx]
  apply pack_ext
  intro k
  simp [wide,getLane,X86.mm256_setzero_si256]

private theorem count_eq (x : BitVec 32) :
    (getLane (X86.mm_cvtsi32_si128 x) 64 0).toNat = x.toNat := by
  have hx := x.isLt
  simp [X86.mm_cvtsi32_si128, getLane, BitVec.toNat_setWidth]
  omega

theorem rotate4 (h : Features) (sse : target_feature_enabled "sse2" = true)
    (a : Word) (n : U32) (hn : 0 < n.val ∧ n.val < 64) :
    KeccakBackendsSoftLaneSize.rotate_left (pack a) n =
      ok (pack fun k => (a k).rotateLeft n.val) := by
  simp [KeccakBackendsSoftLaneSize.rotate_left,CoreArch.core.core_arch.x86.sse2._mm_cvtsi32_si128,
    CoreArch.core.core_arch.x86.avx2._mm256_sll_epi64,CoreArch.core.core_arch.x86.avx2._mm256_srl_epi64,
    CoreArch.core.core_arch.x86.avx2._mm256_or_si256,TargetFeature.require,h.avx2,sse,lift]
  apply pack_ext
  intro k
  have el : n.bv.toNat = n.val := rfl
  have er : (64#32 - n.bv).toNat = 64 - n.val := by
    change ((64#32) - n.bv).toNat = 64 - n.bv.toNat
    rw [BitVec.toNat_sub]
    change 0 < n.bv.toNat ∧ n.bv.toNat < 64 at hn
    simp only [BitVec.toNat_ofNat]; omega
  rw [← project a k,BitVec.rotateLeft_def,Nat.mod_eq_of_lt hn.2]
  unfold wide X86.mm256_or_si256 X86.mm256_sll_epi64 X86.mm256_srl_epi64
  rw [count_eq,count_eq,el,er]
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  change getLane (_ ||| _) 64 _ = _
  rw [show ∀ u v : BitVec 256, getLane (u ||| v) 64 k.val =
    getLane u 64 k.val ||| getLane v 64 k.val from fun _ _ => BitVec.extractLsb'_or,
    getLane_packLanes _ _ k.isLt (by omega),getLane_packLanes _ _ k.isLt (by omega)]

end MlReleaseAvx2.Keccak
