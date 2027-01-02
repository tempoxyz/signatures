import MlReleaseAvx2.Multiply

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open module_lattice.simd.avx2 MlRelease.Montgomery

namespace MlReleaseAvx2
set_option maxHeartbeats 1200000

/-- Even and odd coefficient products occupy separate qword vectors. -/
def interleave (e o : Reg) (i : Nat) := wide (if i % 2 = 0 then e else o) (i / 2)

theorem shr32_full (h : Features) (a : Reg) :
    ∃ r, Mono.mm256_srli_epi64_32 a = ok r ∧
      ∀ k, k < 4 → wide r k = wide a k >>> 32 := by
  simp [Mono.mm256_srli_epi64_32, TargetFeature.require, h.avx2]
  intro k hk
  let v : Reg := { bits := (Mono.pack64
      (Mono.lane64 a.bits 0 >>> 32) (Mono.lane64 a.bits 1 >>> 32)
      (Mono.lane64 a.bits 2 >>> 32) (Mono.lane64 a.bits 3 >>> 32)) }
  have e : wide v k = wide a k >>> 32 := by
    have e' (j : Nat) : Mono.lane64 a.bits j = wide a j := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [Mono.lane64, wide, getLane, hb, Nat.add_comm]
    unfold wide v Mono.pack64 getLane
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;>
      simp only [e', wide, getLane, Nat.reduceMul, Nat.reduceSub, BitVec.extractLsb'_append_eq_right,
        BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 128),
        BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 192),
        BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64)]
    simp
  exact e

theorem shr32 (h : Features) (a : Reg) :
    ∃ r, Mono.mm256_srli_epi64_32 a = ok r ∧
      ∀ k, k < 4 → lane r (2*k) = lane a (2*k+1) := by
  obtain ⟨v,hv,ev⟩ := shr32_full h a
  refine ⟨v,hv,fun k hk => ?_⟩
  suffices (lane v (2*k)).bv = (lane a (2*k+1)).bv by exact congrArg (fun x => (⟨x⟩ : I32)) this
  rw [wide_even,wide_odd,ev k hk]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, Nat.zero_add]

theorem widening_agrees (h : Features) (a b : Reg) :
    ∃ e o, widening_multiply32 a b = ok (e,o) ∧ ∀ i, i < 8 →
      I32.Insts.Module_latticeMontgomeryLane.widening_mul (lane a i) (lane b i) =
        ok ⟨interleave e o i⟩ := by
  obtain ⟨e,he,ee⟩ := vpmuldq h a b
  obtain ⟨x,hx,ex⟩ := shr32 h a
  obtain ⟨y,hy,ey⟩ := shr32 h b
  obtain ⟨o,ho,eo⟩ := vpmuldq h x y
  refine ⟨e,o,?_,fun i hi => ?_⟩
  · simp [widening_multiply32, h.avx2, massert, he, hx, hy, ho]
  have hk : i / 2 < 4 := by omega
  unfold interleave
  split
  · rw [ee _ hk,show 2*(i/2) = i by omega]
    simp only [I32.Insts.Module_latticeMontgomeryLane.widening_mul, module_lattice.montgomery.mul_i32,
      lift,bind_ok]; rfl
  · rw [eo _ hk,ex _ hk,ey _ hk,show 2*(i/2)+1 = i by omega]
    simp only [I32.Insts.Module_latticeMontgomeryLane.widening_mul, module_lattice.montgomery.mul_i32,
      lift,bind_ok]; rfl

theorem widening_refines (h : Features) (a b : Reg) :
    ∃ e o, widening_multiply32 a b = ok (e,o) ∧ ∀ i, i < 8 →
      (interleave e o i).toInt = (lane a i).val * (lane b i).val := by
  obtain ⟨e,o,he,ee⟩ := widening_agrees h a b
  refine ⟨e,o,he,fun i hi => ?_⟩
  obtain ⟨p,hp,ep⟩ := mul_i32_spec (lane a i) (lane b i)
  have eq := ee i hi
  unfold I32.Insts.Module_latticeMontgomeryLane.widening_mul at eq
  rw [hp, ok.injEq] at eq
  subst p
  exact ep

theorem add64 (h : Features) (a b : Reg) :
    ∃ r, CoreArch.core.core_arch.x86.avx2._mm256_add_epi64 a b = ok r ∧
      ∀ k, k < 4 → wide r k = wide a k + wide b k := by
  simp [CoreArch.core.core_arch.x86.avx2._mm256_add_epi64, TargetFeature.require, h.avx2]
  intro k hk
  unfold wide X86.mm256_add_epi64
  rw [getLane_packLanes _ k hk (by omega)]

theorem sub64 (h : Features) (a b : Reg) :
    ∃ r, core.core_arch.x86.avx2._mm256_sub_epi64 a b = ok r ∧
      ∀ k, k < 4 → wide r k = wide a k - wide b k := by
  simp [core.core_arch.x86.avx2._mm256_sub_epi64, TargetFeature.require, h.avx2]
  intro k hk
  unfold wide
  rw [getLane_packLanes _ k hk (by omega)]

end MlReleaseAvx2
