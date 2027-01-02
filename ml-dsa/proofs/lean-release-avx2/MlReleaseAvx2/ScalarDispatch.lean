import MlReleaseAvx2.KeccakLoad

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open keccak.backends.x86.times4 MlRelease.DecodeStrict
namespace MlReleaseAvx2

theorem dispatch_fixed :
    ml_dsa.ntt.kernel.has_avx2 = ok false ∧
    ml_dsa.ntt.kernel.has_avx512 = ok false ∧
    ml_dsa.ntt.kernel.has_avx2 ≠ ok true := by
  exact ⟨rfl, rfl, by unfold ml_dsa.ntt.kernel.has_avx2; simp⟩

namespace Keccak
/-- With these adapters the first mutable pointer creation stops the
wrapper. This describes the extraction boundary, not a hardware result. -/
theorem output_boundary (h : Features) (sse : target_feature_enabled "sse2" = true) (a : Input) :
    p1600_avx2_lanes a = fail .panic := by
  have first (v : Array Reg 25#usize) : times4_lanes_loop.body v ⟨0#usize,25#usize⟩ a =
      fail .panic := by
    obtain ⟨i,hi,_⟩ := MlRelease.Wire.range_next_lt 0#usize 25#usize (by decide)
    simp [times4_lanes_loop.body,hi,array_index_mut_ok a 0#usize (by decide),
      lift,Array.to_slice_mut,core.slice.SliceU64.as_mut_ptr]
  simp only [p1600_avx2_lanes,h.avx2,massert,↓reduceIte,bind_ok,times4_lanes,load_refines h,
    permute_refines h sse,Mono.range_into_iter,keccak.consts.PLEN,times4_lanes_loop]
  rw [loop.eq_1]; dsimp only; rw [first,bind_fail]

end Keccak
end MlReleaseAvx2
