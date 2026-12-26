import Kxdispatch.Funs
import Kavxperm.Proof
import Kavx2perm.Bridge
import Kavx2.Top
import Shakebatch.Lanes
open Aeneas Aeneas.Std Result
namespace slhdsa.Kxdispatch
open KxdispatchRust
def machine : ShakeBatch.Machine := ⟨8#usize,shake256.parallel.permute⟩

/-- The width-eight runtime decision: AVX-512 or AVX2 is present. -/
def detected : Bool := GatherRust.avx512Available || KxdispatchRust.avx2Available

theorem available_eq : shake256.parallel.available = ok detected := by
  unfold shake256.parallel.available detected
  simp only [KxdispatchRust.sha256.x86.avx512_available, GatherRust.sha256.x86.avx512_available,
    KxdispatchRust.sha256.x86.avx2_available, bind_ok]
  cases GatherRust.avx512Available <;> rfl

theorem avx2_permute_fips (s : Array (Array U64 8#usize) 25#usize) :
    Kavx2permRust.shake256.parallel.avx2.permute s
      ⦃ out => ∀ j, Kavx2perm.view out j = Spec.Keccak.permute (Kavx2perm.view s j) ⦄ :=
  Kavx2perm.permute_of_native Kavx2.round_fips s

/-- Both runtime branches of the width-eight permutation are correct. -/
theorem branch_correct (s : Array (Array U64 8#usize) 25#usize) :
    (if GatherRust.avx512Available then KavxpermRust.shake256.parallel.avx512.permute s
      else Kavx2permRust.shake256.parallel.avx2.permute s)
      ⦃ out => ∀ j (hj : j < 8), Kavx2perm.view out ⟨j,hj⟩ = Spec.Keccak.permute (Kavx2perm.view s ⟨j,hj⟩) ⦄ := by
  split
  · apply WP.spec_mono (Kavxperm.permute_fips s)
    intro out eq j hj
    exact eq ⟨j,hj⟩
  · apply WP.spec_mono (avx2_permute_fips s)
    intro out eq j hj
    exact eq ⟨j,hj⟩

theorem permutation_correct_detected (enabled : detected = true) : @ShakeBatch.PermutationCorrect machine := by
  intro s
  change shake256.parallel.permute s ⦃ _ => _ ⦄
  unfold shake256.parallel.permute
  rw [available_eq]
  simp only [enabled, massert, ite_true, bind_ok, KxdispatchRust.sha256.x86.avx512_available,
    GatherRust.sha256.x86.avx512_available]
  exact branch_correct s

theorem permutation_correct (available : GatherRust.avx512Available = true) : @ShakeBatch.PermutationCorrect machine :=
  permutation_correct_detected (by simp [detected, available])

theorem permutation_correct_avx2 (available : KxdispatchRust.avx2Available = true) :
    @ShakeBatch.PermutationCorrect machine :=
  permutation_correct_detected (by simp [detected, available])
end slhdsa.Kxdispatch
