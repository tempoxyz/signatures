import Shakebatch.Available
import Kxdispatch.Proof
open Aeneas Aeneas.Std Result
namespace slhdsa.ShakeBatch.X86
noncomputable section

abbrev available := ShakeBatch.shake.batch.available KxdispatchRust.shake256.parallel.available

theorem available_spec {N : Usize} (p : slhdsa.params.Params) (hp : PN p N) :
    available N=.ok Kxdispatch.detected := by
  rw [available,available_for_fips _ p hp]
  exact Kxdispatch.available_eq

theorem permutation (enabled : Kxdispatch.detected=true) :
    @PermutationCorrect Kxdispatch.machine := Kxdispatch.permutation_correct_detected enabled

end
end slhdsa.ShakeBatch.X86
