import Integration.SlhDsaAllGeneral
import MReduction.Instances

/-!
# Quantum chosen-message security of the pure SHA-2 byte schemes

Reduces quantum strong and existential forgery against the concrete FIPS 205
SHA-2 byte schemes (all six parameter sets) to the general quantum hash games.
-/

namespace MReduction

open MLink Reduction SLHDSA SLHDSA.Security PQ.Interactive
open OracleComp OracleSpec Quantum

theorem sha2_pure_quantum_security (S : Sha2Set)
    (optRand : PublicKeyCore S.prims.core → ProbComp S.prims.Y)
    (pkSeedDist : ProbComp S.prims.PkSeed) (W : Type) [Fintype W] :
    ∀ Q : QForger W (pureBytesAlg S.vp S.prims (codec S) optRand pkSeedDist),
      qStrongUnforgeableAdvantage Q ≤ qBetaSufMemoG (qPureBytesToInternal Q) ∧
      qUnforgeableAdvantage Q ≤ qBetaEufMemoG (qPureBytesToInternal Q) := fun Q =>
  ⟨slhdsa_pure_bytes_suf_cma_final_quantum_all_general (structural S) Q,
    slhdsa_pure_bytes_euf_cma_final_quantum_all_general (structural S) Q⟩

end MReduction

#print axioms MReduction.sha2_pure_quantum_security
