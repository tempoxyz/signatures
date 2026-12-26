import Kavx2.CompactRound
import Kavx2.Fips
open Aeneas Aeneas.Std Result Spec.Keccak
namespace slhdsa.Kavx2

theorem round_fips (a : Rows) (rc : U64) :
    Kavx2Rust.shake256.parallel.avx2.round a rc ⦃ out => ∀ j, lane out j = round (lane a j) rc.bv ⦄ := by
  rw [round_compact]
  apply (WP.spec_ok _).mpr
  exact lanes_fips a rc
end slhdsa.Kavx2
