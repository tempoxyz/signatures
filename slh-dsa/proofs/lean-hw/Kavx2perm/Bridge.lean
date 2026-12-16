import Kavx2perm.Loop
import Kavx2.Fips
open Aeneas Aeneas.Std Result Spec.Keccak
namespace slhdsa.Kavx2perm
open KeccakRegisters Kavx2permRust
open Kavx2permRust.shake256.parallel
theorem native_view (a : Rows) (j : Fin 8) : Kavx2.lane (native a) j = lane a j := by
  unfold Kavx2.lane lane
  congr 1
  funext i
  rw [getElem!_pos (native a).val i.val (by simpa using i.isLt),getElem!_pos a.val i.val (by simpa using i.isLt)]
  simp only [native, Array.from_val,List.getElem_map]
  rfl

theorem local_view (a : Kavx2.Rows) (j : Fin 8) : lane (localRows a) j = Kavx2.lane a j := by
  unfold Kavx2.lane lane
  congr 1
  funext i
  rw [getElem!_pos (localRows a).val i.val (by simpa using i.isLt),getElem!_pos a.val i.val (by simpa using i.isLt)]
  simp only [localRows, Array.from_val,List.getElem_map]
  rfl

theorem permute_of_native (one : ∀ (a : Kavx2.Rows) (rc : U64),
    Kavx2Rust.shake256.parallel.avx2.round a rc ⦃ out => ∀ j, Kavx2.lane out j = round (Kavx2.lane a j) rc.bv ⦄)
    (words : Matrix 8#usize) : avx2.permute words ⦃ out => ∀ j, view out j = permute (view words j) ⦄ := by
  apply permute_of_round _ words
  intro a rc
  unfold avx2.round
  apply WP.spec_bind (one (native a) rc)
  intro b hb
  exact (WP.spec_ok _).mpr (fun j => by rw [local_view,hb,native_view])
end slhdsa.Kavx2perm
