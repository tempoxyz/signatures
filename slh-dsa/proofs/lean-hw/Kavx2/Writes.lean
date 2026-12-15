import Kavx2.Rows
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result
namespace slhdsa.Kavx2
theorem written (a : Rows) (rc : U64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : V) (i : Nat) (_hi : i < 25) :
    (writeRows a rc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24).val[i]! =
      (if i=0 then (⟨fun j => v0.lo j ^^^ rc.bv,fun j => v0.hi j ^^^ rc.bv⟩ : V) else ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24] : List V)[i]!) := by
  unfold writeRows
  dsimp only [Id.run, pure]
  rw [Array.set_val_eq, ProofCommon.KeccakLaneGeneric.set25_val]
  cases i <;> rfl
end slhdsa.Kavx2
