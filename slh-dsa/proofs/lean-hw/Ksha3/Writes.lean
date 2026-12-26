import Ksha3.Rows
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result
namespace slhdsa.Ksha3
theorem written (a : Rows) (rc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : Reg) (i : Nat) (_hi : i < 25) (j : Fin 2) :
    (writeRows a rc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24).val[i]! j =
      (if i=0 then v0 j ^^^ rc j else ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24] : List Reg)[i]! j) := by
  unfold writeRows
  dsimp only [Id.run, pure]
  rw [Array.set_val_eq, ProofCommon.KeccakLaneGeneric.set25_val]
  cases i <;> rfl
end slhdsa.Ksha3
