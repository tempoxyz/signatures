/-
`hasWords` for a slice of a `Program.ofWords` image, by a general lemma: the kernel then only
compares a list slice with the function's words, instead of re-reading the whole code image.
-/
import ProofLib

namespace Harness.Slice
open Arm64 Program

theorem drop_flatMap_wordToBytesLE (ws : List (BitVec 32)) (k : Nat) :
    (ws.flatMap wordToBytesLE).drop (4 * k) = (ws.drop k).flatMap wordToBytesLE := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [show 4 * (k + 1) = 4 + 4 * k by omega, List.flatMap_cons, ← List.drop_drop,
        List.drop_succ_cons, ← ih k]
      simp [wordToBytesLE]

theorem ofWords_hasWords_slice (base : BitVec 64) (ws : List (BitVec 32)) (k m : Nat)
    (hk : k + m ≤ ws.length) (hfit : 4 * (k + m) < 2 ^ 64) :
    (Program.ofWords base ws).hasWords (base + BitVec.ofNat 64 (4 * k)) ((ws.drop k).take m) := by
  unfold Program.hasWords Program.hasWordsOff
  have hoff : (base + BitVec.ofNat 64 (4 * k) - (Program.ofWords base ws).base).toNat = 4 * k := by
    have e : base + BitVec.ofNat 64 (4 * k) - base = BitVec.ofNat 64 (4 * k) := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [Program.ofWords, e, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hoff]
  have hlen : ((ws.drop k).take m).length = m := by simp; omega
  refine ⟨by rw [hlen]; omega, fun i hi => ?_, ?_⟩
  · rw [hlen] at hi
    unfold Program.readWordOff
    have hal : ¬((4 * k + 4 * i) % 4 ≠ 0) := by omega
    simp only [hal, ↓reduceIte]
    have hki : k + i < ws.length := by omega
    have hd : (Program.ofWords base ws).code.drop (4 * k + 4 * i) =
        wordToBytesLE ws[k + i] ++ (ws.drop (k + i + 1)).flatMap wordToBytesLE := by
      simp only [Program.ofWords]
      rw [show 4 * k + 4 * i = 4 * (k + i) by omega, drop_flatMap_wordToBytesLE,
        List.drop_eq_getElem_cons hki, List.flatMap_cons]
    rw [hd]
    simp only [wordToBytesLE, List.cons_append, List.getElem_take, List.getElem_drop]
    rw [Memory.concat_bytes_32]
  · simp [Program.hookFree, Program.ofWords]

end Harness.Slice
