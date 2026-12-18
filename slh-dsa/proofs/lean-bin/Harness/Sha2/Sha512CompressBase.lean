/-
Shared pieces for `slhdsa::sha512::compress_portable` (`0x220dcc`): 64-bit word cells with holes
(`cells`), their bytes (`enc64`), the focus lemma of the read-only round-constant table, and the bit
facts tying the code's `ror`/`bic`/`eor` terms to FIPS 180-4's `Ch`, `Maj` and `Σ`/`σ`.
-/
import Harness.Sha2.Sha512CompressCode
import Harness.MemOps
import Harness.Keep
import Spec.Sha512
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.C512

arm64_proof_prelude

/-! ## Bytes of a word array -/

/-- Little-endian bytes of a `[u64]`. -/
def enc64 (ws : List (BitVec 64)) : List (BitVec 8) := ws.flatMap unpack64

@[simp] theorem enc64_length (ws : List (BitVec 64)) : (enc64 ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [enc64, List.flatMap_cons, List.length_append, unpack64_length, List.length_cons]
    rw [enc64] at ih; omega

theorem enc64_append (a b : List (BitVec 64)) : enc64 (a ++ b) = enc64 a ++ enc64 b := by
  simp [enc64, List.flatMap_append]

/-- Word cells `p + 8k ↦₆₄ w` from index `k` on; `none` is a hole. -/
def cells (p : BitVec 64) : Nat → List (Option (BitVec 64)) → SepProp
  | _, [] => SepProp.emp
  | k, none :: l => cells p (k + 1) l
  | k, some w :: l => ((p + BitVec.ofNat 64 (8 * k)) ↦₆₄ w) ∗ cells p (k + 1) l

theorem cells_focus (p : BitVec 64) : ∀ (l : List (Option (BitVec 64))) (k j : Nat) (w : BitVec 64),
    l[j]? = some (some w) →
    cells p k l = (((p + BitVec.ofNat 64 (8 * (k + j))) ↦₆₄ w) ∗ cells p k (l.set j none))
  | [], _, _, _, h => by simp at h
  | x :: l, k, 0, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [cells, List.set_cons_zero, Nat.add_zero]
  | x :: l, k, j + 1, w, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := cells_focus p l (k + 1) j w h
    rw [show k + 1 + j = k + (j + 1) by omega] at ih
    cases x with
    | none => simp only [cells, List.set_cons_succ]; exact ih
    | some v => simp only [cells, List.set_cons_succ]; rw [ih, sepConj_left_comm]

theorem cells_enc64 (p : BitVec 64) : ∀ (ws : List (BitVec 64)) (k : Nat),
    cells p k (ws.map some) = ((p + BitVec.ofNat 64 (8 * k)) ↦ₛ enc64 ws)
  | [], k => by simp [cells, enc64, pointsToBytes_nil]
  | w :: ws, k => by
    simp only [List.map_cons, cells, enc64, List.flatMap_cons]
    rw [pointsToBytes_append, unpack64_length, ← pointsTo64_eq_pointsToBytes]
    rw [cells_enc64 p ws (k + 1), enc64]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem enc64_replicate_zero (n : Nat) : enc64 (List.replicate n 0#64) = List.replicate (8 * n) 0#8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, enc64, List.flatMap_cons, ← enc64, ih,
      show 8 * (n + 1) = 8 + 8 * n by omega, List.replicate_add]
    rfl

/-! ## The round-constant table -/

theorem ktab_eq_pointsToArray (ptr : BitVec 64) (ws : List (BitVec 64)) :
    (ptr ↦₆₄ᵣ* ws) = pointsToArray 8 (· ↦₆₄ᵣ ·) ptr ws := by
  induction ws generalizing ptr with
  | nil => rw [pointsToWords64RO_nil, pointsToArray_nil]
  | cons w ws ih => rw [pointsToWords64RO_cons, pointsToArray_cons, ih (ptr + 8#64)]

/-- Focus cell `i` of a read-only word table. -/
theorem ktab_focus (ptr : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (ptr ↦₆₄ᵣ* ws) = ((ptr + BitVec.ofNat 64 (8 * i)) ↦₆₄ᵣ ws.getD i 0#64) ∗
      (pointsToArray 8 (· ↦₆₄ᵣ ·) ptr (ws.take i) ∗
       pointsToArray 8 (· ↦₆₄ᵣ ·) (ptr + BitVec.ofNat 64 (8 * (i + 1))) (ws.drop (i + 1))) := by
  rw [ktab_eq_pointsToArray]; exact pointsToArray_focus 8 (· ↦₆₄ᵣ ·) ptr ws i hi

/-! ## Bit facts -/

/-- `ror` as the stepper writes it (`extr` of a register with itself). -/
theorem ror_eq (a : BitVec 64) (n : Nat) (hn : n < 64) :
    BitVec.setWidth 64 ((a ++ a) >>> n) = a.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hn]
  by_cases h1 : i < 64 - n
  · simp only [h1, ↓reduceIte]
    rw [ite_eq_left (by omega)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n + i < 64
    · omega
    · rw [ite_eq_right (by omega)]
      congr 1; omega

theorem ch_eq (e f g : BitVec 64) : (f &&& e ||| g &&& ~~~e) = Spec.SHA512.ch e f g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Spec.SHA512.ch, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

theorem maj_eq (a b c : BitVec 64) : ((b ^^^ c) &&& a ^^^ b &&& c) = Spec.SHA512.maj a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Spec.SHA512.maj, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

end Harness.Sha2.C512
