import SlhDsaGateB.Funs
import Spec.Keccak

/-! A lane view and the precise requirement on the external permutation.
No implementation of the permutation is supplied in this development. -/

set_option maxHeartbeats 1500000
set_option linter.internalConstructors false
open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_gate_b
open Spec.Keccak

namespace SlhDsaGateB.Sponge

/-- Read the 25 lanes in row-major order. -/
def lanes (s : Array Std.U64 25#usize) : State :=
  ⟨(s.val[0]'(by rw [s.property]; decide)).bv,
   (s.val[1]'(by rw [s.property]; decide)).bv,
   (s.val[2]'(by rw [s.property]; decide)).bv,
   (s.val[3]'(by rw [s.property]; decide)).bv,
   (s.val[4]'(by rw [s.property]; decide)).bv,
   (s.val[5]'(by rw [s.property]; decide)).bv,
   (s.val[6]'(by rw [s.property]; decide)).bv,
   (s.val[7]'(by rw [s.property]; decide)).bv,
   (s.val[8]'(by rw [s.property]; decide)).bv,
   (s.val[9]'(by rw [s.property]; decide)).bv,
   (s.val[10]'(by rw [s.property]; decide)).bv,
   (s.val[11]'(by rw [s.property]; decide)).bv,
   (s.val[12]'(by rw [s.property]; decide)).bv,
   (s.val[13]'(by rw [s.property]; decide)).bv,
   (s.val[14]'(by rw [s.property]; decide)).bv,
   (s.val[15]'(by rw [s.property]; decide)).bv,
   (s.val[16]'(by rw [s.property]; decide)).bv,
   (s.val[17]'(by rw [s.property]; decide)).bv,
   (s.val[18]'(by rw [s.property]; decide)).bv,
   (s.val[19]'(by rw [s.property]; decide)).bv,
   (s.val[20]'(by rw [s.property]; decide)).bv,
   (s.val[21]'(by rw [s.property]; decide)).bv,
   (s.val[22]'(by rw [s.property]; decide)).bv,
   (s.val[23]'(by rw [s.property]; decide)).bv,
   (s.val[24]'(by rw [s.property]; decide)).bv⟩

theorem bind_step {α β : Type _} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (h1 : m = ok a) (h2 : f a = r) : (m >>= f) = r := by
  rw [h1, bind_tc_ok, h2]

theorem array_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) := by
  unfold Array.index_mut_usize
  apply bind_step (array_index_ok a i hi); rfl

def KeccakCorrect (perm : Array U64 25#usize → Result (Array U64 25#usize)) : Prop :=
  ∀ st, ∃ out, perm st = ok out ∧
    lanes out = keccakF1600 (lanes st)

end SlhDsaGateB.Sponge
