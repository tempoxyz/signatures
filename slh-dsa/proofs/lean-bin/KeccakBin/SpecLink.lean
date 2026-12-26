/-
`Ref.keccakF` is the repository's FIPS 202 reference `Spec.Keccak.permute` (`lean/Spec/Shake256.lean`,
compiled here from the same source file), so `permute_ok` is a statement about that reference.
-/
import KeccakBin.Ref
import Spec.Shake256

namespace KeccakBin.SpecLink
open KeccakBin

theorem ofFn_get! {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (k : Nat) (hk : k < n) :
    (Array.ofFn f)[k]! = f ⟨k, hk⟩ := by
  simp [getElem!_pos, hk]

theorem spec_round_eq (a : Spec.Keccak.State) (c : BitVec 64) : Spec.Keccak.round a c =
    Array.ofFn (n := 25) fun i =>
      if i.val = 0 then Spec.Keccak.chi (Array.ofFn (n := 25) fun j => Spec.Keccak.rhoPi a j.val) i.val ^^^ c
      else Spec.Keccak.chi (Array.ofFn (n := 25) fun j => Spec.Keccak.rhoPi a j.val) i.val := rfl

theorem spec_round_size (a : Spec.Keccak.State) (c : BitVec 64) : (Spec.Keccak.round a c).size = 25 := by
  rw [spec_round_eq]; simp

theorem rot_get : ∀ k : Fin 25, Spec.Keccak.rotations[k.val]! = Ref.rho.getD k.val 0 := by decide

theorem rot_get' (k : Nat) (h : k < 25) : Spec.Keccak.rotations[k]! = Ref.rho.getD k 0 := rot_get ⟨k, h⟩

set_option maxHeartbeats 4000000 in
theorem lane_0 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[0]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 0 0 := by
  rw [Ref.round_getD_0, spec_round_eq, ofFn_get! _ 0 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_1 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[1]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 1 0 := by
  rw [Ref.round_getD_1, spec_round_eq, ofFn_get! _ 1 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_2 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[2]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 2 0 := by
  rw [Ref.round_getD_2, spec_round_eq, ofFn_get! _ 2 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_3 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[3]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 3 0 := by
  rw [Ref.round_getD_3, spec_round_eq, ofFn_get! _ 3 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_4 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[4]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 4 0 := by
  rw [Ref.round_getD_4, spec_round_eq, ofFn_get! _ 4 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_5 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[5]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 5 0 := by
  rw [Ref.round_getD_5, spec_round_eq, ofFn_get! _ 5 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_6 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[6]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 6 0 := by
  rw [Ref.round_getD_6, spec_round_eq, ofFn_get! _ 6 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_7 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[7]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 7 0 := by
  rw [Ref.round_getD_7, spec_round_eq, ofFn_get! _ 7 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_8 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[8]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 8 0 := by
  rw [Ref.round_getD_8, spec_round_eq, ofFn_get! _ 8 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_9 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[9]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 9 0 := by
  rw [Ref.round_getD_9, spec_round_eq, ofFn_get! _ 9 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_10 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[10]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 10 0 := by
  rw [Ref.round_getD_10, spec_round_eq, ofFn_get! _ 10 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_11 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[11]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 11 0 := by
  rw [Ref.round_getD_11, spec_round_eq, ofFn_get! _ 11 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_12 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[12]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 12 0 := by
  rw [Ref.round_getD_12, spec_round_eq, ofFn_get! _ 12 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_13 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[13]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 13 0 := by
  rw [Ref.round_getD_13, spec_round_eq, ofFn_get! _ 13 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_14 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[14]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 14 0 := by
  rw [Ref.round_getD_14, spec_round_eq, ofFn_get! _ 14 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_15 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[15]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 15 0 := by
  rw [Ref.round_getD_15, spec_round_eq, ofFn_get! _ 15 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_16 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[16]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 16 0 := by
  rw [Ref.round_getD_16, spec_round_eq, ofFn_get! _ 16 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_17 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[17]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 17 0 := by
  rw [Ref.round_getD_17, spec_round_eq, ofFn_get! _ 17 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_18 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[18]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 18 0 := by
  rw [Ref.round_getD_18, spec_round_eq, ofFn_get! _ 18 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_19 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[19]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 19 0 := by
  rw [Ref.round_getD_19, spec_round_eq, ofFn_get! _ 19 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_20 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[20]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 20 0 := by
  rw [Ref.round_getD_20, spec_round_eq, ofFn_get! _ 20 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_21 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[21]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 21 0 := by
  rw [Ref.round_getD_21, spec_round_eq, ofFn_get! _ 21 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_22 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[22]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 22 0 := by
  rw [Ref.round_getD_22, spec_round_eq, ofFn_get! _ 22 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_23 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[23]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 23 0 := by
  rw [Ref.round_getD_23, spec_round_eq, ofFn_get! _ 23 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem lane_24 (a : Spec.Keccak.State) (c : BitVec 64) :
    (Spec.Keccak.round a c)[24]! = (Ref.round [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] c).getD 24 0 := by
  rw [Ref.round_getD_24, spec_round_eq, ofFn_get! _ 24 (by decide)]
  simp only [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta, Spec.Keccak.delta, Spec.Keccak.parity,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
  simp (config := {decide := true}) only [ofFn_get!, rot_get', Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceAdd, ite_false, ite_true]
  try simp only [Ref.rho, List.getD_cons_succ, List.getD_cons_zero]

/-- A 25-lane array, written out. -/
theorem toList_explicit (a : Spec.Keccak.State) (ha : a.size = 25) : a.toList = [a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!, a[13]!, a[14]!, a[15]!, a[16]!, a[17]!, a[18]!, a[19]!, a[20]!, a[21]!, a[22]!, a[23]!, a[24]!] := by
  apply List.ext_getElem (by simp [ha])
  intro i h1 h2
  simp only [Array.length_toList] at h1
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  rcases i with _ | i
  · simp [getElem!_pos, h1]
  · omega

theorem list_eta (L : Ref.Lanes) (hL : L.length = 25) :
    L = [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0, L.getD 4 0, L.getD 5 0, L.getD 6 0, L.getD 7 0, L.getD 8 0, L.getD 9 0, L.getD 10 0, L.getD 11 0, L.getD 12 0, L.getD 13 0, L.getD 14 0, L.getD 15 0, L.getD 16 0, L.getD 17 0, L.getD 18 0, L.getD 19 0, L.getD 20 0, L.getD 21 0, L.getD 22 0, L.getD 23 0, L.getD 24 0] := by
  apply List.ext_getElem (by simp [hL])
  intro i h1 h2
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  · omega

theorem round_toList (a : Spec.Keccak.State) (ha : a.size = 25) (c : BitVec 64) :
    (Spec.Keccak.round a c).toList = Ref.round a.toList c := by
  rw [toList_explicit _ (spec_round_size a c), toList_explicit a ha,
    list_eta (Ref.round _ c) (by simp [Ref.round, Ref.iota])]
  simp only [lane_0, lane_1, lane_2, lane_3, lane_4, lane_5, lane_6, lane_7, lane_8, lane_9, lane_10,
    lane_11, lane_12, lane_13, lane_14, lane_15, lane_16, lane_17, lane_18, lane_19, lane_20, lane_21,
    lane_22, lane_23, lane_24]

theorem foldl_toList (xs : List (BitVec 64)) (a : Spec.Keccak.State) (ha : a.size = 25) :
    (xs.foldl Spec.Keccak.round a).toList = xs.foldl Ref.round a.toList := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (spec_round_size a x), round_toList a ha]

theorem rc_eq : Spec.Keccak.rc.toList = Ref.rc.take 24 := by decide

/-- The reference proved about is the repository's FIPS 202 permutation. -/
theorem keccakF_eq_spec (L : Ref.Lanes) (hL : L.length = 25) :
    Ref.keccakF L = (Spec.Keccak.permute L.toArray).toList := by
  unfold Ref.keccakF Ref.rounds Spec.Keccak.permute
  rw [← Array.foldl_toList, foldl_toList _ _ (by simpa using hL), rc_eq]

end KeccakBin.SpecLink
