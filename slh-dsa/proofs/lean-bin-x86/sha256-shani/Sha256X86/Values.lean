/-
The specification unrolled: the message schedule word by word, the 64 rounds as two sequences of
words (`aV`, `eV`), and the bridges from the Janus SHA-NI semantics (on naturals) to the
specification's `BitVec 32` operations.
-/
import Sha256X86.Spec
import Sha256X86.Lanes

namespace Sha256X86
open Spec Spec.SHA256
open Janus.Arm64 Janus.Amd64 Janus.Amd64.ExecCrypto

/-! ## The message schedule -/

theorem getElem!_append_one_lt (w : List Word) (x : Word) {i : Nat} (h : i < w.length) :
    (w ++ [x])[i]! = w[i]! := by
  rw [getElem!_pos (w ++ [x]) i (by simp; omega), getElem!_pos w i h, List.getElem_append_left h]

theorem getElem!_append_one_eq (w : List Word) (x : Word) : (w ++ [x])[w.length]! = x := by
  rw [getElem!_pos (w ++ [x]) w.length (by simp)]; simp

theorem length_repeat (l : List Word) : ∀ n, (Nat.repeat scheduleStep n l).length = l.length + n
  | 0 => rfl
  | n + 1 => by
    show (scheduleStep (Nat.repeat scheduleStep n l)).length = _
    simp only [scheduleStep, List.length_append, List.length_singleton, length_repeat l n]; omega

theorem repeat_prefix (l : List Word) (n : Nat) {i : Nat} (hi : i < l.length + n) :
    ∀ m, (Nat.repeat scheduleStep (n + m) l)[i]! = (Nat.repeat scheduleStep n l)[i]!
  | 0 => rfl
  | m + 1 => by
    show (scheduleStep (Nat.repeat scheduleStep (n + m) l))[i]! = _
    simp only [scheduleStep]
    rw [getElem!_append_one_lt _ _ (by rw [length_repeat]; omega)]
    exact repeat_prefix l n hi m

theorem length_blockWords (b : Bytes) : (blockWords b).length = 16 := by simp [blockWords]

theorem sch_lt16 (b : Bytes) {i : Nat} (hi : i < 16) : (schedule b)[i]! = word b (4 * i) := by
  have := repeat_prefix (blockWords b) 0 (i := i) (by rw [length_blockWords]; omega) 48
  simp only [Nat.zero_add] at this
  rw [schedule, this]
  show (blockWords b)[i]! = _
  rw [getElem!_pos _ i (by rw [length_blockWords]; exact hi)]
  simp [blockWords]

theorem sch_rec (b : Bytes) {i : Nat} (h1 : 16 ≤ i) (h2 : i < 64) :
    (schedule b)[i]! = ssig1 (schedule b)[i - 2]! + (schedule b)[i - 7]! +
      ssig0 (schedule b)[i - 15]! + (schedule b)[i - 16]! := by
  have hp : ∀ j, j < i → (schedule b)[j]! = (Nat.repeat scheduleStep (i - 16) (blockWords b))[j]! := by
    intro j hj
    have := repeat_prefix (blockWords b) (i - 16) (i := j) (by rw [length_blockWords]; omega) (64 - i)
    rw [show i - 16 + (64 - i) = 48 by omega] at this
    exact this
  have hl : (Nat.repeat scheduleStep (i - 16) (blockWords b)).length = i := by
    rw [length_repeat, length_blockWords]; omega
  have e1 := repeat_prefix (blockWords b) (i - 15) (i := i) (by rw [length_blockWords]; omega) (63 - i)
  rw [show i - 15 + (63 - i) = 48 by omega, show i - 15 = (i - 16) + 1 by omega] at e1
  rw [hp (i - 2) (by omega), hp (i - 7) (by omega), hp (i - 15) (by omega),
    hp (i - 16) (by omega)]
  show (Nat.repeat scheduleStep 48 (blockWords b))[i]! = _
  rw [e1]
  show (scheduleStep (Nat.repeat scheduleStep (i - 16) (blockWords b)))[i]! = _
  generalize Nat.repeat scheduleStep (i - 16) (blockWords b) = L at hl ⊢
  subst hl
  simp only [scheduleStep]
  rw [getElem!_append_one_eq]

/-! ## The rounds -/

def init (st : List Word) : SHA256.State := (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)

/-- The state after `t` rounds. -/
def S (w : List Word) (s : SHA256.State) (t : Nat) : SHA256.State := (List.range t).foldl (round w) s

theorem S_succ (w : List Word) (s : SHA256.State) (t : Nat) : S w s (t + 1) = round w (S w s t) t := by
  simp [S, List.range_succ, List.foldl_append]

/-- The `a` register sequence: `aV (t + 3)` is `a` after `t` rounds; `aV 0 … aV 3` are `d c b a`. -/
def aV (st : List Word) (b : Bytes) (i : Nat) : Word :=
  if i < 4 then st[3 - i]! else (S (schedule b) (init st) (i - 3)).1

/-- The `e` register sequence. -/
def eV (st : List Word) (b : Bytes) (i : Nat) : Word :=
  if i < 4 then st[7 - i]! else (S (schedule b) (init st) (i - 3)).2.2.2.2.1

theorem seq_eq (st : List Word) (b : Bytes) : ∀ t, S (schedule b) (init st) t =
    (aV st b (t + 3), aV st b (t + 2), aV st b (t + 1), aV st b t,
     eV st b (t + 3), eV st b (t + 2), eV st b (t + 1), eV st b t)
  | 0 => by simp [S, init, aV, eV]
  | t + 1 => by
    have ih := seq_eq st b t
    have h1 : aV st b (t + 1 + 3) = (S (schedule b) (init st) (t + 1)).1 := by
      simp only [aV, show ¬ (t + 1 + 3 < 4) by omega, ite_false, show t + 1 + 3 - 3 = t + 1 by omega]
    have h2 : eV st b (t + 1 + 3) = (S (schedule b) (init st) (t + 1)).2.2.2.2.1 := by
      simp only [eV, show ¬ (t + 1 + 3 < 4) by omega, ite_false, show t + 1 + 3 - 3 = t + 1 by omega]
    rw [h1, h2, S_succ, ih]
    simp only [show t + 1 + 2 = t + 3 by omega, show t + 1 + 1 = t + 2 by omega]
    rfl

theorem compress_eq (st : List Word) (b : Bytes) : compress st b =
    [aV st b 3 + aV st b 67, aV st b 2 + aV st b 66, aV st b 1 + aV st b 65, aV st b 0 + aV st b 64,
     eV st b 3 + eV st b 67, eV st b 2 + eV st b 66, eV st b 1 + eV st b 65, eV st b 0 + eV st b 64] := by
  have hf : (List.range 64).foldl (round (schedule b))
      (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!) = S (schedule b) (init st) 64 := rfl
  simp only [compress]
  rw [hf, seq_eq]
  simp [aV, eV]

theorem compress_a (st : List Word) (b : Bytes) {i : Nat} (h : i ≤ 3) :
    (compress st b)[3 - i]! = aV st b i + aV st b (i + 64) := by
  rw [compress_eq]
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem compress_e (st : List Word) (b : Bytes) {i : Nat} (h : i ≤ 3) :
    (compress st b)[7 - i]! = eV st b i + eV st b (i + 64) := by
  rw [compress_eq]
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-! ## Bridges from the Janus semantics -/

theorem ror_toNat (x : Word) {r : Nat} (h : r < 32) :
    rorNat 32 x.toNat r = (x.rotateRight r).toNat := by
  rw [BitVec.toNat_rotateRight, rorNat, Nat.mod_eq_of_lt h, Nat.or_mod_two_pow]
  congr 1
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt

theorem add32_eq (x y : Word) : add32 x.toNat y.toNat = (x + y).toNat := by
  simp [add32, BitVec.toNat_add]

theorem bsig0_eq (x : Word) : shaHashSigma0 x.toNat = (bsig0 x).toNat := by
  simp only [shaHashSigma0, bsig0, BitVec.toNat_xor, ror_toNat x (show 2 < 32 by decide),
    ror_toNat x (show 13 < 32 by decide), ror_toNat x (show 22 < 32 by decide)]

theorem bsig1_eq (x : Word) : shaHashSigma1 x.toNat = (bsig1 x).toNat := by
  simp only [shaHashSigma1, bsig1, BitVec.toNat_xor, ror_toNat x (show 6 < 32 by decide),
    ror_toNat x (show 11 < 32 by decide), ror_toNat x (show 25 < 32 by decide)]

theorem ssig0_eq (x : Word) : sigma0 x.toNat = (ssig0 x).toNat := by
  simp only [sigma0, ssig0, BitVec.toNat_xor, ror_toNat x (show 7 < 32 by decide),
    ror_toNat x (show 18 < 32 by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ssig1_eq (x : Word) : sigma1 x.toNat = (ssig1 x).toNat := by
  simp only [sigma1, ssig1, BitVec.toNat_xor, ror_toNat x (show 17 < 32 by decide),
    ror_toNat x (show 19 < 32 by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ch_eq (x y z : Word) : shaChoose x.toNat y.toNat z.toNat = (ch x y z).toNat := by
  have : ch x y z = ((y ^^^ z) &&& x) ^^^ z := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  rw [this]; simp [shaChoose, BitVec.toNat_xor, BitVec.toNat_and]

theorem maj_eq (x y z : Word) : shaMajority x.toNat y.toNat z.toNat = (maj x y z).toNat := by
  have : maj x y z = (x &&& y) ||| ((x ||| y) &&& z) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  rw [this]; simp [shaMajority, BitVec.toNat_or, BitVec.toNat_and]

/-- A state as the naturals Janus' `sha256Round` works on. -/
def N8 (s : SHA256.State) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (s.1.toNat, s.2.1.toNat, s.2.2.1.toNat, s.2.2.2.1.toNat, s.2.2.2.2.1.toNat, s.2.2.2.2.2.1.toNat,
   s.2.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.2.toNat)

theorem sha256Round_N8 (w : List Word) (s : SHA256.State) (t : Nat) :
    sha256Round (N8 s) (K[t]! + w[t]!).toNat = N8 (round w s t) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := s
  simp only [N8, sha256Round, round, ch_eq, bsig1_eq, add32_eq, maj_eq, bsig0_eq, Prod.mk.injEq,
    and_true, true_and]
  constructor
  · congr 1; bv_omega
  · congr 1; bv_omega

end Sha256X86
