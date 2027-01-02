import Aeneas
import Spec.Fips205

open Spec.Fips205
namespace SlhKeygenRelease.Tree

def top : Adrs := { Adrs.zero with layer := 6 }

/-- Flatten the eight rows of 35 chains, using the index arithmetic of
    the WOTS batch. The two address kinds differ even at chain offset zero. -/
def chainAt (sk pk : Bytes) (first k : Nat) : Bytes :=
  let leaf := first + k / 35
  let col := k % 35
  let addr := wotsLeafAdrs top leaf
  let x := PRF shake_128s pk sk { wotsPrfAdrs addr with word2 := col }
  chain shake_128s x 0 15 pk { addr with word2 := col }

def leafAt (sk pk : Bytes) (first offset : Nat) : Bytes :=
  let msg := (List.range 35).flatMap fun j => chainAt sk pk first (35 * offset + j)
  T shake_128s pk (wotsPkAdrs (wotsLeafAdrs top (first + offset))) msg

theorem leaf_eq (sk pk : Bytes) (first offset : Nat) :
    leafAt sk pk first offset = xmssNode shake_128s sk (first + offset) 0 pk top := by
  rw [xmssNode, wotsPkGen, leafAt]
  change T _ _ _ ((List.range 35).flatMap _) = T _ _ _ ((List.range 35).flatMap _)
  apply congrArg (T shake_128s pk (wotsPkAdrs (wotsLeafAdrs top (first + offset))))
  apply List.flatMap_congr
  intro j hj
  have h := List.mem_range.mp hj
  simp only [chainAt, show (35 * offset + j) / 35 = offset by omega,
    show (35 * offset + j) % 35 = j by omega, wotsSk]
  rfl

/-- A row is indexed relative to its first node. At the next level the
    two children of relative position i are at 2i and 2i+1. -/
def reduce (pk : Bytes) (base start : Nat) (row : Nat → Bytes) :
    Nat → Nat → Bytes
  | 0 => row
  | d + 1 => fun i =>
    let prev := reduce pk base start row d
    H shake_128s pk { top.setTypeAndClear TREE with
      word2 := base + (d + 1), word3 := start / 2^(d+1) + i }
      (prev (2*i) ++ prev (2*i+1))

theorem reduce_eq (sk pk : Bytes) (base start : Nat) (row : Nat → Bytes)
    (hr : ∀ i, row i = xmssNode shake_128s sk (start + i) base pk top)
    (d : Nat) (ha : 2^d ∣ start) (i : Nat) :
    reduce pk base start row d i =
      xmssNode shake_128s sk (start / 2^d + i) (base + d) pk top := by
  induction d generalizing i with
  | zero => simpa [reduce] using hr i
  | succ d ih =>
    have hd : 2^d ∣ start := dvd_trans (by rw [pow_succ]; exact Nat.dvd_mul_right _ _) ha
    have he : start / 2^d = 2 * (start / 2^(d+1)) := by
      obtain ⟨n, rfl⟩ := ha
      rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), pow_succ, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    rw [reduce, Nat.add_succ, xmssNode]
    dsimp only
    rw [ih hd, ih hd, he, Nat.mul_add 2 (start / 2^(d+1)), ← Nat.add_assoc (2 * (start / 2^(d+1))) (2*i) 1]

def subtree (sk pk : Bytes) (i : Nat) : Bytes :=
  reduce pk 0 (8*i) (leafAt sk pk (8*i)) 3 0

theorem subtree_eq (sk pk : Bytes) (i : Nat) :
    subtree sk pk i = xmssNode shake_128s sk i 3 pk top := by
  unfold subtree
  rw [reduce_eq sk pk _ _ _ (leaf_eq sk pk _) _ (Nat.dvd_mul_right 8 i)]
  rw [show 2^3 = 8 by decide, Nat.mul_div_cancel_left _ (by decide), Nat.add_zero]

def root (sk pk : Bytes) : Bytes := reduce pk 3 0 (subtree sk pk) 6 0

theorem root_eq (sk pk : Bytes) :
    root sk pk = xmssNode shake_128s sk 0 9 pk top := by
  unfold root
  rw [reduce_eq sk pk _ _ _ (fun i => by rw [Nat.zero_add, subtree_eq]) _ (dvd_zero _)]
  rfl

theorem encode_eq (sk prf pk : Bytes) :
    (sk ++ prf ++ pk ++ root sk pk, pk ++ root sk pk) =
      keyGenInternal shake_128s sk prf pk := by
  rw [root_eq]
  rfl

end SlhKeygenRelease.Tree
