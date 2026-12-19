/-
Serial vs Parallel Equivalence Proofs for live RustCrypto `slh-dsa` (FIPS 205):

1. **Lane-sliced `W`-way parallel Keccak / SHAKE vs serial Keccak**
   (`slh-dsa/src/hashes/shake.rs:58`):
   `laneSliced_parStep_eq_serial`
2. **Longest-first parallel WOTS+ chain scheduler vs serial WOTS+ chains**
   (`slh-dsa/src/hashes/shake.rs:429`, `BatchChains::run`):
   `batchInit_inv`, `batchLoad_preserves_inv`, `batchTick_preserves_inv`,
   `batchChains_parallel_eq_serial`
3. **Parallel subtree-partitioned XMSS Merkle tree & auth path vs serial Merkle tree**
   (`slh-dsa/src/xmss.rs:142`):
   `parallel_merkle_root_eq_serial`, `parallel_merkle_auth_eq_serial`
4. **Parallel hypertree signing (`ht_sign_with_auth`) vs serial hypertree signing (`ht_sign`)**
   (`slh-dsa/src/hypertree.rs:64` vs `108`):
   `ht_sign_with_auth_eq_ht_sign`
-/

namespace AwslcSlhDsaX86.ParallelEquiv

/-! ### 1. Lane-sliced `W`-way parallel Keccak vs serial Keccak -/

def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

def laneSlice {W R : Nat} {α : Type} (states : Fin W → Fin R → α) : Fin R → Fin W → α :=
  fun r l => states l r

def laneUnslice {W R : Nat} {α : Type} (sliced : Fin R → Fin W → α) : Fin W → Fin R → α :=
  fun l r => sliced r l

def parStep {W R : Nat} {α : Type}
    (step : (Fin R → α) → (Fin R → α))
    (sliced : Fin R → Fin W → α) : Fin R → Fin W → α :=
  fun r l => step (fun r' => sliced r' l) r

/-- **Theorem 1 (Lane-sliced parallel Keccak = serial Keccak):**
For any lane width `W` (2/4/8 for NEON/AVX2/AVX-512), any state width `R` (25 for Keccak-f[1600]),
any round/permutation function `step`, and any `n` rounds, lane-sliced parallel execution
produces the exact same state on every lane `l : Fin W` as serial execution. -/
theorem laneSliced_parStep_eq_serial {W R : Nat} {α : Type}
    (step : (Fin R → α) → (Fin R → α))
    (states : Fin W → Fin R → α) :
    ∀ n : Nat, ∀ l : Fin W,
      laneUnslice (iterN (parStep step) n (laneSlice states)) l = iterN step n (states l) := by
  intro n
  induction n generalizing states with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    simp only [iterN]
    have h1 : parStep step (laneSlice states) = laneSlice (fun l' => step (states l')) := by
      funext r l'; rfl
    rw [h1]
    exact ih (fun l' => step (states l')) l

/-! ### 2. Longest-first parallel WOTS+ chain scheduler (`BatchChains::run`) vs serial -/

def serialChain {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | _, 0, v => v
  | start, steps + 1, v => serialChain f (start + 1) steps (f start v)

theorem serialChain_succ {α : Type} (f : Nat → α → α) (start steps : Nat) (v : α) :
    serialChain f start (steps + 1) v = serialChain f (start + 1) steps (f start v) := rfl

structure LaneState (α : Type) where
  chain : Nat
  hash  : Nat
  left  : Nat
  val   : α
deriving Repr, DecidableEq

structure BatchState (α : Type) (N W : Nat) where
  vals      : Fin N → α
  lanes     : Fin W → Option (LaneState α)
  remaining : List (Fin N)

def BatchInv {α : Type} {N W : Nat}
    (f : Fin N → Nat → α → α) (start steps : Fin N → Nat) (init : Fin N → α)
    (st : BatchState α N W) : Prop :=
  (∀ l : Fin W, ∀ lane : LaneState α, st.lanes l = some lane →
    ∃ hi : lane.chain < N,
      lane.left > 0 ∧
      serialChain (f ⟨lane.chain, hi⟩) lane.hash lane.left lane.val =
        serialChain (f ⟨lane.chain, hi⟩) (start ⟨lane.chain, hi⟩) (steps ⟨lane.chain, hi⟩) (init ⟨lane.chain, hi⟩)) ∧
  (∀ l1 l2 : Fin W, ∀ a b : LaneState α,
    st.lanes l1 = some a → st.lanes l2 = some b → a.chain = b.chain → l1 = l2) ∧
  (∀ l : Fin W, ∀ lane : LaneState α, st.lanes l = some lane →
    ∀ idx ∈ st.remaining, idx.val ≠ lane.chain) ∧
  st.remaining.Nodup ∧
  (∀ idx ∈ st.remaining, st.vals idx = init idx) ∧
  (∀ idx : Fin N,
    idx ∉ st.remaining →
    (∀ l : Fin W, ∀ lane : LaneState α, st.lanes l = some lane → lane.chain ≠ idx.val) →
    st.vals idx = serialChain (f idx) (start idx) (steps idx) (init idx))

def batchTick {α : Type} {N W : Nat} (f : Fin N → Nat → α → α)
    (st : BatchState α N W) : BatchState α N W :=
  let nextVals : Fin N → α := fun idx =>
    match (List.finRange W).find? (fun l =>
      match st.lanes l with
      | some lane => lane.chain == idx.val && lane.left == 1
      | none => false) with
    | some l =>
      match st.lanes l with
      | some lane => f idx lane.hash lane.val
      | none => st.vals idx
    | none => st.vals idx
  let nextLanes : Fin W → Option (LaneState α) := fun l =>
    match st.lanes l with
    | none => none
    | some lane =>
      if lane.left ≤ 1 then none
      else
        if h : lane.chain < N then
          some { chain := lane.chain, hash := lane.hash + 1, left := lane.left - 1,
                 val := f ⟨lane.chain, h⟩ lane.hash lane.val }
        else none
  { vals := nextVals, lanes := nextLanes, remaining := st.remaining }

def batchLoad {α : Type} {N W : Nat}
    (start steps : Fin N → Nat)
    (st : BatchState α N W) (l : Fin W) (idx : Fin N) : BatchState α N W :=
  { vals := st.vals
    lanes := fun l' =>
      if l' = l then
        if steps idx = 0 then none
        else some { chain := idx.val, hash := start idx, left := steps idx, val := st.vals idx }
      else st.lanes l'
    remaining := st.remaining.erase idx }

private theorem mem_erase_iff_of_nodup {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (hn : l.Nodup) : a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.erase_cons]
    by_cases hbx : x == b
    · have hxbeq : x = b := eq_of_beq hbx
      subst hxbeq
      simp only [hbx, ite_true]
      constructor
      · intro h
        exact ⟨fun heq => hn.1 (heq ▸ h), List.mem_cons_of_mem x h⟩
      · rintro ⟨hne, hm⟩
        cases List.mem_cons.mp hm with
        | inl h => exact False.elim (hne h)
        | inr h => exact h
    · have hne : x ≠ b := fun h => hbx (beq_iff_eq.mpr h)
      simp only [hbx, Bool.false_eq_true, ite_false, List.mem_cons]
      rw [ih hn.2]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hne, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, rfl | h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩

theorem batchLoad_preserves_inv {α : Type} {N W : Nat}
    (f : Fin N → Nat → α → α) (start steps : Fin N → Nat) (init : Fin N → α)
    (st : BatchState α N W) (l : Fin W) (idx : Fin N)
    (hinv : BatchInv f start steps init st)
    (hempty : st.lanes l = none)
    (hmem : idx ∈ st.remaining) :
    BatchInv f start steps init (batchLoad start steps st l idx) := by
  rcases hinv with ⟨hactive, hdisj, hqdisj, hnodup, hqval, hdone⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l' lane hl'
    dsimp only [batchLoad] at hl'
    by_cases hll : l' = l
    · subst hll
      simp only [ite_true] at hl'
      by_cases h0 : steps idx = 0
      · simp [h0] at hl'
      · simp only [h0, ite_false] at hl'
        injection hl' with hl'; subst hl'
        refine ⟨idx.isLt, Nat.pos_of_ne_zero h0, ?_⟩
        rw [hqval idx hmem]
    · simp only [hll, ite_false] at hl'
      exact hactive l' lane hl'
  · intro l1 l2 a b h1 h2 heq
    dsimp only [batchLoad] at h1 h2
    by_cases hl1 : l1 = l <;> by_cases hl2 : l2 = l
    · rw [hl1, hl2]
    · subst hl1
      simp only [ite_true] at h1
      simp only [hl2, ite_false] at h2
      by_cases h0 : steps idx = 0
      · simp [h0] at h1
      · simp only [h0, ite_false] at h1; injection h1 with h1; subst h1
        exact False.elim (hqdisj l2 b h2 idx hmem heq)
    · subst hl2
      simp only [hl1, ite_false] at h1
      simp only [ite_true] at h2
      by_cases h0 : steps idx = 0
      · simp [h0] at h2
      · simp only [h0, ite_false] at h2; injection h2 with h2; subst h2
        exact False.elim (hqdisj l1 a h1 idx hmem heq.symm)
    · simp only [hl1, hl2, ite_false] at h1 h2
      exact hdisj l1 l2 a b h1 h2 heq
  · intro l' lane hl' j hj
    dsimp only [batchLoad] at hl' hj
    have hj' := (mem_erase_iff_of_nodup hnodup).mp hj
    by_cases hll : l' = l
    · subst hll
      simp only [ite_true] at hl'
      by_cases h0 : steps idx = 0
      · simp [h0] at hl'
      · simp only [h0, ite_false] at hl'; injection hl' with hl'; subst hl'
        intro heq; exact hj'.1 (Fin.ext heq)
    · simp only [hll, ite_false] at hl'
      exact hqdisj l' lane hl' j hj'.2
  · exact hnodup.erase idx
  · intro j hj
    exact hqval j ((mem_erase_iff_of_nodup hnodup).mp hj).2
  · intro j hjnot hjlanes
    dsimp only [batchLoad] at hjnot hjlanes ⊢
    by_cases hji : j = idx
    · subst hji
      by_cases h0 : steps j = 0
      · rw [hqval j hmem, h0]; rfl
      · exfalso
        have hbad := hjlanes l { chain := j.val, hash := start j, left := steps j, val := st.vals j }
        simp only [ite_true, h0, ite_false] at hbad
        exact hbad trivial rfl
    · have hjnot' : j ∉ st.remaining := fun hm =>
        hjnot ((mem_erase_iff_of_nodup hnodup).mpr ⟨hji, hm⟩)
      refine hdone j hjnot' (fun l' lane hl' => ?_)
      by_cases hll : l' = l
      · subst hll; rw [hempty] at hl'; cases hl'
      · have hbad := hjlanes l' lane
        simp only [hll, ite_false] at hbad
        exact hbad hl'

theorem batchTick_preserves_inv {α : Type} {N W : Nat}
    (f : Fin N → Nat → α → α) (start steps : Fin N → Nat) (init : Fin N → α)
    (st : BatchState α N W)
    (hinv : BatchInv f start steps init st) :
    BatchInv f start steps init (batchTick f st) := by
  rcases hinv with ⟨hactive, hdisj, hqdisj, hnodup, hqval, hdone⟩
  refine ⟨?_, ?_, ?_, hnodup, ?_, ?_⟩
  · intro l lane hl
    dsimp only [batchTick] at hl
    cases hsl : st.lanes l with
    | none => rw [hsl] at hl; cases hl
    | some old =>
      rw [hsl] at hl
      obtain ⟨hi, hpos, hser⟩ := hactive l old hsl
      by_cases hle : old.left ≤ 1
      · simp [hle] at hl
      · simp only [hle, ite_false, hi, dite_true] at hl
        injection hl with hl; subst hl
        refine ⟨hi, by dsimp only; omega, ?_⟩
        have hsucc : old.left = (old.left - 1) + 1 := by omega
        rw [hsucc, serialChain_succ] at hser
        exact hser
  · intro l1 l2 a b h1 h2 heq
    dsimp only [batchTick] at h1 h2
    cases hs1 : st.lanes l1 with
    | none => rw [hs1] at h1; cases h1
    | some o1 =>
      cases hs2 : st.lanes l2 with
      | none => rw [hs2] at h2; cases h2
      | some o2 =>
        rw [hs1] at h1; rw [hs2] at h2
        by_cases hle1 : o1.left ≤ 1
        · simp [hle1] at h1
        · by_cases hle2 : o2.left ≤ 1
          · simp [hle2] at h2
          · obtain ⟨hi1, _, _⟩ := hactive l1 o1 hs1
            obtain ⟨hi2, _, _⟩ := hactive l2 o2 hs2
            simp only [hle1, ite_false, hi1, dite_true] at h1
            simp only [hle2, ite_false, hi2, dite_true] at h2
            injection h1 with h1; injection h2 with h2
            subst h1; subst h2
            exact hdisj l1 l2 o1 o2 hs1 hs2 heq
  · intro l lane hl j hj
    dsimp only [batchTick] at hl hj
    cases hsl : st.lanes l with
    | none => rw [hsl] at hl; cases hl
    | some old =>
      rw [hsl] at hl
      obtain ⟨hi, _, _⟩ := hactive l old hsl
      by_cases hle : old.left ≤ 1
      · simp [hle] at hl
      · simp only [hle, ite_false, hi, dite_true] at hl
        injection hl with hl; subst hl
        exact hqdisj l old hsl j hj
  · intro idx hmem
    dsimp only [batchTick]
    cases hf : (List.finRange W).find? (fun l =>
      match st.lanes l with
      | some lane => lane.chain == idx.val && lane.left == 1
      | none => false) with
    | none => exact hqval idx hmem
    | some l =>
      have hpred := List.find?_some hf
      cases hsl : st.lanes l with
      | none => rw [hsl] at hpred; cases hpred
      | some lane =>
        rw [hsl] at hpred
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        exact False.elim (hqdisj l lane hsl idx hmem hpred.1.symm)
  · intro idx hjnot hjlanes
    dsimp only [batchTick] at hjnot hjlanes ⊢
    cases hf : (List.finRange W).find? (fun l =>
      match st.lanes l with
      | some lane => lane.chain == idx.val && lane.left == 1
      | none => false) with
    | some l =>
      have hpred := List.find?_some hf
      cases hsl : st.lanes l with
      | none => rw [hsl] at hpred; cases hpred
      | some lane =>
        dsimp only
        rw [hsl] at hpred ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hi, _, hser⟩ := hactive l lane hsl
        have hidx : (⟨lane.chain, hi⟩ : Fin N) = idx := Fin.ext hpred.1
        rw [hpred.2, hidx] at hser
        simpa [serialChain] using hser
    | none =>
      refine hdone idx hjnot (fun l lane hsl heq => ?_)
      obtain ⟨hi, hpos, _⟩ := hactive l lane hsl
      by_cases h1 : lane.left = 1
      · have hnone := List.find?_eq_none.mp hf l (List.mem_finRange l)
        simp [hsl, heq, h1] at hnone
      · have hle : ¬ lane.left ≤ 1 := by omega
        have hbad := hjlanes l { chain := lane.chain, hash := lane.hash + 1, left := lane.left - 1,
                                 val := f ⟨lane.chain, hi⟩ lane.hash lane.val }
        simp only [hsl, hle, ite_false, hi, dite_true] at hbad
        exact hbad trivial heq

theorem batchChains_parallel_eq_serial {α : Type} {N W : Nat}
    (f : Fin N → Nat → α → α) (start steps : Fin N → Nat) (init : Fin N → α)
    (st : BatchState α N W)
    (hinv : BatchInv f start steps init st)
    (hrem : st.remaining = [])
    (hlanes : ∀ l : Fin W, st.lanes l = none) :
    ∀ idx : Fin N, st.vals idx = serialChain (f idx) (start idx) (steps idx) (init idx) := by
  intro idx
  refine hinv.2.2.2.2.2 idx (by simp [hrem]) (fun l lane hl => ?_)
  rw [hlanes l] at hl; cases hl

theorem batchInit_inv {α : Type} {N W : Nat}
    (f : Fin N → Nat → α → α) (start steps : Fin N → Nat) (init : Fin N → α) :
    BatchInv (W := W) f start steps init
      { vals := init, lanes := fun (_ : Fin W) => none, remaining := List.finRange N } := by
  refine ⟨?_, ?_, ?_, List.nodup_finRange N, ?_, ?_⟩
  · intro _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _; rfl
  · intro idx hnot _; exact False.elim (hnot (List.mem_finRange idx))

/-! ### 3. Parallel subtree-partitioned XMSS Merkle tree vs serial Merkle tree -/

def merkleRoot {α : Type} (hash : α → α → α) : (h : Nat) → (Nat → α) → Nat → α
  | 0, leaf, off => leaf off
  | h + 1, leaf, off =>
    hash (merkleRoot hash h leaf off) (merkleRoot hash h leaf (off + 2 ^ h))

def parallelMerkleRoot {α : Type} (hash : α → α → α) (k m : Nat) (leaf : Nat → α) (off : Nat) : α :=
  merkleRoot hash k (fun j => merkleRoot hash m leaf (off + j * 2 ^ m)) 0

private theorem merkleRoot_shift {α : Type} (hash : α → α → α) (m : Nat) (leaf : Nat → α) :
    ∀ d a b,
      merkleRoot hash d (fun j => merkleRoot hash m leaf (a + j * 2 ^ m)) b =
      merkleRoot hash d (fun j => merkleRoot hash m leaf ((a + b * 2 ^ m) + j * 2 ^ m)) 0 := by
  intro d
  induction d with
  | zero => intro a b; simp [merkleRoot]
  | succ d ih =>
    intro a b
    simp only [merkleRoot, Nat.zero_add]
    rw [ih a b, ih a (b + 2 ^ d), ih (a + b * 2 ^ m) (2 ^ d)]
    have h1 : a + (b + 2 ^ d) * 2 ^ m = (a + b * 2 ^ m) + 2 ^ d * 2 ^ m := by
      rw [Nat.add_mul, Nat.add_assoc]
    rw [h1]

/-- **Theorem 3a (Parallel XMSS Merkle root = serial Merkle root):** -/
theorem parallel_merkle_root_eq_serial {α : Type} (hash : α → α → α)
    (k m : Nat) (leaf : Nat → α) :
    ∀ off : Nat, parallelMerkleRoot hash k m leaf off = merkleRoot hash (k + m) leaf off := by
  induction k with
  | zero =>
    intro off
    simp [parallelMerkleRoot, merkleRoot]
  | succ k ih =>
    intro off
    unfold parallelMerkleRoot at ih ⊢
    rw [Nat.succ_add]
    simp only [merkleRoot, Nat.zero_add]
    rw [ih off, merkleRoot_shift hash m leaf k off (2 ^ k), ih (off + 2 ^ k * 2 ^ m), Nat.pow_add]

def merkleAuth {α : Type} (hash : α → α → α) : (h : Nat) → (Nat → α) → Nat → Nat → List α
  | 0, _, _, _ => []
  | h + 1, leaf, off, idx =>
    let half := 2 ^ h
    if idx < half then
      merkleAuth hash h leaf off idx ++ [merkleRoot hash h leaf (off + half)]
    else
      merkleAuth hash h leaf (off + half) (idx - half) ++ [merkleRoot hash h leaf off]

def parallelMerkleAuth {α : Type} (hash : α → α → α) (k m : Nat) (leaf : Nat → α)
    (off idx : Nat) : List α :=
  let subRoot : Nat → α := fun j => merkleRoot hash m leaf (off + j * 2 ^ m)
  merkleAuth hash m leaf (off + (idx / 2 ^ m) * 2 ^ m) (idx % 2 ^ m) ++
    merkleAuth hash k subRoot 0 (idx / 2 ^ m)

private theorem merkleAuth_shift {α : Type} (hash : α → α → α) (m : Nat) (leaf : Nat → α) :
    ∀ d a b i,
      merkleAuth hash d (fun j => merkleRoot hash m leaf (a + j * 2 ^ m)) b i =
      merkleAuth hash d (fun j => merkleRoot hash m leaf ((a + b * 2 ^ m) + j * 2 ^ m)) 0 i := by
  intro d
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro a b i
    simp only [merkleAuth, Nat.zero_add]
    by_cases hi : i < 2 ^ d
    · simp only [hi, ite_true]
      rw [ih a b i, merkleRoot_shift hash m leaf d a (b + 2 ^ d),
        merkleRoot_shift hash m leaf d (a + b * 2 ^ m) (2 ^ d)]
      have h1 : a + (b + 2 ^ d) * 2 ^ m = (a + b * 2 ^ m) + 2 ^ d * 2 ^ m := by
        rw [Nat.add_mul, Nat.add_assoc]
      rw [h1]
    · simp only [hi, ite_false]
      rw [ih a (b + 2 ^ d) (i - 2 ^ d), ih (a + b * 2 ^ m) (2 ^ d) (i - 2 ^ d),
        merkleRoot_shift hash m leaf d a b]
      have h1 : a + (b + 2 ^ d) * 2 ^ m = (a + b * 2 ^ m) + 2 ^ d * 2 ^ m := by
        rw [Nat.add_mul, Nat.add_assoc]
      rw [h1]

/-- **Theorem 3b (Parallel XMSS authentication path = serial authentication path):** -/
theorem parallel_merkle_auth_eq_serial {α : Type} (hash : α → α → α)
    (k m : Nat) (leaf : Nat → α) :
    ∀ off idx : Nat, idx < 2 ^ (k + m) →
      parallelMerkleAuth hash k m leaf off idx = merkleAuth hash (k + m) leaf off idx := by
  induction k with
  | zero =>
    intro off idx hidx
    simp only [Nat.zero_add] at hidx ⊢
    simp [parallelMerkleAuth, merkleAuth, Nat.div_eq_of_lt hidx, Nat.mod_eq_of_lt hidx]
  | succ k ih =>
    intro off idx hidx
    rw [Nat.succ_add] at hidx ⊢
    simp only [merkleAuth, parallelMerkleAuth, Nat.zero_add]
    have hpow : 2 ^ (k + m) = 2 ^ k * 2 ^ m := Nat.pow_add 2 k m
    have hmpos : 0 < 2 ^ m := Nat.two_pow_pos m
    by_cases hlt : idx < 2 ^ (k + m)
    · have hdiv_lt : idx / 2 ^ m < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul hmpos, ← hpow]; exact hlt
      simp only [hlt, hdiv_lt, ite_true, ← List.append_assoc]
      have hih := ih off idx hlt
      unfold parallelMerkleAuth at hih
      have hpr := parallel_merkle_root_eq_serial hash k m leaf (off + 2 ^ k * 2 ^ m)
      unfold parallelMerkleRoot at hpr
      rw [hih, merkleRoot_shift hash m leaf k off (2 ^ k), hpr, ← hpow]
    · have hdiv_ge : ¬ idx / 2 ^ m < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul hmpos, ← hpow]; exact hlt
      have hsub_lt : idx - 2 ^ (k + m) < 2 ^ (k + m) := by
        rw [Nat.pow_succ, Nat.mul_two] at hidx; omega
      have hdiv_sub : (idx - 2 ^ (k + m)) / 2 ^ m = idx / 2 ^ m - 2 ^ k := by
        have h1 : (idx - 2 ^ (k + m) + 2 ^ k * 2 ^ m) / 2 ^ m = (idx - 2 ^ (k + m)) / 2 ^ m + 2 ^ k :=
          Nat.add_mul_div_right _ _ hmpos
        have h2 : idx - 2 ^ (k + m) + 2 ^ k * 2 ^ m = idx := by rw [← hpow]; omega
        rw [h2] at h1; omega
      have hmod_sub : (idx - 2 ^ (k + m)) % 2 ^ m = idx % 2 ^ m := by
        have h1 : (idx - 2 ^ (k + m) + 2 ^ k * 2 ^ m) % 2 ^ m = (idx - 2 ^ (k + m)) % 2 ^ m :=
          Nat.add_mul_mod_self_right _ _ _
        have h2 : idx - 2 ^ (k + m) + 2 ^ k * 2 ^ m = idx := by rw [← hpow]; omega
        rw [h2] at h1; exact h1.symm
      simp only [hlt, hdiv_ge, ite_false, ← List.append_assoc]
      have hih := ih (off + 2 ^ (k + m)) (idx - 2 ^ (k + m)) hsub_lt
      unfold parallelMerkleAuth at hih
      rw [hdiv_sub, hmod_sub] at hih
      have hoff : off + (idx / 2 ^ m) * 2 ^ m =
          off + 2 ^ (k + m) + (idx / 2 ^ m - 2 ^ k) * 2 ^ m := by
        have hle' : 2 ^ k ≤ idx / 2 ^ m := Nat.le_of_not_lt hdiv_ge
        rw [hpow, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hle']
      have hpr := parallel_merkle_root_eq_serial hash k m leaf off
      unfold parallelMerkleRoot at hpr
      rw [hoff, merkleAuth_shift hash m leaf k off (2 ^ k) (idx / 2 ^ m - 2 ^ k), ← hpow, hih, hpr]

/-! ### 4. Parallel hypertree signing (`ht_sign_with_auth`) vs serial (`ht_sign`) -/

def layerCoords (hPrime : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | d + 1, idxTree, idxLeaf =>
    (idxTree, idxLeaf) ::
      layerCoords hPrime d (idxTree / 2 ^ hPrime) (idxTree % 2 ^ hPrime)

def htSignSerial {Msg WotsSig Auth : Type}
    (hPrime : Nat)
    (wotsSign : Msg → Nat → Nat → Nat → WotsSig)
    (xmssAuth : Nat → Nat → Nat → Auth)
    (xmssPkFromSig : Nat → WotsSig → Auth → Msg → Nat → Nat → Msg) :
    (j d : Nat) → Msg → Nat → Nat → List (WotsSig × Auth)
  | _, 0, _, _, _ => []
  | j, d + 1, root, idxTree, idxLeaf =>
    let w := wotsSign root j idxTree idxLeaf
    let a := xmssAuth j idxTree idxLeaf
    let nextRoot := xmssPkFromSig idxLeaf w a root j idxTree
    (w, a) :: htSignSerial hPrime wotsSign xmssAuth xmssPkFromSig
      (j + 1) d nextRoot (idxTree / 2 ^ hPrime) (idxTree % 2 ^ hPrime)

def htSignWithAuth {Msg WotsSig Auth : Type}
    (wotsSign : Msg → Nat → Nat → Nat → WotsSig)
    (xmssPkFromSig : Nat → WotsSig → Auth → Msg → Nat → Nat → Msg) :
    (j : Nat) → Msg → List ((Nat × Nat) × Auth) → List (WotsSig × Auth)
  | _, _, [] => []
  | j, root, ((idxTree, idxLeaf), a) :: rest =>
    let w := wotsSign root j idxTree idxLeaf
    let nextRoot := xmssPkFromSig idxLeaf w a root j idxTree
    (w, a) :: htSignWithAuth wotsSign xmssPkFromSig (j + 1) nextRoot rest

/-- **Theorem 4 (Parallel `ht_sign_with_auth` = serial `ht_sign`):** -/
theorem ht_sign_with_auth_eq_ht_sign {Msg WotsSig Auth : Type}
    (hPrime : Nat)
    (wotsSign : Msg → Nat → Nat → Nat → WotsSig)
    (xmssAuth : Nat → Nat → Nat → Auth)
    (xmssPkFromSig : Nat → WotsSig → Auth → Msg → Nat → Nat → Msg) :
    ∀ (d j : Nat) (root : Msg) (idxTree idxLeaf : Nat),
      let coords := layerCoords hPrime d idxTree idxLeaf
      let precomputed := coords.zipIdx.map (fun ((t, l), k) => ((t, l), xmssAuth (j + k) t l))
      htSignWithAuth wotsSign xmssPkFromSig j root precomputed =
        htSignSerial hPrime wotsSign xmssAuth xmssPkFromSig j d root idxTree idxLeaf := by
  intro d
  induction d with
  | zero => intro _ _ _ _; rfl
  | succ d ih =>
    intro j root idxTree idxLeaf
    dsimp only [layerCoords, List.zipIdx, List.map, htSignWithAuth, htSignSerial, Nat.add_zero]
    congr 1
    have hzip : ∀ (l : List (Nat × Nat)) (n : Nat),
        (l.zipIdx (n + 1)).map (fun ((t, lf), k) => ((t, lf), xmssAuth (j + k) t lf)) =
        (l.zipIdx n).map (fun ((t, lf), k) => ((t, lf), xmssAuth ((j + 1) + k) t lf)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons hd tl iht =>
        intro n
        dsimp only [List.zipIdx, List.map]
        rw [show j + (n + 1) = (j + 1) + n from by omega]
        exact congrArg _ (iht (n + 1))
    rw [hzip (layerCoords hPrime d (idxTree / 2 ^ hPrime) (idxTree % 2 ^ hPrime)) 0]
    exact ih (j + 1)
      (xmssPkFromSig idxLeaf (wotsSign root j idxTree idxLeaf) (xmssAuth j idxTree idxLeaf) root j idxTree)
      (idxTree / 2 ^ hPrime) (idxTree % 2 ^ hPrime)

/-! ### 5. Multi-signature batch verification (PR #30 `verify_batch_with_context`) vs serial -/

/-- Chunked `W`-way lane-sliced batch execution of any per-item hash (`batch_f`, `batch_h`, `batch_t`)
    across heterogeneous `PkSeed` / `Adrs` / payload tuples. Each chunk of up to `W` items runs
    in parallel Keccak lanes (proved equal to serial per lane by `laneSliced_parStep_eq_serial`). -/
def batchMapChunked {α β : Type} (W : Nat) (hW : 0 < W) (f : α → β) : List α → List β
  | [] => []
  | a :: tail =>
    let chunk := (a :: tail).take W
    let rest := (a :: tail).drop W
    chunk.map f ++ batchMapChunked W hW f rest
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- **Theorem 5a (Chunked `W`-way `batch_f` / `batch_h` / `batch_t` = serial `List.map`):**
    Packing arbitrary mixed-key inputs into `W`-wide SIMD chunks produces the exact same
    output list as evaluating each item sequentially. -/
theorem batchMapChunked_eq_map {α β : Type} (W : Nat) (hW : 0 < W) (f : α → β) :
    ∀ (xs : List α), batchMapChunked W hW f xs = xs.map f := by
  intro xs
  suffices h : ∀ n (l : List α), l.length ≤ n → batchMapChunked W hW f l = l.map f from
    h xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => simp [batchMapChunked]
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp [batchMapChunked]
    | cons a tail =>
      unfold batchMapChunked
      dsimp only
      have hlen : ((a :: tail).drop W).length ≤ n := by
        simp only [List.length_drop, List.length_cons] at hl ⊢
        omega
      rw [ih _ hlen, ← List.map_append, List.take_append_drop]

/-- Level-by-level batched auth-path climb across `B` items (models both FORS `a`-round
    `batch_h` climb and XMSS `h'`-round `batch_h` climb in `verify_batch_with_context`). -/
def batchClimb {Node Auth : Type}
    (step : Nat → Node → Auth → Node) :
    Nat → List (Node × List Auth) → List Node
  | 0, items => items.map Prod.fst
  | rounds + 1, items =>
    let stepped := items.map fun (n, auths) =>
      match auths with
      | [] => (n, [])
      | a :: rest => (step rounds n a, rest)
    batchClimb step rounds stepped

def serialClimb {Node Auth : Type}
    (step : Nat → Node → Auth → Node) :
    Nat → Node → List Auth → Node
  | 0, n, _ => n
  | rounds + 1, n, [] => serialClimb step rounds n []
  | rounds + 1, n, a :: rest => serialClimb step rounds (step rounds n a) rest

/-- **Theorem 5b (Batched round-synchronous climb = per-item serial climb):** -/
theorem batchClimb_eq_serial {Node Auth : Type}
    (step : Nat → Node → Auth → Node) :
    ∀ (rounds : Nat) (items : List (Node × List Auth)),
      batchClimb step rounds items =
        items.map (fun (n, auths) => serialClimb step rounds n auths) := by
  intro rounds
  induction rounds with
  | zero => intro items; rfl
  | succ r ih =>
    intro items
    unfold batchClimb
    rw [ih, List.map_map]
    congr 1
    funext ⟨n, auths⟩
    cases auths <;> rfl

/-- Top-level multi-signature batch verifier (`VerifyingKey::verify_batch_with_context`):
    validates every context length `≤ 255`, runs batched FORS + batched `D`-layer hypertree
    verification across all `B` items (possibly with distinct verifying keys), and accepts iff
    every recovered root equals its corresponding `vk.pk_root`. -/
def verifyBatchModel {Item Root : Type} [DecidableEq Root]
    (W : Nat) (hW : 0 < W)
    (ctxOk : Item → Bool)
    (recoverRoot : Item → Root)
    (expectedRoot : Item → Root)
    (items : List Item) : Bool :=
  if items.all ctxOk then
    let roots := batchMapChunked W hW recoverRoot items
    (roots.zip (items.map expectedRoot)).all (fun (r, e) => decide (r = e))
  else
    false

def verifyIndividualModel {Item Root : Type} [DecidableEq Root]
    (ctxOk : Item → Bool)
    (recoverRoot : Item → Root)
    (expectedRoot : Item → Root)
    (item : Item) : Bool :=
  ctxOk item && decide (recoverRoot item = expectedRoot item)

private theorem zip_map_all_eq {α β γ : Type} (f : α → β) (g : α → γ)
    (p : β → γ → Bool) (xs : List α) :
    ((xs.map f).zip (xs.map g)).all (fun x => p x.fst x.snd) =
      xs.all (fun x => p (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih]

/-- **Theorem 5c (PR #30 `verify_batch_with_context` = conjunction of individual `try_verify_with_context`):**
    For any batch size `B ≥ 0`, lane width `W > 0`, and arbitrary (possibly mixed) verifying keys,
    batch verification accepts if and only if every item passes individual verification. -/
theorem verifyBatchModel_eq_all_individual {Item Root : Type} [DecidableEq Root]
    (W : Nat) (hW : 0 < W)
    (ctxOk : Item → Bool)
    (recoverRoot : Item → Root)
    (expectedRoot : Item → Root)
    (items : List Item) :
    verifyBatchModel W hW ctxOk recoverRoot expectedRoot items =
      items.all (verifyIndividualModel ctxOk recoverRoot expectedRoot) := by
  unfold verifyBatchModel verifyIndividualModel
  rw [batchMapChunked_eq_map]
  dsimp only
  rw [zip_map_all_eq recoverRoot expectedRoot (fun r e => decide (r = e)) items]
  induction items with
  | nil => rfl
  | cons x xs ih =>
    cases hcx : ctxOk x <;> simp [hcx] at ih ⊢
    · rw [← ih]
      cases decide (∀ y ∈ xs, ctxOk y = true) <;> cases decide (recoverRoot x = expectedRoot x) <;> rfl

end AwslcSlhDsaX86.ParallelEquiv
