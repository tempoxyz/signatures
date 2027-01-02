import Release.Indexed
import Spec.Fips205

open Spec.Fips205
namespace SlhParallel.Table
set_option maxHeartbeats 800000

-- The block and digit lemmas follow Spec.Fips205.Completeness. They are
-- local there, so specialize the hash lengths to SHAKE here.
private theorem flat_length {α : Type} (xs : List α) (f : α → Bytes) {n : Nat}
    (hf : ∀ i, (f i).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, hf, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem range_length (k : Nat) (f : Nat → Bytes) {n : Nat}
    (hf : ∀ i, (f i).length = n) :
    ((List.range k).flatMap f).length = k * n := by
  rw [flat_length _ _ hf, List.length_range]

private theorem block_flat (p : Params) (f : Nat → Bytes)
    (hf : ∀ i, (f i).length = p.n) {i k : Nat} (hi : i < k) :
    block p ((List.range k).flatMap f) i = f i := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
  rw [ht, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, block]
  rw [List.drop_left' (range_length i f hf), List.take_left' (hf i)]

private theorem base_digits (m : Bytes) (b k inp bits total : Nat) :
    (base2bGo m b k inp bits total).length = k ∧
    ∀ x ∈ base2bGo m b k inp bits total, x < 2 ^ b := by
  induction k generalizing inp bits total with
  | zero => simp [base2bGo]
  | succ k ih =>
    simp only [base2bGo, List.length_cons, List.mem_cons]
    generalize base2bFill m b inp bits total = s
    obtain ⟨i, r, t⟩ := s
    have h := ih i (r - b) t
    refine ⟨congrArg Nat.succ h.1, ?_⟩
    intro x hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact h.2 _ hx

private theorem digit_bound (p : Params) (m : Bytes) {i : Nat} (hi : i < p.len) :
    (wotsDigits p m)[i]! ≤ p.w - 1 := by
  have h : ∀ x : Bytes, ∀ k, (base2b x p.lgw k).length = k ∧
      ∀ y ∈ base2b x p.lgw k, y < p.w := fun x k => base_digits x p.lgw k 0 0 0
  have hl : (wotsDigits p m).length = p.len := by
    unfold wotsDigits Params.len
    rw [List.length_append, (h _ _).1, (h _ _).1]
  have hm : (wotsDigits p m)[i]! ∈ wotsDigits p m := by
    rw [getElem!_pos (wotsDigits p m) i (show i < (wotsDigits p m).length by omega)]
    exact List.getElem_mem _
  generalize (wotsDigits p m)[i]! = d at *
  have hd : d < p.w := by
    unfold wotsDigits at hm
    rcases List.mem_append.mp hm with hm | hm <;> exact (h _ _).2 _ hm
  omega

private theorem chain_join (p : Params) (x : Bytes) (d : Nat) (pk : Bytes) (a : Adrs)
    (hd : d ≤ p.w - 1) :
    chain p (chain p x 0 d pk a) d (p.w - 1 - d) pk a = chain p x 0 (p.w - 1) pk a := by
  have he : List.range (p.w - 1) =
      List.range d ++ (List.range (p.w - 1 - d)).map (fun j => d + j) :=
    (congrArg List.range (Nat.add_sub_of_le hd).symm).trans List.range_add
  unfold chain
  rw [he, List.foldl_append, List.foldl_map]
  simp only [Nat.zero_add]


private theorem part_size (sk pk : Bytes) (a : Adrs) (i d : Nat) :
    (chain shake_128s (wotsSk shake_128s sk pk a i) 0 d pk { a with word2 := i }).length =
      shake_128s.n := by
  unfold chain
  exact List.foldlRecOn (motive := fun y : Bytes => y.length = shake_128s.n) _ _
    (Spec.Keccak.shake256_length _ _) (fun _ _ _ _ => Spec.Keccak.shake256_length _ _)

/-- Rows are independent of the message. Column zero is the secret
    element and columns one through fifteen are successive chain values. -/
abbrev Rows := List (List Bytes)

def generate (sk pk : Bytes) (a : Adrs) : Rows :=
  (List.range 35).map fun i => (List.range 16).map fun step =>
    chain shake_128s (wotsSk shake_128s sk pk a i) 0 step pk {a with word2 := i}

def select (table : Rows) (m : Bytes) :=
  (List.range 35).flatMap fun i => (table[i]!)[(wotsDigits shake_128s m)[i]!]!

def compress (table : Rows) (pk : Bytes) (a : Adrs) :=
  T shake_128s pk (wotsPkAdrs a) ((List.range 35).flatMap fun i => (table[i]!)[15]!)

theorem entry (sk pk : Bytes) (a : Adrs) (i j : Nat) (hi : i < 35) (hj : j < 16) :
    ((generate sk pk a)[i]!)[j]! =
      chain shake_128s (wotsSk shake_128s sk pk a i) 0 j pk {a with word2 := i} := by
  unfold generate
  rw [getElem!_pos _ i (by simp [hi]), List.getElem_map, List.getElem_range,
      getElem!_pos _ j (by simp [hj]), List.getElem_map, List.getElem_range]

theorem select_eq (sk pk : Bytes) (a : Adrs) (m : Bytes) :
    select (generate sk pk a) m = wotsSign shake_128s m sk pk a := by
  unfold select wotsSign
  change (List.range 35).flatMap _ = (List.range 35).flatMap _
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  exact entry sk pk a i _ h (Nat.lt_succ_of_le (digit_bound shake_128s m h))

theorem compress_eq (sk pk : Bytes) (a : Adrs) :
    compress (generate sk pk a) pk a = wotsPkGen shake_128s sk pk a := by
  unfold compress wotsPkGen
  apply congrArg (T shake_128s pk (wotsPkAdrs a))
  change (List.range 35).flatMap _ = (List.range 35).flatMap _
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  exact entry sk pk a i _ (List.mem_range.mp hi) (by decide)

theorem recover (sk pk : Bytes) (a : Adrs) (m : Bytes) :
    wotsPkFromSig shake_128s (select (generate sk pk a) m) m pk a =
      compress (generate sk pk a) pk a := by
  rw [select_eq, compress_eq]
  unfold wotsPkFromSig wotsPkGen
  apply congrArg (T shake_128s pk (wotsPkAdrs a))
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  unfold wotsSign
  rw [block_flat shake_128s _ (fun j => part_size sk pk a j _) hi']
  exact chain_join shake_128s _ _ pk _ (digit_bound shake_128s m hi')

theorem select_size (sk pk : Bytes) (a : Adrs) (m : Bytes) :
    (select (generate sk pk a) m).length = shake_128s.len * shake_128s.n := by
  rw [select_eq]
  exact range_length _ _ (fun i => part_size sk pk a i _)

end SlhParallel.Table
