import Spec.AppleKeccakWitness
import Spec.SlhDsa

namespace LinkedArm.Digest
open Spec Spec.Keccak

/-- The output loop in the linked finish function, specialized to the first rate block. -/
def output (lanes : State) (i : Nat) : Nat → Bytes
  | 0 => []
  | k+1 => ((lanes[i/8]! >>> (8*(i%8))).truncate 8) :: output lanes (i+1) k

private theorem output_eq (lanes : State) (i n : Nat) (h : i+n ≤ 136) :
    output lanes i n = squeeze lanes i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hne : i ≠ 136 := by omega
    simp only [output, squeeze, if_neg hne, extractByte]
    rw [ih (i+1) (by omega)]

/-- Apply the padding masks and first-block output loop to the permutation
    decoded for a particular release image. -/
def finishWith (permutation : State → State) (s : State × Nat) (n : Nat) : Bytes :=
  let a := s.1.setIfInBounds (s.2 / 8) (s.1[s.2 / 8]! ^^^ ((31 : Lane) <<< (8*(s.2%8))))
  let b := a.setIfInBounds 16 (a[16]! ^^^ 0x8000000000000000)
  output (permutation b) 0 n

def finish (scratch : Lane → ArmSha3Binary.Registers) :=
  finishWith (linkedConstants.foldl (machineRound scratch))

theorem finishWith_eq (permutation : State → State) (correct : ∀ a, permutation a = permute a)
    (s : State × Nat) (n : Nat) (hn : n ≤ 136) :
    finishWith permutation s n = squeeze (finalize s) 0 n := by
  unfold finishWith
  rw [output_eq _ _ _ (by omega), correct]
  rfl

theorem finish_eq (scratch : Lane → ArmSha3Binary.Registers) (s : State × Nat) (n : Nat)
    (hn : n ≤ 136) : finish scratch s n = squeeze (finalize s) 0 n := by
  exact finishWith_eq _ (fun a => permutation_eq a scratch) s n hn

private theorem feed_cursor (s : State × Nat) (b : Byte) (h : s.2 < 136) :
    (feed s b).2 < 136 := by
  unfold feed
  split <;> simp_all <;> omega

theorem reachable_cursor (bs : Bytes) : (bs.foldl feed initial).2 < 136 := by
  induction bs using List.reverseRecOn with
  | nil => decide
  | append_singleton pre b ih =>
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using feed_cursor _ b ih

theorem cursor_mod (bs : Bytes) : (bs.foldl feed initial).2 = bs.length % 136 := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre b ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, feed, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, ih]
    split <;> simp only <;> omega

private theorem reachable_size (bs : Bytes) : (bs.foldl feed initial).1.size = 25 := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre b ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, feed]
    split
    · have last : rc = rc.extract 0 23 ++ #[rc[23]!] := by decide
      unfold permute
      rw [last, Array.foldl_append]
      simp [round]
    · simpa [xorByte] using ih

/-- Streaming the buffers identified by the linked caller preserves both
    the hash state and the valid cursor required by the next native call. -/
theorem hashFields_eq (permutation : State → State) (correct : ∀ a, permutation a = permute a)
    (absorb : State × Nat → Bytes → State × Nat)
    (step : ∀ (pre field : Bytes), field.length < 2^63 →
      (pre.foldl feed initial).1.size = 25 → (pre.foldl feed initial).2 < 136 →
      absorb (pre.foldl feed initial) field = (pre ++ field).foldl feed initial)
    (fields : List Bytes) (short : ∀ field ∈ fields, field.length < 2^63)
    (n : Nat) (bound : n ≤ 136) :
    (fields.foldl absorb initial).2 = fields.flatten.length % 136 ∧
      finishWith permutation (fields.foldl absorb initial) n = shake256 fields.flatten n := by
  have run (xs : List Bytes) (pre : Bytes) (room : ∀ b ∈ xs, b.length < 2^63) :
      xs.foldl absorb (pre.foldl feed initial) = (pre ++ xs.flatten).foldl feed initial := by
    induction xs generalizing pre with
    | nil => simp
    | cons field rest ih =>
      rw [List.foldl_cons, step pre field (room _ (by simp)) (reachable_size pre) (reachable_cursor pre),
        ih _ (fun b hb => room b (by simp [hb]))]
      simp [List.flatten_cons, List.append_assoc]
  have allFields := run fields [] short
  simp only [List.foldl_nil, List.nil_append] at allFields
  rw [allFields, finishWith_eq _ correct _ _ bound]
  exact ⟨cursor_mod _, rfl⟩

/-- The four actual calls in H_msg, under the functional contract for the streaming
    sponge absorb operation. The Mach-O driver checker binds these buffers and their order. -/
theorem hmsg_eq (scratch : Lane → ArmSha3Binary.Registers)
    (absorb : State × Nat → Bytes → State × Nat)
    (habs : ∀ pre b : Bytes, absorb (pre.foldl feed initial) b = (pre ++ b).foldl feed initial)
    (p : Params) (hf : p.family = .shake)
    (hn : p.m ≤ 136) (r seed root msg : Bytes) :
    finish scratch (absorb (absorb (absorb (absorb initial r) seed) root) msg) p.m =
      Hmsg p r seed root msg := by
  rw [show absorb initial r = r.foldl feed initial by simpa using habs [] r,
      habs, habs, habs, finish_eq _ _ _ hn]
  simp [Hmsg, hf, shake256]

end LinkedArm.Digest
