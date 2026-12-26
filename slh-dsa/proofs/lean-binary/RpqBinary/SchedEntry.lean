import RpqBinary.Schedule
/-!
# \`sha256::schedule\` entry: frame setup and the 16 big-endian block loads

The straight-line prefix of \`schedule\` (0x8e34 to the loop head 0x8ff4):
allocate the 0x120-byte frame, save x29/x30/x28, zero W[16..64), and for each
of the 16 block words check the slice bound (never taken under the length
precondition), load it, byte-swap it and store it at \`sp + 4 j\`.
-/
set_option linter.unusedSimpArgs false
namespace RpqBinary

/-- Byte swap of a 32-bit word, as \`rev\` computes it. -/
def bswap (x : W32) : W32 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8

theorem extr_split (x : W64) : x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h : i < 32
  · simp [h]; rw [BitVec.getLsbD_eq_getElem (by omega)]
  · simp only [h, ↓reduceDIte]
    have : 32 + (i - 32) = i := by omega
    simp [this]; rw [BitVec.getLsbD_eq_getElem (by omega)]

def schedEntryClob : List Nat := [9, 10, 11, 12, 29]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem sched_entry (s : S) (F B D off len : W64) (rw : Nat → W32)
    (hpc : s.pc = 0x8e34#64) (hsp : s.sp = F + 0x120#64) (hal : F.toNat % 16 = 0)
    (h0 : s.r 0 = D) (h1 : s.r 1 = len) (h2 : s.r 2 = off)
    (hB : D + off = B) (hB' : ∀ c, D + (off + c) = B + c)
    (hlen : off.toNat + 64 ≤ len.toNat)
    (hsep1 : 0x120 ≤ (B - F).toNat) (hsep2 : (B - F).toNat ≤ 2 ^ 64 - 64)
    (hw : ∀ j < 16, read32 s.mem (B + BitVec.ofNat 64 (4 * j)) = rw j) :
    Runs 112 s (fun t => t.pc = 0x8ff4#64 ∧ t.r 9 = F ∧ t.r 10 = 0#64 ∧ t.sp = F ∧
      WInv t.mem F (fun j => bswap (rw j)) 16 ∧
      (∀ x, Outside F 0x120 x → t.mem x = s.mem x) ∧
      read64 t.mem (F + 0x100#64) = s.r 29 ∧ read64 t.mem (F + 0x108#64) = s.r 30 ∧
      read64 t.mem (F + 0x110#64) = s.r 28 ∧ t.r 29 = F + 0x100#64 ∧
      ∀ j, j ∉ schedEntryClob → t.r j = s.r j) := by
  have w0 : read32 s.mem B = rw 0 := by simpa using hw 0 (by decide)
  have w1 := hw 1 (by decide); have w2 := hw 2 (by decide); have w3 := hw 3 (by decide)
  have w4 := hw 4 (by decide); have w5 := hw 5 (by decide); have w6 := hw 6 (by decide)
  have w7 := hw 7 (by decide); have w8 := hw 8 (by decide); have w9 := hw 9 (by decide)
  have w10 := hw 10 (by decide); have w11 := hw 11 (by decide); have w12 := hw 12 (by decide)
  have w13 := hw 13 (by decide); have w14 := hw 14 (by decide); have w15 := hw 15 (by decide)
  simp only [Nat.reduceMul] at w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  clear hw
  iterate 112 rstepb
  apply Runs.done
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [upd_same, upd_ne, BitVec.add_zero]
  · simp (disch := decide) only [upd_same, upd_ne]; rfl
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp (disch := first | decide | (unfold Disj; decide) | (apply disj_add; unfold Disj; decide) | (apply disj_add0l; unfold Disj; decide) | (apply disj_add0r; unfold Disj; decide)) only
      [Nat.reduceMul, BitVec.add_zero, BitVec.ofNat_eq_ofNat, read32_write32_same, read32_write32_disj, bswap] <;> rfl
  · intro x hx
    unfold Outside at hx
    simp (disch := first | assumption | decide) only [write32_outside (len := 288), write32_outside0 (len := 288)]
  all_goals first
    | (simp (disch := first | decide | (unfold Disj; decide) | (apply disj_add; unfold Disj; decide) | (apply disj_add0l; unfold Disj; decide) | (apply disj_add0r; unfold Disj; decide)) only
        [read64, BitVec.add_assoc, BitVec.reduceAdd, read32_write32_same, read32_write32_disj]
       exact extr_split _)
    | (simp (disch := decide) only [upd_same, upd_ne]; done)
    | (intro j hj
       simp only [schedEntryClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
       simp only [upd]; simp [hj])
end RpqBinary
