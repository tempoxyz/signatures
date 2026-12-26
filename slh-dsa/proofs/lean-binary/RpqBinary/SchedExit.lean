import RpqBinary.SchedEntry
/-!
# \`sha256::schedule\` exit: copy W[0..64) to the caller and return

0x9038 to the \`ret\` at 0x9084: eight \`ldp q\`/\`stp q\` pairs copy the 256-byte
schedule from the frame at \`sp\` to the caller's buffer at \`x8 = sp + 0x120\`,
then x29/x30/x28 are restored, the frame is popped and control returns to x30.
-/
set_option linter.unusedSimpArgs false
namespace RpqBinary

def schedExitClob : List Nat := [28, 29, 30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem sched_exit (s : S) (F : W64)
    (hpc : s.pc = 0x9038#64) (hsp : s.sp = F) (hal : F.toNat % 16 = 0)
    (h8 : s.r 8 = F + 0x120#64) (hrange : F.toNat + 0x220 < 2 ^ 64) :
    Runs 20 s (fun t => t.pc = read64 s.mem (F + 0x108#64) ∧ t.sp = F + 0x120#64 ∧
      (∀ j < 64, read32 t.mem (F + BitVec.ofNat 64 (0x120 + 4 * j)) =
        read32 s.mem (F + BitVec.ofNat 64 (4 * j))) ∧
      (∀ x, 256 ≤ (x - (F + 0x120#64)).toNat → t.mem x = s.mem x) ∧
      t.r 29 = read64 s.mem (F + 0x100#64) ∧ t.r 30 = read64 s.mem (F + 0x108#64) ∧
      t.r 28 = read64 s.mem (F + 0x110#64) ∧
      ∀ j, j ∉ schedExitClob → t.r j = s.r j) := by
  iterate 20 rstepb
  apply Runs.done
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [read64, BitVec.add_assoc, BitVec.reduceAdd, upd_same, upd_ne]
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp (disch := first | decide | (unfold Disj; decide) | (apply disj_add; unfold Disj; decide) | (apply disj_add0l; unfold Disj; decide) | (apply disj_add0r; unfold Disj; decide)) only
      [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, BitVec.ofNat_eq_ofNat, read32_write32_same, read32_write32_disj]
  · intro x hx
    simp (disch := first | assumption | decide) only [write32_outside' (lo := 0x120#64) (len := 256)]
  · simp (disch := decide) only [read64, BitVec.add_assoc, BitVec.reduceAdd, upd_same, upd_ne]
  · simp (disch := decide) only [read64, BitVec.add_assoc, BitVec.reduceAdd, upd_same, upd_ne]
  · simp (disch := decide) only [read64, BitVec.add_assoc, BitVec.reduceAdd, upd_same, upd_ne]
  · intro j hj
    simp only [schedExitClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
    simp only [upd]; simp [hj]
end RpqBinary
