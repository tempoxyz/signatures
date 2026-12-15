import RpqBinary.Sched
import RpqBinary.Round
/-!
# \`rpq_compress_portable\`: prologue, state loads and epilogue

The straight-line pieces of the compression function around the call to
\`schedule\` and the round loop.
-/
set_option linter.unusedSimpArgs false
namespace RpqBinary
open Spec Spec.SHA256

def proClob : List Nat := [0, 1, 2, 8, 9, 19, 20, 21, 29, 30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- 0x8c70 to the call of \`schedule\`: push the frame, check \`off + 64 ≤ len\`
(the panic branch is not taken), marshal the arguments and \`bl\`. -/
theorem comp_pro (s : S) (C Sp D len off O : W64)
    (hpc : s.pc = 0x8c70#64) (hsp : s.sp = C + 0x150#64) (hal : C.toNat % 16 = 0)
    (h0 : s.r 0 = Sp) (h1 : s.r 1 = D) (h2 : s.r 2 = len) (h3 : s.r 3 = off) (h8 : s.r 8 = O)
    (hlen : off.toNat + 64 ≤ len.toNat) :
    Runs 18 s (fun t => t.pc = 0x8e34#64 ∧ t.sp = C ∧ t.r 30 = 0x8cb8#64 ∧ t.r 0 = D ∧
      t.r 1 = len ∧ t.r 2 = off ∧ t.r 8 = C ∧ t.r 19 = O ∧ t.r 20 = Sp ∧ t.r 21 = C ∧
      read64 t.mem (C + 0x100#64) = s.r 29 ∧ read64 t.mem (C + 0x108#64) = s.r 30 ∧
      read64 t.mem (C + 0x110#64) = s.r 28 ∧ read64 t.mem (C + 0x120#64) = s.r 24 ∧
      read64 t.mem (C + 0x128#64) = s.r 23 ∧ read64 t.mem (C + 0x130#64) = s.r 22 ∧
      read64 t.mem (C + 0x138#64) = s.r 21 ∧ read64 t.mem (C + 0x140#64) = s.r 20 ∧
      read64 t.mem (C + 0x148#64) = s.r 19 ∧
      (∀ x, 0x50 ≤ (x - (C + 0x100#64)).toNat → t.mem x = s.mem x) ∧
      ∀ j, j ∉ proClob → t.r j = s.r j) := by
  iterate 18 rstepb
  apply Runs.done
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp (disch := decide) only [upd_same, upd_ne, BitVec.add_zero]; done)
    | (simp (disch := first | decide | (unfold Disj; decide) | (apply disj_add; unfold Disj; decide) | (apply disj_add0l; unfold Disj; decide) | (apply disj_add0r; unfold Disj; decide)) only
        [read64, BitVec.add_assoc, BitVec.reduceAdd, read32_write32_same, read32_write32_disj]
       exact extr_split _)
    | (intro x hx
       simp (disch := first | assumption | decide) only [write32_outside' (lo := 0x100#64) (len := 0x50)]; done)
    | (intro j hj
       simp only [proClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
       simp only [upd]; simp [hj])

def loadClob : List Nat := [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- 0x8cb8 to the loop head: load the eight state words and set up the loop. -/
theorem comp_load (s : S) (Sp : W64) (sw : Nat → Word)
    (hpc : s.pc = 0x8cb8#64) (h20 : s.r 20 = Sp)
    (hst : ∀ i < 8, read32 s.mem (Sp + BitVec.ofNat 64 (4 * i)) = sw i) :
    Runs 15 s (fun t => t.pc = 0x8cf4#64 ∧
      Regs t (sw 0, sw 1, sw 2, sw 3, sw 4, sw 5, sw 6, sw 7) ∧
      t.r 13 = 0#64 ∧ t.r 3 = Program.kAddr ∧
      t.r 12 = (sw 0).setWidth 64 ∧ t.r 14 = (sw 1).setWidth 64 ∧ t.r 8 = (sw 2).setWidth 64 ∧
      t.r 9 = (sw 3).setWidth 64 ∧ t.r 10 = (sw 4).setWidth 64 ∧ t.r 11 = (sw 5).setWidth 64 ∧
      t.r 16 = (sw 6).setWidth 64 ∧ t.r 15 = (sw 7).setWidth 64 ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ ∀ j, j ∉ loadClob → t.r j = s.r j) := by
  have w0 : read32 s.mem Sp = sw 0 := by simpa using hst 0 (by decide)
  have w1 := hst 1 (by decide); have w2 := hst 2 (by decide); have w3 := hst 3 (by decide)
  have w4 := hst 4 (by decide); have w5 := hst 5 (by decide); have w6 := hst 6 (by decide)
  have w7 := hst 7 (by decide)
  simp only [Nat.reduceMul] at w1 w2 w3 w4 w5 w6 w7
  clear hst
  iterate 15 rstepb
  apply Runs.done
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  all_goals first
    | (simp (disch := decide) only [upd_same, upd_ne, sw32]; done)
    | (simp (disch := decide) only [upd_same, upd_ne, sw32]; rfl)
    | (intro j hj
       simp only [loadClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
       simp only [upd]; simp [hj])

def epiClob : List Nat := [8, 9, 12, 13, 19, 20, 21, 22, 23, 24, 28, 29, 30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- 0x8d7c to the \`ret\`: add the working variables into the input state, store
the eight output words at x19, restore the callee-saved registers and return. -/
theorem comp_epi (s : S) (C O : W64) (sw : Nat → Word) (fin : State)
    (hpc : s.pc = 0x8d7c#64) (hsp : s.sp = C) (hal : C.toNat % 16 = 0)
    (hr : Regs s fin) (h5 : s.r 5 = s.r 4) (h2 : s.r 2 = s.r 7)
    (h12 : s.r 12 = (sw 0).setWidth 64) (h14 : s.r 14 = (sw 1).setWidth 64)
    (h8 : s.r 8 = (sw 2).setWidth 64) (h9 : s.r 9 = (sw 3).setWidth 64)
    (h10 : s.r 10 = (sw 4).setWidth 64) (h11 : s.r 11 = (sw 5).setWidth 64)
    (h16 : s.r 16 = (sw 6).setWidth 64) (h15 : s.r 15 = (sw 7).setWidth 64)
    (h19 : s.r 19 = O)
    (hsepO1 : 32 ≤ ((C + 0x100#64) - O).toNat) (hsepO2 : 0x50 ≤ (O - (C + 0x100#64)).toNat) :
    Runs 19 s (fun t => t.pc = read64 s.mem (C + 0x108#64) ∧ t.sp = C + 0x150#64 ∧
      read32 t.mem O = fin.1 + sw 0 ∧
      read32 t.mem (O + 4#64) = fin.2.1 + sw 1 ∧
      read32 t.mem (O + 8#64) = fin.2.2.1 + sw 2 ∧
      read32 t.mem (O + 12#64) = fin.2.2.2.1 + sw 3 ∧
      read32 t.mem (O + 16#64) = fin.2.2.2.2.1 + sw 4 ∧
      read32 t.mem (O + 20#64) = fin.2.2.2.2.2.1 + sw 5 ∧
      read32 t.mem (O + 24#64) = fin.2.2.2.2.2.2.1 + sw 6 ∧
      read32 t.mem (O + 28#64) = fin.2.2.2.2.2.2.2 + sw 7 ∧
      (∀ x, 32 ≤ (x - O).toNat → t.mem x = s.mem x) ∧
      t.r 29 = read64 s.mem (C + 0x100#64) ∧ t.r 30 = read64 s.mem (C + 0x108#64) ∧
      t.r 28 = read64 s.mem (C + 0x110#64) ∧ t.r 24 = read64 s.mem (C + 0x120#64) ∧
      t.r 23 = read64 s.mem (C + 0x128#64) ∧ t.r 22 = read64 s.mem (C + 0x130#64) ∧
      t.r 21 = read64 s.mem (C + 0x138#64) ∧ t.r 20 = read64 s.mem (C + 0x140#64) ∧
      t.r 19 = read64 s.mem (C + 0x148#64) ∧
      ∀ j, j ∉ epiClob → t.r j = s.r j) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := fin
  obtain ⟨h6, h4, h1, h0, h20, h7, h17, h18⟩ := hr
  simp only at h6 h4 h1 h0 h20 h7 h17 h18
  iterate 19 rstepb
  apply Runs.done
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp (disch := decide) only [read64, BitVec.add_assoc, BitVec.reduceAdd, upd_same, upd_ne]; done)
    | (simp (disch := first | decide | (unfold Disj; decide) | (apply disj_add; unfold Disj; decide) | (apply disj_add0l; unfold Disj; decide) | (apply disj_add0r; unfold Disj; decide)) only [read32_write32_same, read32_write32_disj, sw32, BitVec.add_zero]; done)
    | (intro x hx
       simp (disch := first | assumption | decide) only [write32_outside (len := 32), write32_outside0 (len := 32)]; done)
    | (intro j hj
       simp only [epiClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
       simp only [upd]; simp [hj])
end RpqBinary
