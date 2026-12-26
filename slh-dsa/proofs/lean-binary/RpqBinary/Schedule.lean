import RpqBinary.Exec
import Spec.Sha256

/-!
# The message-schedule function

Symbolic execution of \`sha256::schedule\` (entry 0x8e34): the load of the
sixteen big-endian block words, the 48-iteration expansion loop at 0x8ff4, and
the copy of the 64 words to the caller's buffer.
-/

set_option linter.unusedSimpArgs false

namespace RpqBinary
open Spec Spec.SHA256

def schedClob : List Nat := [10, 11, 12, 13, 14, 15, 16, 17]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sched_body (s : S) (F o : W64) (w0 w1 w9 w14 : Word)
    (hpc : s.pc = 0x8ff4#64) (h9 : s.r 9 = F) (h10 : s.r 10 = o)
    (r0 : read32 s.mem (F + o) = w0) (r1 : read32 s.mem (F + (o + 4#64)) = w1)
    (r14 : read32 s.mem (F + (o + 0x38#64)) = w14) (r9 : read32 s.mem (F + (o + 0x24#64)) = w9) :
    Runs 17 s (fun t => t.pc = (if o + 4#64 = 0xc0#64 then 0x9038#64 else 0x8ff4#64) ∧
      t.r 10 = o + 4#64 ∧ t.sp = s.sp ∧
      t.mem = write32 s.mem (F + (o + 0x40#64)) (ssig1 w14 + w9 + ssig0 w1 + w0) ∧
      ∀ j, j ∉ schedClob → t.r j = s.r j) := by
  iterate 17 rstep
  by_cases hi : o + 4#64 = 0xc0#64 <;>
    simp only [hi, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true, reduceIte] <;>
    apply Runs.done <;>
    refine ⟨rfl, ?_, rfl, ?_, ?_⟩ <;>
    simp (disch := decide) only [upd_same, upd_ne, hi] <;>
    first
    | rfl
    | (intro j hj
       simp only [schedClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
       simp only [upd]; simp [hj])
    | (congr 1
       simp only [ssig0, ssig1, BitVec.add_assoc]
       simp only [BitVec.add_assoc, BitVec.add_comm, add_left_comm']
       done)

theorem ofNat_add' (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.add_mod]

theorem disj_ofNat (F : W64) (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : b + 4 ≤ a ∨ a + 4 ≤ b) : Disj (F + BitVec.ofNat 64 a) (F + BitVec.ofNat 64 b) := by
  unfold Disj
  rw [add_sub_add_left']
  rcases h with h | h
  · rw [BitVec.toNat_sub]; simp; omega
  · rw [BitVec.toNat_sub]; simp; omega

theorem out_ofNat (F x : W64) (len c : Nat) (hc : c + 4 ≤ len) (hl : len < 2 ^ 32)
    (h : len ≤ (x - F).toNat) : 4 ≤ (x - (F + BitVec.ofNat 64 c)).toNat := by
  have e : x - (F + BitVec.ofNat 64 c) = (x - F) - BitVec.ofNat 64 c := by bv_omega
  have hc' : (BitVec.ofNat 64 c).toNat = c := by simp; omega
  have hx := (x - F).isLt
  rw [e, BitVec.toNat_sub, hc']; omega

/-- Words \`0 … t-1\` of \`W\` sit at \`F + 4j\`. -/
def WInv (m : Mem) (F : W64) (W : Nat → Word) (t : Nat) : Prop :=
  ∀ j, j < t → read32 m (F + BitVec.ofNat 64 (4 * j)) = W j

/-- \`x\` lies outside the \`len\` bytes from \`F\`. -/
def Outside (F : W64) (len : Nat) (x : W64) : Prop := len ≤ (x - F).toNat

theorem sched_loop (F : W64) (W : Nat → Word)
    (hrec : ∀ t, 16 ≤ t → t < 64 → W t = ssig1 (W (t - 2)) + W (t - 7) + ssig0 (W (t - 15)) + W (t - 16))
    (n : Nat) : ∀ (s : S) (t : Nat), 0 < n → t + n = 64 → 16 ≤ t → s.pc = 0x8ff4#64 → s.r 9 = F →
    s.r 10 = BitVec.ofNat 64 (4 * (t - 16)) → WInv s.mem F W t →
    Runs (17 * n) s (fun u => u.pc = 0x9038#64 ∧ WInv u.mem F W 64 ∧
      (∀ x, Outside F 256 x → u.mem x = s.mem x) ∧ u.sp = s.sp ∧
      ∀ j, j ∉ schedClob → u.r j = s.r j) := by
  induction n with
  | zero => intro s t h; omega
  | succ k ih =>
    intro s t _ htn ht16 hpc h9 h10 hinv
    have e4 : BitVec.ofNat 64 (4 * (t - 16)) + 4#64 = BitVec.ofNat 64 (4 * (t - 15)) := by
      rw [ofNat_add']; congr 1; omega
    have e38 : BitVec.ofNat 64 (4 * (t - 16)) + 0x38#64 = BitVec.ofNat 64 (4 * (t - 2)) := by
      rw [ofNat_add']; congr 1; omega
    have e24 : BitVec.ofNat 64 (4 * (t - 16)) + 0x24#64 = BitVec.ofNat 64 (4 * (t - 7)) := by
      rw [ofNat_add']; congr 1; omega
    have e40 : BitVec.ofNat 64 (4 * (t - 16)) + 0x40#64 = BitVec.ofNat 64 (4 * t) := by
      rw [ofNat_add']; congr 1; omega
    have hb := sched_body s F (BitVec.ofNat 64 (4 * (t - 16))) (W (t - 16)) (W (t - 15))
      (W (t - 7)) (W (t - 2)) hpc h9 h10 (hinv _ (by omega))
      (by rw [e4]; exact hinv _ (by omega)) (by rw [e38]; exact hinv _ (by omega))
      (by rw [e24]; exact hinv _ (by omega))
    rw [e40, ← hrec t ht16 (by omega)] at hb
    have hinv' : ∀ m, m = write32 s.mem (F + BitVec.ofNat 64 (4 * t)) (W t) → WInv m F W (t + 1) := by
      rintro m rfl j hj
      rcases Nat.lt_or_ge j t with h | h
      · rw [read32_write32_disj _ _ _ _ (disj_ofNat F _ _ (by omega) (by omega) (by omega))]
        exact hinv j h
      · have : j = t := by omega
        subst this; exact read32_write32_same _ _ _
    have hfr : ∀ x, Outside F 256 x →
        write32 s.mem (F + BitVec.ofNat 64 (4 * t)) (W t) x = s.mem x := by
      intro x hx
      exact write32_apply_out _ _ _ _ (out_ofNat F x 256 _ (by omega) (by omega) hx)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h63 : t = 63 := by omega
      subst h63
      refine Runs.mono hb ?_
      rintro u ⟨hpc', h10', hsp, hm, hfrr⟩
      refine ⟨by simpa using hpc', hinv' _ hm, ?_, hsp, hfrr⟩
      intro x hx; rw [hm]; exact hfr x hx
    · have hne : ¬ (BitVec.ofNat 64 (4 * (t - 16)) + 4#64 = 0xc0#64) := by
        rw [e4]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have e : 17 * (k + 1) = 17 + 17 * k := by omega
      rw [e]
      refine Runs.seq hb ?_
      rintro u ⟨hpc', h10', hsp, hm, hfrr⟩
      rw [if_neg hne] at hpc'
      have := ih u (t + 1) hkpos (by omega) (by omega) hpc' (by rw [hfrr 9 (by decide), h9])
        (by rw [h10', e4]; congr 2) (hinv' _ hm)
      refine Runs.mono this ?_
      rintro v ⟨hpc'', hinv'', hfr'', hsp', hfrr'⟩
      refine ⟨hpc'', hinv'', ?_, by rw [hsp', hsp], ?_⟩
      · intro x hx; rw [hfr'' x hx, hm]; exact hfr x hx
      · intro j hj; rw [hfrr' j hj, hfrr j hj]

end RpqBinary
