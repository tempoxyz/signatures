import RpqBinary.Exec
import Spec.Sha256

/-!
# The compression round loop

One iteration of the round loop at 0x8cf4 (34 instructions), stated against a
round function that takes the round constant and message word explicitly.
-/

set_option linter.unusedSimpArgs false

namespace RpqBinary
open Spec Spec.SHA256

/-- FIPS 180-4 round with the constant and message word passed in. -/
def rnd (k w : Word) (st : State) : State :=
  let (a, b, c, d, e, f, g, h) := st
  let t1 := h + bsig1 e + ch e f g + k + w
  let t2 := bsig0 a + maj a b c
  (t1 + t2, a, b, c, d + t1, e, f, g)

theorem round_eq_rnd (w : List Word) (st : State) (t : Nat) :
    round w st t = rnd K[t]! w[t]! st := rfl

/-- The eight working variables as held in registers at the loop head. -/
def Regs (s : S) (st : State) : Prop :=
  s.r 6 = st.1.setWidth 64 ∧ s.r 4 = st.2.1.setWidth 64 ∧ s.r 1 = st.2.2.1.setWidth 64 ∧
  s.r 0 = st.2.2.2.1.setWidth 64 ∧ s.r 20 = st.2.2.2.2.1.setWidth 64 ∧
  s.r 7 = st.2.2.2.2.2.1.setWidth 64 ∧ s.r 17 = st.2.2.2.2.2.2.1.setWidth 64 ∧
  s.r 18 = st.2.2.2.2.2.2.2.setWidth 64

/-- Registers the round body writes. -/
def roundClob : List Nat := [0, 1, 2, 4, 5, 6, 7, 13, 17, 18, 20, 22, 23, 24]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem round_body (s : S) (st : State) (i : W64) (kw ww : Word)
    (hpc : s.pc = 0x8cf4#64) (hr : Regs s st) (h13 : s.r 13 = i)
    (hk : read32 s.mem (s.r 3 + i) = kw) (hw : read32 s.mem (s.r 21 + i) = ww) :
    Runs 34 s (fun t => t.pc = (if i + 4#64 = 256#64 then 0x8d7c#64 else 0x8cf4#64) ∧
      Regs t (rnd kw ww st) ∧ t.r 5 = t.r 4 ∧ t.r 2 = t.r 7 ∧
      t.r 13 = i + 4#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ∀ j, j ∉ roundClob → t.r j = s.r j) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := st
  obtain ⟨h6, h4, h1, h0, h20, h7, h17, h18⟩ := hr
  simp only at h6 h4 h1 h0 h20 h7 h17 h18
  iterate 34 rstep
  by_cases hi : i + 4#64 = 256#64 <;>
    simp only [hi, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true, reduceIte] <;>
    apply Runs.done <;>
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, rfl, rfl, ?_⟩ <;>
    simp (disch := decide) only [rnd, upd_same, upd_ne, hi] <;>
    first
    | rfl
    | (intro j hj
       simp only [roundClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
       simp only [upd]; simp [hj])
    | (congr 1
       simp only [bsig0, bsig1, ch, maj, ch_eq, maj_eq, BitVec.add_assoc]
       simp only [BitVec.add_assoc, BitVec.add_comm, add_left_comm']
       done)

theorem ofNat_four_succ (t : Nat) (ht : t < 64) :
    BitVec.ofNat 64 (4 * t) + 4#64 = BitVec.ofNat 64 (4 * (t + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ofNat_four_ne (t : Nat) (ht : t + 1 < 64) :
    ¬ (BitVec.ofNat 64 (4 * t) + 4#64 = 256#64) := by
  intro h; have := congrArg BitVec.toNat h; simp at this; omega

/-- The round loop from round \`t\` with \`n\` rounds left runs to the loop exit. -/
theorem round_loop (kw ww : Nat → Word) (n : Nat) : ∀ (s : S) (st : State) (t : Nat),
    0 < n → t + n = 64 → s.pc = 0x8cf4#64 → Regs s st → s.r 13 = BitVec.ofNat 64 (4 * t) →
    (∀ j, j < 64 → read32 s.mem (s.r 3 + BitVec.ofNat 64 (4 * j)) = kw j) →
    (∀ j, j < 64 → read32 s.mem (s.r 21 + BitVec.ofNat 64 (4 * j)) = ww j) →
    Runs (34 * n) s (fun u => u.pc = 0x8d7c#64 ∧
      Regs u ((List.range' t n).foldl (fun st j => rnd (kw j) (ww j) st) st) ∧
      u.r 5 = u.r 4 ∧ u.r 2 = u.r 7 ∧ u.r 13 = 256#64 ∧ u.sp = s.sp ∧ u.mem = s.mem ∧ ∀ j, j ∉ roundClob → u.r j = s.r j) := by
  induction n with
  | zero => intro s st t h; omega
  | succ k ih =>
    intro s st t _ htn hpc hr h13 hk hw
    have hb := round_body s st (BitVec.ofNat 64 (4 * t)) (kw t) (ww t) hpc hr h13
      (hk t (by omega)) (hw t (by omega))
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h63 : t = 63 := by omega
      subst h63
      refine Runs.mono hb ?_
      rintro u ⟨hpc', hr', h5, h2, h13', hsp, hm, hfr⟩
      refine ⟨by simpa using hpc', by simpa using hr', h5, h2, by simpa using h13', hsp, hm, hfr⟩
    · have hne := ofNat_four_ne t (by omega)
      have hsucc := ofNat_four_succ t (by omega)
      have e : 34 * (k + 1) = 34 + 34 * k := by omega
      rw [e]
      refine Runs.seq hb ?_
      rintro u ⟨hpc', hr', -, -, h13', hsp, hm, hfr⟩
      rw [if_neg hne] at hpc'
      have h3 : u.r 3 = s.r 3 := hfr 3 (by decide)
      have h21 : u.r 21 = s.r 21 := hfr 21 (by decide)
      have hk' : ∀ j, j < 64 → read32 u.mem (u.r 3 + BitVec.ofNat 64 (4 * j)) = kw j := by
        intro j hj; rw [hm, h3]; exact hk j hj
      have hw' : ∀ j, j < 64 → read32 u.mem (u.r 21 + BitVec.ofNat 64 (4 * j)) = ww j := by
        intro j hj; rw [hm, h21]; exact hw j hj
      have := ih u (rnd (kw t) (ww t) st) (t + 1) hkpos (by omega) hpc' hr'
        (by rw [h13', hsucc]) hk' hw'
      refine Runs.mono this ?_
      rintro v ⟨hpc'', hr'', h5, h2, h13'', hsp', hm', hfr'⟩
      refine ⟨hpc'', ?_, h5, h2, h13'', by rw [hsp', hsp], by rw [hm', hm], ?_⟩
      · rw [List.range'_succ, List.foldl_cons]; exact hr''
      · intro j hj; rw [hfr' j hj, hfr j hj]

end RpqBinary
