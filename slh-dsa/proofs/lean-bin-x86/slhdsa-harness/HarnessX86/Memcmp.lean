/-
`bcmp` and `memcmp` of the harness ELF (`memcmp` is a single `jmp bcmp`), proved against the
C11 7.24.4.1 meaning of `memcmp`: the sign of the `int` result is the lexicographic order
of the two byte strings read as `unsigned char` (and it is `0` exactly when they are equal).
-/
import HarnessX86.Code
import Janus.Amd64.Tactic

namespace HarnessX86
open Janus Janus.Amd64 Janus.Amd64.Tactic

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The `n` bytes at `a`, as naturals. -/
def bytesAt (m : Memory) (a n : Nat) : List Nat := (List.range n).map fun i => (m.bytes (a + i)).toNat

/-- Lexicographic comparison of byte strings (as `unsigned char`, C11 7.24.4). -/
def lexCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else lexCmp as bs

/-- An `int` result in `EAX` with the sign of the comparison. -/
def CmpResult (o : Ordering) (r : BitVec 64) : Prop :=
  match o with
  | .lt => (r.setWidth 32).toInt < 0
  | .eq => r.setWidth 32 = 0
  | .gt => 0 < (r.setWidth 32).toInt

/-- The value the code computes for the `k` bytes from offset `i`: `0` when they agree,
otherwise the difference of the first differing bytes as a 32-bit integer. -/
def cmpAt (m : Memory) (a b i : Nat) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => if m.bytes (a + i) = m.bytes (b + i) then cmpAt m a b (i + 1) k
    else (m.bytes (a + i)).setWidth 32 - (m.bytes (b + i)).setWidth 32

def CmpPre (s : State) : Prop :=
  s.mem.readLE (s.regs 4).toNat 8 < 2 ^ 47 ∧ (s.regs 4).toNat + 8 ≤ 2 ^ 48 ∧
  s.mem.accessible (s.regs 4).toNat 8 false = true ∧
  (s.regs 7).toNat + (s.regs 2).toNat ≤ 2 ^ 48 ∧
  s.mem.accessible (s.regs 7).toNat (s.regs 2).toNat false = true ∧
  (s.regs 6).toNat + (s.regs 2).toNat ≤ 2 ^ 48 ∧
  s.mem.accessible (s.regs 6).toNat (s.regs 2).toNat false = true

/-- What `bcmp`/`memcmp` guarantee: `RAX` holds the comparison value (a zero-extended `int`),
memory is unchanged, the return popped the return address, and the callee-saved registers are
preserved. -/
def CmpPost (s s' : State) : Prop :=
  s'.regs 0 = (cmpAt s.mem (s.regs 7).toNat (s.regs 6).toNat 0 (s.regs 2).toNat).setWidth 64 ∧
  s'.mem = s.mem ∧ s'.regs 4 = s.regs 4 + 8 ∧
  ∀ r, r ∈ [3, 5, 12, 13, 14, 15] → s'.regs r = s.regs r

abbrev bcmpHead : Nat := bcmpBase + 0x10

theorem cmpAt_succ (m : Memory) (a b i k : Nat) :
    cmpAt m a b i (k + 1) = if m.bytes (a + i) = m.bytes (b + i) then cmpAt m a b (i + 1) k
      else (m.bytes (a + i)).setWidth 32 - (m.bytes (b + i)).setWidth 32 := rfl

theorem byte_chain (b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 b)) = b := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem byte_chain32 (b : BitVec 8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 b)) = BitVec.setWidth 32 b := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem ofNat_readLE_one (m : Memory) (a : Nat) : BitVec.ofNat 8 (m.readLE a 1) = m.bytes a := by
  rw [Arm64.Memory.readLE_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem sub8_eq_zero (x y : BitVec 8) : x - y = 0 ↔ x = y := by
  constructor
  · intro h; bv_omega
  · intro h; subst h; simp

theorem w32_zext (x : BitVec 32) : (BitVec.setWidth 64 x).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem bcmp_loop (s : State) (hpre : CmpPre s) :
    ∀ k (S : State) (i : Nat), i + k + 1 = (s.regs 2).toNat →
      cmpAt s.mem (s.regs 7).toNat (s.regs 6).toNat 0 (s.regs 2).toNat =
        cmpAt s.mem (s.regs 7).toNat (s.regs 6).toNat i (k + 1) →
      S.rip = BitVec.ofNat 64 bcmpHead → S.regs 1 = BitVec.ofNat 64 i →
      S.regs 2 = s.regs 2 → S.regs 7 = s.regs 7 → S.regs 6 = s.regs 6 → S.regs 4 = s.regs 4 →
      (∀ r, r ∈ [3, 5, 12, 13, 14, 15] → S.regs r = s.regs r) → S.mem = s.mem →
      ReachesRet program (retAddrOf s) S (CmpPost s) := by
  obtain ⟨hr, hsp, hspa, ha, haa, hb, hba⟩ := hpre
  intro k
  induction k with
  | zero =>
    intro S i hn hc hpc h1 h2 h7 h6 h4 hsav hm
    janus64_run
    all_goals (simp only [ofNat_readLE_one, byte_chain, byte_chain32, sub8_eq_zero] at *)
    · refine ⟨?_, rfl, ?_, ?_⟩
      · simp only [setRegF, show (0:Nat) ≠ 8 by decide, show (0:Nat) ≠ 4 by decide,
          show (0:Nat) ≠ 1 by decide, ite_true, ite_false]
        rw [hc, cmpAt_succ]; split <;> first | rfl | (simp [cmpAt]; done) | (exfalso; bv_omega)
      · simp [setRegF]
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [setRegF, hsav]
    · refine ⟨?_, rfl, ?_, ?_⟩
      · simp only [setRegF, show (0:Nat) ≠ 8 by decide, show (0:Nat) ≠ 4 by decide,
          ite_true, ite_false]
        rw [hc, cmpAt_succ]; split <;> first | rfl | (simp [cmpAt]; done) | (exfalso; bv_omega)
      · simp [setRegF]
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [setRegF, hsav]
  | succ k ih =>
    intro S i hn hc hpc h1 h2 h7 h6 h4 hsav hm
    janus64_run until [bcmpHead]
    all_goals (simp only [ofNat_readLE_one, byte_chain, byte_chain32, sub8_eq_zero] at *)
    · refine ih _ (i + 1) (by omega) ?_ rfl (by simp [setRegF]) (by simp [setRegF, h2])
        (by simp [setRegF, h7]) (by simp [setRegF, h6]) (by simp [setRegF, h4]) ?_ rfl
      · rw [hc, cmpAt_succ]; split <;> first | rfl | (simp [cmpAt]; done) | (exfalso; bv_omega)
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [setRegF, hsav]
    · refine ⟨?_, rfl, ?_, ?_⟩
      · simp only [setRegF, show (0:Nat) ≠ 8 by decide, show (0:Nat) ≠ 4 by decide,
          ite_true, ite_false]
        rw [hc, cmpAt_succ]; split <;> first | rfl | (simp [cmpAt]; done) | (exfalso; bv_omega)
      · simp [setRegF]
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [setRegF, hsav]

theorem bcmp_summary : Summary program bcmpBase CmpPre CmpPost := by
  intro s hpc hpre
  have hpre' := hpre
  obtain ⟨hr, hsp, hspa, ha, haa, hb, hba⟩ := hpre'
  janus64_run until [bcmpHead]
  · have hz : (s.regs 2).toNat = 0 := by assumption
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp [setRegF, hz, cmpAt]
    · simp [setRegF]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [setRegF]
  · obtain ⟨k, hk⟩ : ∃ k, (s.regs 2).toNat = 0 + k + 1 := ⟨(s.regs 2).toNat - 1, by omega⟩
    refine bcmp_loop s hpre k _ 0 hk.symm (by rw [hk]; simp) rfl (by simp [setRegF]) (by simp [setRegF])
      (by simp [setRegF]) (by simp [setRegF]) (by simp [setRegF]) ?_ rfl
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [setRegF]

theorem memcmp_summary : Summary program memcmpBase CmpPre CmpPost := by
  intro s hpc hpre
  have hpre' := hpre
  obtain ⟨hr, hsp, hspa, ha, haa, hb, hba⟩ := hpre'
  janus64_run until [bcmpBase]
  exact bcmp_summary _ rfl hpre

/-! ## The computed value has the C11 meaning -/

theorem cmpAt_shift (m : Memory) :
    ∀ k a b i, cmpAt m a b i k = cmpAt m (a + i) (b + i) 0 k := by
  intro k
  induction k with
  | zero => intro a b i; rfl
  | succ k ih =>
    intro a b i
    rw [cmpAt_succ, cmpAt_succ, ih a b (i + 1), ih (a + i) (b + i) (0 + 1)]
    simp only [Nat.add_zero, Nat.zero_add, Nat.add_assoc]

theorem bytesAt_succ (m : Memory) (a k : Nat) :
    bytesAt m a (k + 1) = (m.bytes a).toNat :: bytesAt m (a + 1) k := by
  simp only [bytesAt, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.succ_eq_add_one]
  rw [Nat.add_comm j 1, Nat.add_assoc]

theorem diff_sign (x y : BitVec 8) :
    (x.toNat < y.toNat → (((x.setWidth 32 - y.setWidth 32).setWidth 64).setWidth 32).toInt < 0) ∧
    (y.toNat < x.toNat → 0 < (((x.setWidth 32 - y.setWidth 32).setWidth 64).setWidth 32).toInt) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [w32_zext, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
  constructor
  · intro h
    split <;> omega
  · intro h
    split <;> omega

theorem cmpAt_correct (m : Memory) :
    ∀ k a b, CmpResult (lexCmp (bytesAt m a k) (bytesAt m b k)) ((cmpAt m a b 0 k).setWidth 64) := by
  intro k
  induction k with
  | zero => intro a b; simp [bytesAt, lexCmp, CmpResult, cmpAt]
  | succ k ih =>
    intro a b
    rw [bytesAt_succ, bytesAt_succ, cmpAt_succ]
    simp only [Nat.add_zero, lexCmp]
    by_cases heq : m.bytes a = m.bytes b
    · rw [if_pos heq, heq, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _), cmpAt_shift]
      simp only [Nat.zero_add]; exact ih (a + 1) (b + 1)
    · rw [if_neg heq]
      have hne : (m.bytes a).toNat ≠ (m.bytes b).toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hs := diff_sign (m.bytes a) (m.bytes b)
      by_cases hlt : (m.bytes a).toNat < (m.bytes b).toNat
      · rw [if_pos hlt]; exact hs.1 hlt
      · have hgt : (m.bytes b).toNat < (m.bytes a).toNat := by omega
        rw [if_neg hlt, if_pos hgt]; exact hs.2 hgt

/-- memcmp (and bcmp) correctness in C11 terms: it returns to the caller with an int in
EAX whose sign is the lexicographic order of the two n-byte strings, memory untouched and
the System V callee-saved registers preserved. -/
theorem memcmp_correct : Summary program memcmpBase CmpPre fun s s' =>
    CmpResult (lexCmp (bytesAt s.mem (s.regs 7).toNat (s.regs 2).toNat)
      (bytesAt s.mem (s.regs 6).toNat (s.regs 2).toNat)) (s'.regs 0) ∧
    s'.mem = s.mem ∧ s'.regs 4 = s.regs 4 + 8 ∧
    ∀ r, r ∈ [3, 5, 12, 13, 14, 15] → s'.regs r = s.regs r := by
  intro s hpc hpre
  obtain ⟨k, s', hst, hrip, h0, hm, h4, hsav⟩ := memcmp_summary s hpc hpre
  refine ⟨k, s', hst, hrip, ?_, hm, h4, hsav⟩
  rw [h0]; exact cmpAt_correct _ _ _ _

theorem bcmp_correct : Summary program bcmpBase CmpPre fun s s' =>
    CmpResult (lexCmp (bytesAt s.mem (s.regs 7).toNat (s.regs 2).toNat)
      (bytesAt s.mem (s.regs 6).toNat (s.regs 2).toNat)) (s'.regs 0) ∧
    s'.mem = s.mem ∧ s'.regs 4 = s.regs 4 + 8 ∧
    ∀ r, r ∈ [3, 5, 12, 13, 14, 15] → s'.regs r = s.regs r := by
  intro s hpc hpre
  obtain ⟨k, s', hst, hrip, h0, hm, h4, hsav⟩ := bcmp_summary s hpc hpre
  refine ⟨k, s', hst, hrip, ?_, hm, h4, hsav⟩
  rw [h0]; exact cmpAt_correct _ _ _ _

end HarnessX86
