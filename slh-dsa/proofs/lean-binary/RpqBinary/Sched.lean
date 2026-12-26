import RpqBinary.SchedExit
/-!
# The whole \`sha256::schedule\` call

Entry (112 steps), the 48-iteration expansion loop (17 steps each) and the copy
and return (20 steps), composed: from the call at 0x8e34 the function returns
to x30 with W[0..64) stored at the caller's \`x8 = sp\`, \`sp\` and the
registers it saves restored, and memory changed only in the 0x220 bytes below
and above the caller's \`sp\` that it owns.
-/
set_option linter.unusedSimpArgs false
namespace RpqBinary
open Spec Spec.SHA256

theorem append_congr {a b : Nat} {x x' : BitVec a} {y y' : BitVec b} (h1 : x = x') (h2 : y = y') :
    x ++ y = x' ++ y' := by rw [h1, h2]

theorem read64_congr_out (m m' : Mem) (F c : W64) (len : Nat)
    (h : ∀ x, len ≤ (x - F).toNat → m x = m' x) (hc : len ≤ c.toNat) (hc' : c.toNat + 8 < 2 ^ 64) :
    read64 m (F + c) = read64 m' (F + c) := by
  simp only [read64, read32]
  repeat' (first | (apply h; bv_omega) | (apply append_congr))

def schedFullClob : List Nat := [9, 10, 11, 12, 13, 14, 15, 16, 17]

theorem sched_full (s : S) (SP B D off len : W64) (rw : Nat → W32) (W : Nat → Word)
    (hpc : s.pc = 0x8e34#64) (hsp : s.sp = SP) (hal : SP.toNat % 16 = 0)
    (hlo : 0x120 ≤ SP.toNat) (hhi : SP.toNat + 0x100 < 2 ^ 64)
    (h0 : s.r 0 = D) (h1 : s.r 1 = len) (h2 : s.r 2 = off) (h8 : s.r 8 = SP)
    (hB : D + off = B) (hB' : ∀ c, D + (off + c) = B + c)
    (hlen : off.toNat + 64 ≤ len.toNat)
    (hsep1 : 0x120 ≤ (B - (SP - 0x120#64)).toNat) (hsep2 : (B - (SP - 0x120#64)).toNat ≤ 2 ^ 64 - 64)
    (hw : ∀ j < 16, read32 s.mem (B + BitVec.ofNat 64 (4 * j)) = rw j)
    (hW16 : ∀ j < 16, bswap (rw j) = W j)
    (hrec : ∀ t, 16 ≤ t → t < 64 → W t = ssig1 (W (t - 2)) + W (t - 7) + ssig0 (W (t - 15)) + W (t - 16)) :
    Runs 948 s (fun t => t.pc = s.r 30 ∧ t.sp = SP ∧
      (∀ j < 64, read32 t.mem (SP + BitVec.ofNat 64 (4 * j)) = W j) ∧
      (∀ x, 0x220 ≤ (x - (SP - 0x120#64)).toNat → t.mem x = s.mem x) ∧
      ∀ j, j ∉ schedFullClob → t.r j = s.r j) := by
  generalize hF : SP - 0x120#64 = F at hsep1 hsep2 ⊢
  have hSP : SP = F + 0x120#64 := by rw [← hF]; bv_omega
  subst hSP
  have halF : F.toNat % 16 = 0 := by bv_omega
  have hrF : F.toNat + 0x220 < 2 ^ 64 := by bv_omega
  have e1 := sched_entry s F B D off len rw hpc hsp halF h0 h1 h2 hB hB' hlen hsep1 hsep2 hw
  have e : 948 = 112 + (17 * 48 + 20) := rfl
  rw [e]
  refine Runs.seq e1 ?_
  rintro s1 ⟨hpc1, h91, h101, hsp1, hinv1, hout1, h29s, h30s, h28s, h291, hfr1⟩
  have hinv1' : WInv s1.mem F W 16 := by
    intro j hj; rw [hinv1 j hj]; exact hW16 j hj
  have e2 := sched_loop F W hrec 48 s1 16 (by decide) (by decide) (by decide) hpc1 h91
    (by simpa using h101) hinv1'
  refine Runs.seq e2 ?_
  rintro s2 ⟨hpc2, hinv2, hout2, hsp2, hfr2⟩
  have h82 : s2.r 8 = F + 0x120#64 := by
    rw [hfr2 8 (by decide), hfr1 8 (by decide), h8]
  have e3 := sched_exit s2 F hpc2 (by rw [hsp2, hsp1]) halF h82 hrF
  refine Runs.mono e3 ?_
  rintro s3 ⟨hpc3, hsp3, hcp3, hout3, h293, h303, h283, hfr3⟩
  have r29 : read64 s2.mem (F + 0x100#64) = s.r 29 := by
    rw [read64_congr_out s2.mem s1.mem F 0x100#64 256 hout2 (by decide) (by decide), h29s]
  have r30 : read64 s2.mem (F + 0x108#64) = s.r 30 := by
    rw [read64_congr_out s2.mem s1.mem F 0x108#64 256 hout2 (by decide) (by decide), h30s]
  have r28 : read64 s2.mem (F + 0x110#64) = s.r 28 := by
    rw [read64_congr_out s2.mem s1.mem F 0x110#64 256 hout2 (by decide) (by decide), h28s]
  refine ⟨by rw [hpc3, r30], hsp3, ?_, ?_, ?_⟩
  · intro j hj
    have ej : F + 0x120#64 + BitVec.ofNat 64 (4 * j) = F + BitVec.ofNat 64 (0x120 + 4 * j) := by
      rw [BitVec.add_assoc, show (0x120#64 : W64) = BitVec.ofNat 64 0x120 from rfl, ofNat_add']
    rw [ej, hcp3 j hj]; exact hinv2 j hj
  · intro x hx
    rw [hout3 x (by bv_omega), hout2 x (by unfold Outside; bv_omega), hout1 x (by unfold Outside; bv_omega)]
  · intro j hj
    simp only [schedFullClob, List.mem_cons, List.not_mem_nil, not_or, or_false] at hj
    by_cases h28 : j = 28
    · subst h28; rw [h283, r28]
    by_cases h29 : j = 29
    · subst h29; rw [h293, r29]
    by_cases h30 : j = 30
    · subst h30; rw [h303, r30]
    rw [hfr3 j (by simp [schedExitClob]; omega), hfr2 j (by simp [schedClob]; omega),
      hfr1 j (by simp [schedEntryClob]; omega)]
end RpqBinary
