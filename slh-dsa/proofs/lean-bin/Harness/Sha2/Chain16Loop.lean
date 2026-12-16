/-
The inner loop of `chain_blocks_portable::<16>` (`0x2189d4`): counters `t … e - 1` on one block
held in registers and the 0x1c0 block buffer, ending at `0x218bd0`.
-/
import Harness.Sha2.Chain16Step
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

/-- The registers holding the 16-byte value `q` (bytes 22..38) between iterations. -/
def QRegs (s : State) (p38 p39 : BitVec 8) : List (BitVec 8) → Prop
  | [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15] =>
    (∃ h16 : BitVec 16, s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ q1 ++ q0)) ∧
    s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (q5 ++ q4 ++ q3 ++ q2) ∧
    s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (q9 ++ q8 ++ q7 ++ q6) ∧
    s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (q13 ++ q12 ++ q11 ++ q10) ∧
    s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (p39 ++ p38 ++ q15 ++ q14)
  | _ => False

theorem len16 {α : Type} (l : List α) (h : l.length = 16) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩

theorem len8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

theorem d8_keep {a b : State} (h : calleeSavedVRegs b = calleeSavedVRegs a) :
    BitVec.truncate 64 (b.readVReg128 8#5) = BitVec.truncate 64 (a.readVReg128 8#5) := by
  have := congrArg Prod.fst h
  simpa [calleeSavedVRegs, VRegFile.calleeSaved, State.readVReg128] using this

theorem ofNat_succ32 (t : Nat) : BitVec.ofNat 32 t + 1#32 = BitVec.ofNat 32 (t + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

theorem qregs_of (s : State) (p38 p39 : BitVec 8) (Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7 : BitVec 32)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (Y0.extractLsb' 0 8 ++ Y0.extractLsb' 8 8 ++
        Y0.extractLsb' 16 8 ++ Y0.extractLsb' 24 8))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (Y1.extractLsb' 16 8 ++ Y1.extractLsb' 24 8 ++
        Y0.extractLsb' 0 8 ++ Y0.extractLsb' 8 8))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (Y2.extractLsb' 16 8 ++ Y2.extractLsb' 24 8 ++
        Y1.extractLsb' 0 8 ++ Y1.extractLsb' 8 8))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (Y3.extractLsb' 16 8 ++ Y3.extractLsb' 24 8 ++
        Y2.extractLsb' 0 8 ++ Y2.extractLsb' 8 8))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (p39 ++ p38 ++ Y3.extractLsb' 0 8 ++
        Y3.extractLsb' 8 8)) :
    QRegs s p38 p39 (trunc16 [Y0, Y1, Y2, Y3, Y4, Y5, Y6, Y7]) := by
  rw [trunc16, digest8]
  simp only [List.take_succ_cons, List.take_zero]
  exact ⟨⟨_, hx28⟩, hx26, hx29, hx25, hx6⟩

theorem bw_blk (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (t : Nat) (ht : t < 2 ^ 32)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : BitVec 8) :
    Spec.SHA256.blockWords (blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] t
      [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15]) =
      [b0 ++ b1 ++ b2 ++ b3, b4 ++ b5 ++ b6 ++ b7, b8 ++ b9 ++ b10 ++ b11, b12 ++ b13 ++ b14 ++ b15,
        b16 ++ b17 ++ (BitVec.ofNat 32 t).extractLsb' 24 8 ++ (BitVec.ofNat 32 t).extractLsb' 16 8,
        (BitVec.ofNat 32 t).extractLsb' 8 8 ++ (BitVec.ofNat 32 t).extractLsb' 0 8 ++ q0 ++ q1,
        q2 ++ q3 ++ q4 ++ q5, q6 ++ q7 ++ q8 ++ q9, q10 ++ q11 ++ q12 ++ q13, q14 ++ q15 ++ b38 ++ b39,
        b40 ++ b41 ++ b42 ++ b43, b44 ++ b45 ++ b46 ++ b47, b48 ++ b49 ++ b50 ++ b51,
        b52 ++ b53 ++ b54 ++ b55, b56 ++ b57 ++ b58 ++ b59, b60 ++ b61 ++ b62 ++ b63] := by
  have h4 : Spec.toByte t 4 = [(BitVec.ofNat 32 t).extractLsb' 24 8, (BitVec.ofNat 32 t).extractLsb' 16 8,
      (BitVec.ofNat 32 t).extractLsb' 8 8, (BitVec.ofNat 32 t).extractLsb' 0 8] := by
    have := toByte4 (BitVec.ofNat 32 t)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht] at this
  rw [blkOf, h4]
  rfl

section loop
variable (hms : MemsetOk) (hmc : MemcpyOk) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) (P : List (BitVec 8))
  (W0 W1 W2 W3 W10 W11 W12 W13 W14 W15 : BitVec 32) (p16 p17 p38 p39 : BitVec 8)
  (hBW : ∀ (t : Nat) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : BitVec 8), t < 2 ^ 32 →
    Spec.SHA256.blockWords (blkOf P t [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15]) =
      [W0, W1, W2, W3,
        p16 ++ p17 ++ (BitVec.ofNat 32 t).extractLsb' 24 8 ++ (BitVec.ofNat 32 t).extractLsb' 16 8,
        (BitVec.ofNat 32 t).extractLsb' 8 8 ++ (BitVec.ofNat 32 t).extractLsb' 0 8 ++ q0 ++ q1,
        q2 ++ q3 ++ q4 ++ q5, q6 ++ q7 ++ q8 ++ q9, q10 ++ q11 ++ q12 ++ q13, q14 ++ q15 ++ p38 ++ p39,
        W10, W11, W12, W13, W14, W15])
  (e : Nat) (he : e < 2 ^ 32)
include hms hmc hBW he

set_option maxHeartbeats 16000000 in
theorem iloop : ∀ (r t : Nat) (q : List (BitVec 8)) (s : State) (j90 j98 : BitVec 64)
    (j2c8 j2cc : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    t + r + 1 = e → q.length = 16 →
    s.pc = 0x2189d4#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 24#5) = s.sp + 0x1c0#64 →
    s.readReg64 (.gpr 20#5) = s.sp + 0xc0#64 →
    s.readReg64 (.gpr 23#5) = 0x200708#64 →
    s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (BitVec.ofNat 32 t) →
    QRegs s p38 p39 q →
    BitVec.truncate 64 (s.readVReg128 8#5) = W15 ++ W14 →
    (∀ (s' : State) (j2cc' : BitVec 32), s'.pc = 0x218bd0#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (BitVec.ofNat 32 e) →
      QRegs s' p38 p39 (G [w0, w1, w2, w3, w4, w5, w6, w7] P q t (r + 1)) →
      s'.readReg64 (.gpr 19#5) =
        BitVec.setWidth 64 (0#16 ++ (BitVec.ofNat 32 (t + r)).extractLsb' 0 8 ++ 0#8) →
      s'.readReg64 (.gpr 21#5) = BitVec.setWidth 64 ((BitVec.ofNat 32 (t + r)).extractLsb' 8 8) →
      KeepRegsV [20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (IMem s.sp W0 W1 W2 W3 W10 W11 W12 W13 p16 p17 w0 w1 w2 w3 w4 w5 w6 w7 (BitVec.ofNat 32 e)
          (W11 ++ W10) (W13 ++ W12)
          ((BitVec.ofNat 32 (t + r)).extractLsb' 16 8 ++ (BitVec.ofNat 32 (t + r)).extractLsb' 24 8 ++
            p17 ++ p16) j2cc' F) post) →
    SepWP Harness.Text.textProg target s
      (IMem s.sp W0 W1 W2 W3 W10 W11 W12 W13 p16 p17 w0 w1 w2 w3 w4 w5 w6 w7 (BitVec.ofNat 32 e)
        j90 j98 j2c8 j2cc F) post := by
  intro r
  induction r with
  | zero =>
    intro t q s j90 j98 j2c8 j2cc F target post hte hq hpc hrun hal hx24 hx20 hx23 hx22 hQ hd8 hk
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, rfl⟩ := len16 q hq
    simp only [QRegs] at hQ
    obtain ⟨⟨h16, hx28⟩, hx26, hx29, hx25, hx6⟩ := hQ
    obtain ⟨Y0, Y1, Y2, Y3, Y4, Y5, Y6, Y7, hY⟩ := len8 (Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7]
      (blkOf P t [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15])) (Kg16.compress_length _ _)
    refine istep hms hmc s W0 W1 W2 W3 W10 W11 W12 W13 W14 W15 p16 p17 p38 p39
      q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 (BitVec.ofNat 32 t) _
      (hBW t q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 (by omega))
      w0 w1 w2 w3 w4 w5 w6 w7 (BitVec.ofNat 32 e) Y0 Y1 Y2 Y3 (by rw [hY]; rfl) h16 j90 j98 j2c8 j2cc
      F target post hpc hrun hal hx24 hx20 hx23 hx22 hx28 hx26 hx29 hx25 hx6 hd8 ?_
    intro s' hpc' hrun' hal' hsp' hx22' hx28' hx26' hx29' hx25' hx6' hx19' hx21' hk'
    have hQ' : QRegs s' p38 p39 (hstep [w0, w1, w2, w3, w4, w5, w6, w7] P t
        [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15]) := by
      rw [hstep, hY]
      exact qregs_of s' p38 p39 Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7 hx28' hx26' hx29' hx25' hx6'
    rw [ofNat_succ32] at hx22' hpc'
    have heq : BitVec.ofNat 32 (t + 1) = BitVec.ofNat 32 e := by rw [← hte]
    rw [if_pos heq] at hpc'
    exact hk s' _ hpc' hrun' hal' hsp' (by rw [hx22', heq]) hQ' hx19' hx21' hk'
  | succ r ih =>
    intro t q s j90 j98 j2c8 j2cc F target post hte hq hpc hrun hal hx24 hx20 hx23 hx22 hQ hd8 hk
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, rfl⟩ := len16 q hq
    simp only [QRegs] at hQ
    obtain ⟨⟨h16, hx28⟩, hx26, hx29, hx25, hx6⟩ := hQ
    obtain ⟨Y0, Y1, Y2, Y3, Y4, Y5, Y6, Y7, hY⟩ := len8 (Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7]
      (blkOf P t [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15])) (Kg16.compress_length _ _)
    refine istep hms hmc s W0 W1 W2 W3 W10 W11 W12 W13 W14 W15 p16 p17 p38 p39
      q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 (BitVec.ofNat 32 t) _
      (hBW t q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 (by omega))
      w0 w1 w2 w3 w4 w5 w6 w7 (BitVec.ofNat 32 e) Y0 Y1 Y2 Y3 (by rw [hY]; rfl) h16 j90 j98 j2c8 j2cc
      F target post hpc hrun hal hx24 hx20 hx23 hx22 hx28 hx26 hx29 hx25 hx6 hd8 ?_
    intro s' hpc' hrun' hal' hsp' hx22' hx28' hx26' hx29' hx25' hx6' hx19' hx21' hk'
    have hQ' : QRegs s' p38 p39 (hstep [w0, w1, w2, w3, w4, w5, w6, w7] P t
        [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15]) := by
      rw [hstep, hY]
      exact qregs_of s' p38 p39 Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7 hx28' hx26' hx29' hx25' hx6'
    rw [ofNat_succ32] at hx22' hpc'
    have hne : BitVec.ofNat 32 (t + 1) ≠ BitVec.ofNat 32 e := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt he] at this
      omega
    rw [if_neg hne] at hpc'
    rw [← hsp']
    refine ih (t + 1) _ s' (W11 ++ W10) (W13 ++ W12) _ _ F target post (by omega) (hstep_length _ _ _ _)
      hpc' hrun' hal' (by rw [hk'.1 24#5 (by simp), hx24, hsp']) (by rw [hk'.1 20#5 (by simp), hx20, hsp'])
      (by rw [hk'.1 23#5 (by simp), hx23]) hx22' hQ' (by rw [d8_keep hk'.2.2, hd8]) ?_
    intro s'' j2cc' hpc'' hrun'' hal'' hsp'' hx22'' hQ'' hx19'' hx21'' hk''
    have ha : t + 1 + r = t + (r + 1) := by omega
    rw [ha] at hx19'' hx21''
    rw [hsp', ha]
    exact hk s'' j2cc' hpc'' hrun'' hal'' (hsp''.trans hsp') hx22''
      (by rw [G_succ]; exact hQ'') hx19'' hx21'' (hk'.trans hk'')

end loop

end Harness.Sha2.Chain16
