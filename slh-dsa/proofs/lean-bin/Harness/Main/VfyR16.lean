/-
`slh_verify_with::<Shake, 16>` with the parameter structure read-only (`↦ᵣ`): it lives in the
ELF's read-only segment. Same proofs as `Vfy16*`, with the `P` atoms read-only.
-/
import Harness.Shake.Vfy16Ok

section
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16 Harness.Sponge.Finish
namespace Harness.Shake.Vfy16
arm64_proof_prelude

/-- The parameter structure the verifier reads through `x0`. -/
abbrev PrmR (P : BitVec 64) (n m h d hp a k : Nat) : SepProp :=
  (P ↦₆₄ᵣ BitVec.ofNat 64 n) ∗ ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗
  ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
  ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 hp) ∗ ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 a) ∗
  ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 k)

set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 16000000 in
/-- `0x2329d0` to the length check: save, open the 272-byte frame, read the parameters,
compute `X = (h' + 35)·16`, `k·(a + 1)`, and the signature size, compare with `x3`. -/
theorem vchkR (s : State) (P : BitVec 64) (n m h d hp a k siglen : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (hn : n = 16) (hd : d < 2 ^ 32) (hhp : hp < 2 ^ 20) (ha : a < 2 ^ 8) (hk : k * (a + 1) < 2 ^ 32)
    (hsl : siglen < 2 ^ 64) (hd' : d * ((hp + 35) * 16) < 2 ^ 40)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2329d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State,
      s'.pc = (if siglen = 16 + 16 * (k * (a + 1)) + d * ((hp + 35) * 16) then 0x232a44#64
        else 0x232a20#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 272#64 →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((hp + 35) * 16) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (k * (a + 1)) →
      s'.readReg64 (.gpr 25#5) = 16#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d * ((hp + 35) * 16)) →
      s'.readReg64 (.gpr 0#5) = P → s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s'.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen →
      s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) →
      s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 5#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         PrmR P n m h d hp a k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       PrmR P n m h d hp a k ∗ F) post := by
  have hcode := vfy16_hasCode
  subst hn
  simp only [PrmR]
  wp_sym_steps 20
  have hX := xB16 hp hhp
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)) hk
  have hKA := umaddl_ka k a (by omega) hk
  have hD : (hp + 35) * 16 * d < 2 ^ 64 := by rw [Nat.mul_comm]; omega
  have hMulD : BitVec.ofNat 64 ((hp + 35) * 16) * BitVec.ofNat 64 d =
      BitVec.ofNat 64 (d * ((hp + 35) * 16)) := by
    rw [mulN _ _ hD, Nat.mul_comm]
  have hS : BitVec.ofNat 64 (d * ((hp + 35) * 16)) +
      (16#64 + 16#64 * BitVec.ofNat 64 (k * (a + 1))) =
      BitVec.ofNat 64 (16 + 16 * (k * (a + 1)) + d * ((hp + 35) * 16)) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, mulN 16 _ (by omega),
      addN, addN]
    congr 1; omega
  simp only [z32 a (by omega), z32 k hk32, z32 d hd, z32 hp (by omega), hX, hKA, hMulD, hS]
  rw [beqN siglen _ hsl (by omega)]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, hx3]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]))
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]

set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 16000000 in
/-- `0x232a5c` to the call of `h_msg`: confirm the signature length again, spill the root's
halfwords (two stay in `x28`, `x29`), `x0 = sp + 0x58` the digest `Vec`, `x1 = m`, `R` at
`0x1244662`, `PK.seed` at `0x1244642`, `PK.root` at `0x1244652`, and `with_context`'s buffer. -/
theorem vargsR (s : State) (P wcp : BitVec 64) (m wcl ka dX : Nat)
    (hka : ka < 2 ^ 32) (hdX : dX < 2 ^ 40)
    (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)
    (u0 u1 u2 u3 : BitVec 32) (v0 v1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232a5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ka)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16 + 16 * ka + dX))
    (hx25 : s.readReg64 (.gpr 25#5) = 16#64)
    (hx27 : s.readReg64 (.gpr 27#5) = P)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 dX)
    (hnext : ∀ s1 : State, s1.pc = 0x22b2dc#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x232ac8#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 88#64 → s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m →
      s1.readReg64 (.gpr 2#5) = 0x1244662#64 → s1.readReg64 (.gpr 3#5) = 0x1244642#64 →
      s1.readReg64 (.gpr 4#5) = 0x1244652#64 → s1.readReg64 (.gpr 5#5) = wcp →
      s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 wcl →
      s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (16 * ka) →
      s1.readReg64 (.gpr 25#5) = 0x1244642#64 →
      s1.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 h5 →
      s1.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 h4 → KeepRegsV KA s s1 →
      SepWP Harness.Text.textProg target s1
        (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗ Root16 h0 h1 h2 h3 h4 h5 h6 h7 ∗
         ((s.sp + 72#64) ↦₆₄ wcp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 wcl) ∗
         ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 h2) ∗ ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 h3) ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 h0) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 h1) ∗
         ((s.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 h6) ∗ ((s.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 h7) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗ Root16 h0 h1 h2 h3 h4 h5 h6 h7 ∗
       ((s.sp + 72#64) ↦₆₄ wcp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 wcl) ∗
       ((s.sp + 32#64) ↦₃₂ u0) ∗ ((s.sp + 36#64) ↦₃₂ u1) ∗ ((s.sp + 40#64) ↦₆₄ v0) ∗
       ((s.sp + 48#64) ↦₆₄ v1) ∗ ((s.sp + 56#64) ↦₃₂ u2) ∗ ((s.sp + 60#64) ↦₃₂ u3) ∗ F) post := by
  have hcode := vfy16_hasCode
  simp only [Root16]
  wp_sym_steps 5
  have hfs : BitVec.ofNat 64 ka * 16#64 = BitVec.ofNat 64 (16 * ka) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, mulN _ _ (by omega), Nat.mul_comm]
  have hsum : BitVec.ofNat 64 (16 * ka) + 16#64 + BitVec.ofNat 64 dX =
      BitVec.ofNat 64 (16 + 16 * ka + dX) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addN, addN]
    congr 1; omega
  simp only [hfs, hsum, bne_self_eq_false, Bool.false_eq_true, ite_false]
  wp_sym_steps 22
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [Root16, wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KA, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy16
end

section
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs
namespace Harness.Shake.Vfy16
arm64_proof_prelude

set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 16000000 in
/-- `0x232ac8`: `md = ⌈ka/8⌉`, `tb = ⌈(h - h')/8⌉`, the check `md + tb ≤ m`, and the first
digest loop's setup. -/
theorem vdigAR (s : State) (P dp : BitVec 64) (m h hp a k siglen : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (htb : 0 < (h - hp + 7) / 8) (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232ac8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = P) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State, s'.pc = 0x232b0c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 siglen →
      s'.readReg64 (.gpr 5#5) = dp →
      s'.readReg64 (.gpr 6#5) = BitVec.ofNat 64 ((a * k + 7) / 8) →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((a * k + 7) / 8 + (h - hp + 7) / 8) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      s'.readReg64 (.gpr 13#5) = dp + BitVec.ofNat 64 ((a * k + 7) / 8 + 0) →
      KeepRegsV KA2 s s' →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post := by
  have hcode := vfy16_hasCode
  wp_sym_steps 12
  have hAK : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 (a * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk]
  have hD : BitVec.zeroExtend 64 (BitVec.ofNat 32 h - BitVec.truncate 32 (BitVec.ofNat 64 hp)) =
      BitVec.ofNat 64 (h - hp) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 32)]; omega
  have hTB : BitVec.ofNat 64 (h - hp + 7) >>> 3 = BitVec.ofNat 64 ((h - hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hAK, hD, hTB, cinc_div8 (a * k) (by omega), addN]
  rw [show (h - hp + 7) / 8 + (a * k + 7) / 8 = (a * k + 7) / 8 + (h - hp + 7) / 8 by omega]
  rw [ult_false m ((a * k + 7) / 8 + (h - hp + 7) / 8) hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx24]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KA2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Vfy16
end

section
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc
namespace Harness.Shake.Vfy16
arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x232ac8` to `0x232bcc`. -/
theorem vmidR (hf : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (s : State) (P dp w0 w1 u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (dg sigF seed : List (BitVec 8)) (m h hp a k fs sl off1 : Nat)
    (hdl : dg.length = m) (hsigF : sigF.length = fs) (hfs : 16 * (k * (a + 1)) ≤ fs)
    (hseed : seed.length = 16)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp32 : hp ≤ 32) (hsl : fs + 16 ≤ sl) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : fs < 2 ^ 32) (hheap : off1 + 20 * k + 20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232ac8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = P) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 sl)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x1244642#64)
    (hnext : ∀ s' : State, s'.pc = 0x232bcc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 24#5) =
        BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg) →
      s'.readReg64 (.gpr 27#5) =
        BitVec.ofNat 64 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg) →
      s'.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (sl - (fs + 16)) →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 23#5) →
      s'.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 26#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ offx : Nat, off1 ≤ offx → offx ≤ 0x1000000 → offx ≤ off1 + 24 * k + 48 →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗
         ((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
         ForsTyp ∗
         At (s.sp + 112#64) 0#32
           (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
           (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
         (s.sp ↦₆₄ (s.sp + 112#64)) ∗
         ((s.sp + 144#64) ↦ₛ Sponge.finishRef
           (Fpk16.rootsSt seed 0#32
             (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
             (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
             (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).1
           (Fpk16.rootsSt seed 0#32
             (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
             (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
             (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).2 16) ∗
         (0x1244672#64 ↦ₛ sigF) ∗ (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off1) (offx - off1) ∗ HeapAt offx ∗
         stackFrameAt s.sp 1968 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗
       ((s.sp + 16#64) ↦₆₄ w0) ∗ ((s.sp + 24#64) ↦₆₄ w1) ∗ ForsTyp ∗
       ((s.sp + 112#64) ↦₆₄ u0) ∗ ((s.sp + 120#64) ↦₆₄ u1) ∗ ((s.sp + 128#64) ↦₃₂ u2) ∗
       ((s.sp + 132#64) ↦₃₂ u3) ∗ ((s.sp + 136#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗
       memRegion (s.sp + 144#64) 16 ∗ (0x1244672#64 ↦ₛ sigF) ∗ (0x1244642#64 ↦ₛ seed) ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off1 ∗ stackFrameAt s.sp 1968 ∗ F) post := by
  have hhd0 : 0 < h - hp := by omega
  -- block A
  refine vdigAR s P dp m h hp a k sl hhp hh hak (by omega) (by omega) htb (by omega) (by omega) _ target post
    hpc hrun hal hx27 hx22 hx21 hx19 hx24 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 g2 g5 g6 g8 g9 g10 g11 g12 g13 hk1
  -- loop 1
  wp_reframe [dp ↦ₛ dg]
  try simp only [sepConj_assoc]
  refine loop1 dp dg ((a * k + 7) / 8) ((h - hp + 7) / 8) 0 s1 _ target post
    htb (by omega) (by omega) hpc1 hrun1 hal1 g13 g12 (by rw [g9]; simp) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 h9 hk2
  simp only [Nat.zero_add] at h9
  -- block B
  rw [← hsp1, ← hsp2]
  wp_reframe [(s2.sp + 24#64) ↦₆₄ w1]
  try simp only [sepConj_assoc]
  refine vdigB s2 dp w1 m ((a * k + 7) / 8 + (h - hp + 7) / 8) hp
    (by omega) hlb (by omega) (by omega) (by omega) _ target post
    hpc2 hrun2 hal2 (by rw [keep_of hk2 19#5 (by decide), keep_of hk1 19#5 (by decide), hx19])
    (by rw [keep_of hk2 10#5 (by decide), g10]) (by rw [keep_of hk2 11#5 (by decide), g11])
    (by rw [keep_of hk2 5#5 (by decide), g5]) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 h10 h11 h12 hk3
  -- loop 2
  wp_reframe [dp ↦ₛ dg]
  try simp only [sepConj_assoc]
  refine loop2 dp dg ((a * k + 7) / 8 + (h - hp + 7) / 8) ((hp + 7) / 8) 0 s3 _
    target post hlb (by omega) (by omega) hpc3 hrun3 hal3 h10 h12 (by rw [h11]; simp) ?_
  intro s4 hpc4 hrun4 hal4 hsp4 h11' hk4
  simp only [Nat.zero_add] at h11'
  -- block C
  have r2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl := by
    rw [keep_of hk4 2#5 (by decide), keep_of hk3 2#5 (by decide), keep_of hk2 2#5 (by decide), g2]
  have r8 : s4.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) := by
    rw [keep_of hk4 8#5 (by decide), keep_of hk3 8#5 (by decide), keep_of hk2 8#5 (by decide), g8]
  have r9 : s4.readReg64 (.gpr 9#5) =
      BitVec.ofNat 64 (Spec.toInt ((dg.drop ((a * k + 7) / 8)).take ((h - hp + 7) / 8)) % 2 ^ 64) := by
    rw [keep_of hk4 9#5 (by decide), keep_of hk3 9#5 (by decide), h9]
  have r19 : s4.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp := by
    rw [keep_of hk4 19#5 (by decide), keep_of hk3 19#5 (by decide), keep_of hk2 19#5 (by decide),
      keep_of hk1 19#5 (by decide), hx19]
  have r21 : s4.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k := by
    rw [keep_of hk4 21#5 (by decide), keep_of hk3 21#5 (by decide), keep_of hk2 21#5 (by decide),
      keep_of hk1 21#5 (by decide), hx21]
  have r22 : s4.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a := by
    rw [keep_of hk4 22#5 (by decide), keep_of hk3 22#5 (by decide), keep_of hk2 22#5 (by decide),
      keep_of hk1 22#5 (by decide), hx22]
  have r23 : s4.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs := by
    rw [keep_of hk4 23#5 (by decide), keep_of hk3 23#5 (by decide), keep_of hk2 23#5 (by decide),
      keep_of hk1 23#5 (by decide), hx23]
  have r25 : s4.readReg64 (.gpr 25#5) = 0x1244642#64 := by
    rw [keep_of hk4 25#5 (by decide), keep_of hk3 25#5 (by decide), keep_of hk2 25#5 (by decide),
      keep_of hk1 25#5 (by decide), hx25]
  have s28 : s2.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) := by
    rw [keep_of hk2 28#5 (by decide), keep_of hk1 28#5 (by decide)]
  have s429 : s4.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) := by
    rw [keep_of hk4 29#5 (by decide), keep_of hk3 29#5 (by decide), keep_of hk2 29#5 (by decide),
      keep_of hk1 29#5 (by decide)]
  have hsp42 : s4.sp = s.sp := by rw [hsp4, hsp3, hsp2, hsp1]
  rw [s28, ← hsp3, ← hsp4]
  wp_reframe [(s4.sp + 16#64) ↦₆₄ w0, ForsTyp, (s4.sp + 112#64) ↦₆₄ u0, (s4.sp + 120#64) ↦₆₄ u1,
    (s4.sp + 128#64) ↦₃₂ u2, (s4.sp + 132#64) ↦₃₂ u3, (s4.sp + 136#64) ↦₃₂ u4, s4.sp ↦₆₄ u5]
  try simp only [sepConj_assoc]
  refine vdigC s4 w0 u0 u1 u5 u2 u3 u4
    (Spec.toInt ((dg.drop ((a * k + 7) / 8)).take ((h - hp + 7) / 8)) % 2 ^ 64)
    (Spec.toInt ((dg.drop ((a * k + 7) / 8 + (h - hp + 7) / 8)).take ((hp + 7) / 8)) % 2 ^ 64)
    (h - hp) hp fs sl a k (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hhd0 hhd hp32
    (by omega) hsl hsl64 (by omega) (by omega) _ target post hpc4 hrun4 hal4
    r2 r8 r9 h11' r19 r21 r22 r23 r25 ?_
  intro s5 hpc5 hrun5 hal5 hsp5 hlr5 e0 e1 e2 e3 e4 e7 e24 e27 e28 e29 hk5
  rw [s429]
  -- the call
  have hmd : (a * k + 7) / 8 ≤ dg.length := by omega
  have htl : (dg.take ((a * k + 7) / 8)).length = (a * k + 7) / 8 := by simp [List.length_take]; omega
  rw [pointsToBytes_partition dp dg ((a * k + 7) / 8) hmd, ← hsp5]
  refine sepWP_of_pre_eq ?eqc (call_fpk16 hf s5 (s5.sp + 144#64) dp 0x1244672#64
    0x1244642#64 (s5.sp + 112#64) (dg.take ((a * k + 7) / 8)) sigF seed 0#32
    (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
    (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 a k off1
    ha0 ha hk0 hk hheap (by rw [htl]; omega) (by rw [htl]; omega) hKa (by rw [hsigF]; exact hfs)
    (by rw [hsigF]; exact hfs32) hseed
    (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s5.sp + 96#64) ↦₆₄ dp) ∗
      ((s5.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      ((dp + BitVec.ofNat 64 ((a * k + 7) / 8)) ↦ₛ dg.drop ((a * k + 7) / 8)) ∗
      ((s5.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((s5.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
      ForsTyp ∗ F) 0x232bcc#64 target post hpc5 hrun5 hal5 hlr5
    (by rw [e0, hsp5]) e1 e2 e3 (by rw [e4, hsigF])
    (by rw [keep_of hk5 5#5 (by decide), keep_of hk4 5#5 (by decide),
      keep_of hk3 5#5 (by decide), keep_of hk2 5#5 (by decide), g5])
    (by rw [keep_of hk5 6#5 (by decide), keep_of hk4 6#5 (by decide),
      keep_of hk3 6#5 (by decide), keep_of hk2 6#5 (by decide), g6, htl])
    e7 ?_)
  case eqc =>
    simp only [At, Tables, Thash16.Tables2, ForsTyp, sepConj_assoc]
    ac_rfl
  intro sf hpcf hrunf half hspf hcs offx q1 q2 q3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  have hs5 : s5.sp = s.sp := by rw [hsp5, hsp42]
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half (by rw [hspf, hs5])
    (by rw [c24, e24]) (by rw [c27, e27]) (by rw [c28, e28])
    (by rw [cfp, show Reg.fp = Reg.gpr 29#5 from rfl, e29])
    (by rw [c19, keep_of hk5 19#5 (by decide), keep_of hk4 19#5 (by decide), keep_of hk3 19#5 (by decide),
      keep_of hk2 19#5 (by decide), keep_of hk1 19#5 (by decide)])
    (by rw [c20, keep_of hk5 20#5 (by decide), keep_of hk4 20#5 (by decide), keep_of hk3 20#5 (by decide),
      keep_of hk2 20#5 (by decide), keep_of hk1 20#5 (by decide)])
    (by rw [c23, keep_of hk5 23#5 (by decide), keep_of hk4 23#5 (by decide), keep_of hk3 23#5 (by decide),
      keep_of hk2 23#5 (by decide), keep_of hk1 23#5 (by decide)])
    (by rw [c26, keep_of hk5 26#5 (by decide), keep_of hk4 26#5 (by decide), keep_of hk3 26#5 (by decide),
      keep_of hk2 26#5 (by decide), keep_of hk1 26#5 (by decide)])
    (by rw [cv, hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2, hk1.2.2]) offx q1 q2 q3)
  rw [hs5, pointsToBytes_partition dp dg ((a * k + 7) / 8) hmd]
  simp only [At, Tables, Thash16.Tables2, ForsTyp, sepConj_assoc]
  ac_rfl

end Harness.Shake.Vfy16
end

section
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc
namespace Harness.Shake.Vfy16
arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x232ac8` to the return. -/
theorem vtailR (hf : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (P dp w0 w1 u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 : BitVec 64)
    (dg sigF seed htsig : List (BitVec 8))
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (m h hp a k fs sl d off1 : Nat)
    (hdl : dg.length = m) (hsigF : sigF.length = fs) (hfs : 16 * (k * (a + 1)) ≤ fs)
    (hseed : seed.length = 16)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp0 : 0 < hp) (hp32 : hp ≤ 32) (hsl : fs + 16 ≤ sl) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : fs < 2 ^ 32)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * (560 + 16 * hp) ≤ sl - (fs + 16))
    (hsig : d * (560 + 16 * hp) ≤ htsig.length)
    (hheap : off1 + 24 * k + 48 + 1200 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232ac8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = P) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 sl)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x1244642#64)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 (c9 ++ c8))
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (c11 ++ c10))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) =
        (if foldF seed sigF htsig dg h hp a k d =
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off1 ≤ off' → off' ≤ off1 + 24 * k + 48 + 1200 * d →
      post s' (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 112#64).extractLsb' 32 32) ∗
        ((s.sp + 144#64) ↦ₛ foldF seed sigF htsig dg h hp a k d) ∗
        memRegion (s.sp + 160#64) 16 ∗ Ht16.Used off1 off' ∗
        Ht16.Inv s.sp (0x1244672#64 + BitVec.ofNat 64 fs) seed htsig ∗
        stackFrameAt (s.sp - BitVec.ofNat 64 1936) 32 ∗
        Halves s.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗
        (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗ ForsTyp ∗
         At (s.sp + 112#64) 0#32
           (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
           (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
         (0x1244672#64 ↦ₛ sigF) ∗ F))) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗
       ((s.sp + 16#64) ↦₆₄ w0) ∗ ((s.sp + 24#64) ↦₆₄ w1) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
       ((s.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
       ((s.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
       ForsTyp ∗ TreeTyp ∗
       ((s.sp + 112#64) ↦₆₄ u0) ∗ ((s.sp + 120#64) ↦₆₄ u1) ∗ ((s.sp + 128#64) ↦₃₂ u2) ∗
       ((s.sp + 132#64) ↦₃₂ u3) ∗ ((s.sp + 136#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗
       memRegion (s.sp + 144#64) 16 ∗ memRegion (s.sp + 160#64) 16 ∗
       (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
       (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off1 ∗
       stackFrameAt s.sp 1968 ∗ F) post := by
  refine sepWP_of_pre_eq ?_ (vmidR hf s P dp w0 w1 u0 u1 u5 u2 u3 u4 dg sigF seed m h hp a k fs sl
    off1 hdl hsigF hfs hseed hhp hh hak ha0 ha hk0 hk htb hlb hm hm32 hhd hp32 hsl hsl64 hKa hfs32
    (by omega)
    (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
      ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
      ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
      ((s.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
      ((s.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
      ((s.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
      TreeTyp ∗ memRegion (s.sp + 160#64) 16 ∗ ((0x1244672#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗ F)
    r30 post hpc hrun hal hx27 hx22 hx21 hx19 hx23 hx24 hx25 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 g24 g27 g28 g29 g19 g20 g23 g26 gv offx q1 q2 q3
  have ht : treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hhd)
  have hl : leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hp32)
  have hsplit : stackFrameAt s.sp 1968 =
      (stackFrameAt s.sp 1936 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1936) 32) :=
    stackFrameAt_split s.sp 1936 32
  rw [hsplit, ← hsp1]
  refine sepWP_of_pre_eq ?_ (vfin hx s1 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    (s1.sp + 112#64) seed htsig (nodeF seed sigF dg h hp a k) hseed (Xpk16.finishRef_length _ _ _)
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 d (560 + 16 * hp) (sl - (fs + 16)) hp
    (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)
    (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)
    fs off1 offx hd0 hd hXd (by omega) hsig rfl hp0 hp32 ht hl q1 (by omega)
    (stackFrameAt (s1.sp - BitVec.ofNat 64 1936) 32 ∗
      ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s1.sp + 96#64) ↦₆₄ dp) ∗
      ((s1.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗ ForsTyp ∗
      At (s1.sp + 112#64) 0#32
        (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
        (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
      (0x1244672#64 ↦ₛ sigF) ∗ F)
    post hpc1 hrun1 hal1 (by rw [g19, hx19]) (by rw [g20, hx20]) (by rw [g23, hx23]) g24
    (by rw [g26, hx26]) g27 g28 g29 ?_)
  · rw [hx29, hx28]
    simp only [Ht16.Used, Ht16.Inv, Halves, nodeF, sepConj_assoc]
    ac_rfl
  intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv off' o1 o2
  rw [hsp1] at hsp' ⊢
  refine cast (congrArg (post s') ?_) (hnext s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26
    e27 e28 e29 (hv.trans gv) off' (Nat.le_trans q1 o1) (by omega))
  simp only [foldF, nodeF, sepConj_assoc]
  ac_rfl

end Harness.Shake.Vfy16
end

section
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc
namespace Harness.Shake.Vfy16
arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x232a44` to the return. -/
theorem vmainR (hwc : subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec)
    (hhm : subroutine_ok Harness.Text.textProg 0x22b2dc#64 HMsg16.hMsg16Spec)
    (hf : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (P msgp ctxp w0 w1 u0 u1 u5 v0 v1 : BitVec 64)
    (u2 u3 u4 z0 z1 z2 z3 : BitVec 32)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 : BitVec 64)
    (msg ctx r seed sigF htsig : List (BitVec 8))
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (m h hp a k ka sl d off0 : Nat)
    (hr : r.length = 16) (hseed : seed.length = 16)
    (hctx : ctx.length < 256) (hmsg : msg.length < 2 ^ 24)
    (hsigF : sigF.length = 16 * ka) (hka_eq : ka = k * (a + 1)) (hka32 : ka < 2 ^ 32)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm0 : 0 < m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (hsl : sl = 16 + 16 * ka + d * (560 + 16 * hp)) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : 16 * ka < 2 ^ 32)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hdX40 : d * (560 + 16 * hp) < 2 ^ 40)
    (hsig : d * (560 + 16 * hp) ≤ htsig.length)
    (hheap : off0 + wcBudget ctx.length msg.length + m + 24 * k + 48 + 1200 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232a44#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P)
    (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 sl)
    (hx4 : s.readReg64 (.gpr 4#5) = ctxp)
    (hx5 : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ka)
    (hx25 : s.readReg64 (.gpr 25#5) = 16#64)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d * (560 + 16 * hp)))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) =
        (if foldF seed sigF htsig
              (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
                (wcBytes msg ctx) m)
              h hp a k d =
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ capF pOff offF off' : Nat,
      off0 ≤ pOff → pOff + (2 + ctx.length + msg.length) ≤ offF →
      offF ≤ off0 + wcBudget ctx.length msg.length →
      offF + m ≤ off' → off' ≤ offF + m + 24 * k + 48 + 1200 * d →
      post s' (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 112#64).extractLsb' 32 32) ∗
        ((s.sp + 144#64) ↦ₛ
          foldF seed sigF htsig
            (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
              (wcBytes msg ctx) m)
            h hp a k d) ∗
        memRegion (s.sp + 160#64) 16 ∗ Ht16.Used (offF + m) off' ∗
        Ht16.Inv s.sp (0x1244672#64 + BitVec.ofNat 64 (16 * ka)) seed htsig ∗
        stackFrameAt (s.sp - BitVec.ofNat 64 1936) 32 ∗
        Halves s.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗
        (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗
         ((s.sp + 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 offF)) ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x244638#64 + BitVec.ofNat 64 offF) ↦ₛ
           digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
             (wcBytes msg ctx) m) ∗
         ForsTyp ∗
         At (s.sp + 112#64) 0#32
           (BitVec.ofNat 64
             (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp)
               (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
                 (wcBytes msg ctx) m))) 3#32
           (BitVec.ofNat 32
             (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp
               (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
                 (wcBytes msg ctx) m))) 0#32 0#32 ∗
         (0x1244672#64 ↦ₛ sigF) ∗
         ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
         ((s.sp + 72#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
         ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
         ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
           (offF - (pOff + (2 + ctx.length + msg.length))) ∗
         (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
         ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗
         (0x1244662#64 ↦ₛ r) ∗
         (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
         F))) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
       ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗ ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗
       memRegion (s.sp + 64#64) 24 ∗ memRegion (s.sp + 88#64) 24 ∗
       ((s.sp + 16#64) ↦₆₄ w0) ∗ ((s.sp + 24#64) ↦₆₄ w1) ∗
       ((s.sp + 32#64) ↦₃₂ z0) ∗ ((s.sp + 36#64) ↦₃₂ z1) ∗
       ((s.sp + 40#64) ↦₆₄ v0) ∗ ((s.sp + 48#64) ↦₆₄ v1) ∗
       ((s.sp + 56#64) ↦₃₂ z2) ∗ ((s.sp + 60#64) ↦₃₂ z3) ∗
       ForsTyp ∗ TreeTyp ∗
       ((s.sp + 112#64) ↦₆₄ u0) ∗ ((s.sp + 120#64) ↦₆₄ u1) ∗ ((s.sp + 128#64) ↦₃₂ u2) ∗
       ((s.sp + 132#64) ↦₃₂ u3) ∗ ((s.sp + 136#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗
       memRegion (s.sp + 144#64) 16 ∗ memRegion (s.sp + 160#64) 16 ∗
       (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ (0x1244662#64 ↦ₛ r) ∗
       (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
       (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
       (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off0 ∗
       stackFrameAt s.sp 1968 ∗ F) post := by
  refine vctx s P sl _ r30 post hpc hrun hal hx0 hx3 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 g0 g1 g2 g3 g4 g24 g27 hkctx
  have hsf1 : stackFrameAt s.sp 1968 =
      (stackFrameAt s.sp 224 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 224) 1744) :=
    stackFrameAt_split s.sp 224 1744
  rw [hsf1, ← hsp1]
  refine sepWP_of_pre_eq ?_ (call_withContext hwc s1 (s1.sp + 64#64) msgp ctxp msg ctx off0
    hctx hmsg (by omega) (by omega)
    (Saved (s1.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
     ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗ ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗
     memRegion (s1.sp + 88#64) 24 ∗
     ((s1.sp + 16#64) ↦₆₄ w0) ∗ ((s1.sp + 24#64) ↦₆₄ w1) ∗
     ((s1.sp + 32#64) ↦₃₂ z0) ∗ ((s1.sp + 36#64) ↦₃₂ z1) ∗
     ((s1.sp + 40#64) ↦₆₄ v0) ∗ ((s1.sp + 48#64) ↦₆₄ v1) ∗
     ((s1.sp + 56#64) ↦₃₂ z2) ∗ ((s1.sp + 60#64) ↦₃₂ z3) ∗
     ForsTyp ∗ TreeTyp ∗
     ((s1.sp + 112#64) ↦₆₄ u0) ∗ ((s1.sp + 120#64) ↦₆₄ u1) ∗ ((s1.sp + 128#64) ↦₃₂ u2) ∗
     ((s1.sp + 132#64) ↦₃₂ u3) ∗ ((s1.sp + 136#64) ↦₃₂ u4) ∗ (s1.sp ↦₆₄ u5) ∗
     memRegion (s1.sp + 144#64) 16 ∗ memRegion (s1.sp + 160#64) 16 ∗
     (0x1244662#64 ↦ₛ r) ∗
     (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
     (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
     (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
     stackFrameAt (s1.sp - BitVec.ofNat 64 224) 1744 ∗ F)
    0x232a5c#64 r30 post hpc1 hrun1 hal1 hlr1 (by rw [g0, hsp1]) (by rw [g1, hx1]) (by rw [g2, hx2])
    (by rw [g3, hx4]) (by rw [g4, hx5]) ?_)
  · ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2 capF pOff offF hp1 hp2 hp3 hp4
  rcases hcs2 with ⟨c2_19, c2_20, c2_21, c2_22, c2_23, c2_24, c2_25, c2_26, c2_27, c2_28, c2_29, c2_v⟩
  rw [← hsp1, ← hsp2] at hsf1
  rw [root16_bytes c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15]
  have hr2 : ∀ r ∈ KCtx, s2.readReg64 (.gpr r) = s.readReg64 (.gpr r) := fun r hr => by
    have h1 := hkctx.1 r hr
    have h2 : s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := by
      simp only [KCtx, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c2_19
      · exact c2_20
      · exact c2_21
      · exact c2_22
      · exact c2_23
      · exact c2_25
      · exact c2_26
      · exact c2_28
    rw [h2, h1]
  have h24_2 : s2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16 + 16 * ka + d * (560 + 16 * hp)) := by
    rw [c2_24, g24, hsl]
  have h27_2 : s2.readReg64 (.gpr 27#5) = P := by
    rw [c2_27, g27]
  refine sepWP_of_pre_eq ?_ (vargsR s2 P (0x244638#64 + BitVec.ofNat 64 pOff) m
    (2 + ctx.length + msg.length) ka (d * (560 + 16 * hp)) hka32 hdX40
    (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14)
    z0 z1 z2 z3 v0 v1
    (Saved (s2.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
     ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗
     memRegion (s2.sp + 88#64) 24 ∗
     ((s2.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
     ((s2.sp + 16#64) ↦₆₄ w0) ∗ ((s2.sp + 24#64) ↦₆₄ w1) ∗
     ForsTyp ∗ TreeTyp ∗
     ((s2.sp + 112#64) ↦₆₄ u0) ∗ ((s2.sp + 120#64) ↦₆₄ u1) ∗ ((s2.sp + 128#64) ↦₃₂ u2) ∗
     ((s2.sp + 132#64) ↦₃₂ u3) ∗ ((s2.sp + 136#64) ↦₃₂ u4) ∗ (s2.sp ↦₆₄ u5) ∗
     memRegion (s2.sp + 144#64) 16 ∗ memRegion (s2.sp + 160#64) 16 ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
     ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
       (offF - (pOff + (2 + ctx.length + msg.length))) ∗
     HeapAt offF ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ (0x1244662#64 ↦ₛ r) ∗
     (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
     (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
     stackFrameAt s2.sp 1968 ∗ F)
    r30 post hpc2 hrun2 hal2
    (by rw [hr2 23#5 (by simp [KCtx]), hx23]) h24_2
    (by rw [hr2 25#5 (by simp [KCtx]), hx25]) h27_2
    (by rw [hr2 28#5 (by simp [KCtx]), hx28]) ?_)
  · simp only [hsf1, ← hsp2, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hlr3 a0 a1 a2 a3 a4 a5 a6 a23 a25 a28 a29 hka_keep
  rw [← root16_bytes c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15]
  have hsf2 : stackFrameAt s2.sp 1968 =
      (stackFrameAt s2.sp 720 ∗ stackFrameAt (s2.sp - BitVec.ofNat 64 720) 1248) :=
    stackFrameAt_split s2.sp 720 1248
  rw [hsf2, ← hsp3]
  refine sepWP_of_pre_eq ?_ (call_hmsg hhm s3 (s3.sp + 88#64) 0x1244662#64 0x1244642#64
    0x1244652#64 (0x244638#64 + BitVec.ofNat 64 pOff) r seed
    [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
    (wcBytes msg ctx) m offF hr hseed (by simp) (by simp; omega) hm0 (by omega)
    (Saved (s3.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
     ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗ ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗
     ((s3.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
     ((s3.sp + 72#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
     ((s3.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
     ((s3.sp + 16#64) ↦₆₄ w0) ∗ ((s3.sp + 24#64) ↦₆₄ w1) ∗
     ((s3.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
     ((s3.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
     ((s3.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
     ((s3.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
     ((s3.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
     ((s3.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
     ForsTyp ∗ TreeTyp ∗
     ((s3.sp + 112#64) ↦₆₄ u0) ∗ ((s3.sp + 120#64) ↦₆₄ u1) ∗ ((s3.sp + 128#64) ↦₃₂ u2) ∗
     ((s3.sp + 132#64) ↦₃₂ u3) ∗ ((s3.sp + 136#64) ↦₃₂ u4) ∗ (s3.sp ↦₆₄ u5) ∗
     memRegion (s3.sp + 144#64) 16 ∗ memRegion (s3.sp + 160#64) 16 ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
       (offF - (pOff + (2 + ctx.length + msg.length))) ∗
     (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
     (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
     Tables ∗ Thash16.Tables2 ∗
     stackFrameAt (s3.sp - BitVec.ofNat 64 720) 1248 ∗ F)
    0x232ac8#64 r30 post hpc3 hrun3 hal3 hlr3 (by rw [a0, hsp3]) a1 a2 a3 a4 a5
    (by rw [a6, wcBytes_length]) ?_)
  · simp only [sepConj_assoc]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hcs4
  rcases hcs4 with ⟨c4_19, c4_20, c4_21, c4_22, c4_23, c4_24, c4_25, c4_26, c4_27, c4_28, c4_29, c4_v⟩
  rw [← hsp3, ← hsp4] at hsf2
  have hka_eq' : ∀ r ∈ KA, s3.readReg64 (.gpr r) = s2.readReg64 (.gpr r) := hka_keep.1
  refine sepWP_of_pre_eq ?_ (vtailR hf hx s4 P (0x244638#64 + BitVec.ofNat 64 offF)
    w0 w1 u0 u1 u5 u2 u3 u4 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
      (wcBytes msg ctx) m)
    sigF seed htsig c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    m h hp a k (16 * ka) sl d (offF + m)
    (Xpk16.finishRef_length _ _ _) hsigF (by rw [hka_eq]; exact Nat.le_refl _) hseed hhp hh hak ha0 ha hk0 hk htb hlb
    hm hm32 hhd hp0 hp32 (by omega) hsl64 hKa hfs32 hd0 hd (by omega) hsig (by omega)
    (((s4.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗
     ((s4.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
     ((s4.sp + 72#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
     ((s4.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
     ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
       (offF - (pOff + (2 + ctx.length + msg.length))) ∗
     (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
     ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗
     (0x1244662#64 ↦ₛ r) ∗
     (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
     F)
    post hpc4 hrun4 hal4
    (by rw [c4_27, hka_eq' 27#5 (by simp [KA]), h27_2])
    (by rw [c4_22, hka_eq' 22#5 (by simp [KA]), hr2 22#5 (by simp [KCtx]), hx22])
    (by rw [c4_21, hka_eq' 21#5 (by simp [KA]), hr2 21#5 (by simp [KCtx]), hx21])
    (by rw [c4_19, hka_eq' 19#5 (by simp [KA]), hr2 19#5 (by simp [KCtx]), hx19])
    (by rw [c4_23, a23])
    (by rw [c4_24, hka_eq' 24#5 (by simp [KA]), h24_2, hsl])
    (by rw [c4_25, a25])
    (by rw [c4_26, hka_eq' 26#5 (by simp [KA]), hr2 26#5 (by simp [KCtx]), hx26])
    (by rw [c4_20, hka_eq' 20#5 (by simp [KA]), hr2 20#5 (by simp [KCtx]), hx20])
    (by rw [show Reg.gpr 29#5 = Reg.fp from rfl, c4_29, a29])
    (by rw [c4_28, a28]) ?_)
  · simp only [digF, hsf2, BitVec.add_assoc, BitVec.reduceAdd, ← hsp4, sepConj_assoc]
    ac_rfl
  intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv4 off' o1 o2
  have hsp_eq : s4.sp = s.sp := by rw [hsp4, hsp3, hsp2, hsp1]
  rw [hsp_eq] at hsp' ⊢
  have hv_all : calleeSavedVRegs s' = calleeSavedVRegs s := by
    rw [hv4, c4_v, hka_keep.2.2, c2_v, hkctx.2.2]
  refine cast (congrArg (post s') ?_) (hnext s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26
    e27 e28 e29 hv_all capF pOff offF off' hp1 hp2 hp4 o1 o2)
  simp only [sepConj_assoc]

end Harness.Shake.Vfy16
end

section
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc
namespace Harness.Shake.Vfy16
arm64_proof_prelude

/-- `slh_verify_with::<Shake, 16>`: `x0` the parameter structure, `x1, x2` the message, `x3` the
signature's length, `x4, x5` the context; the public key at `0x1244642`, the signature at
`0x1244662`. Returns `1` exactly when FIPS 205's `slh_verify` accepts. -/
def vfy16SpecR : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p, P, msgp, ctxp, msg, ctx, sig, pk, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = P ∧ s0.readReg64 (.gpr 1#5) = msgp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length ∧
      s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 sig.length ∧
      s0.readReg64 (.gpr 4#5) = ctxp ∧
      s0.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length ∧
      p.family = .shake ∧ p.n = 16 ∧ p.Valid ∧ pk.length = 32 ∧
      ctx.length < 256 ∧ msg.length < 2 ^ 24 ∧ sig.length < 2 ^ 64 ∧
      off0 + wcBudget ctx.length msg.length + p.m + 24 * p.k + 48 + 1200 * p.d ≤ 0x1000000⌝ ∗
    PrmR P 16 p.m p.h p.d p.hp p.a p.k ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
    (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
    Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
    stackFrameAt s0.sp 2240
  post := fun (p, P, msgp, ctxp, msg, ctx, sig, pk, off0) s0 sf =>
    ⌜sf.readReg64 (.gpr 0#5) = if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64⌝ ∗
    PrmR P 16 p.m p.h p.d p.hp p.a p.k ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
    (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
    Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapEx off0 ∗
    stackFrameAt s0.sp 2240

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
/-- Given `with_context`, `h_msg::<16>`, `fors_pk_from_sig::<16>` and `xmss_pk_from_sig::<16>`. -/
theorem vfy16_okR
    (hwc : subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec)
    (hhm : subroutine_ok Harness.Text.textProg 0x22b2dc#64 HMsg16.hMsg16Spec)
    (hf : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec) :
    subroutine_ok Harness.Text.textProg 0x2329d0#64 vfy16SpecR := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, P, msgp, ctxp, msg, ctx, sig, pk, off0⟩ R s0 hpc hrun hpre hal
  simp only [vfy16SpecR] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hfam, hn, hv, hpk, hctx, hmsg, hsl, hheap⟩, hm⟩ := hpre
  have hl := hv.lgw_eq
  have hd2 := hv.d_ge
  have hd22 := hv.d_le
  have hp1 := hv.hp_pos
  have hp9 := hv.hp_le
  have ha1 := hv.a_pos
  have ha14 := hv.a_le
  have hk1 := hv.k_pos
  have hk35 := hv.k_le
  have htr := hv.tree_le
  have hhe := hv.h_eq
  have hka : p.k * (p.a + 1) ≤ 35 * 15 := Nat.mul_le_mul hk35 (by omega)
  have hak : p.a * p.k ≤ 14 * 35 := Nat.mul_le_mul ha14 hk35
  have hdX : p.d * ((p.hp + 35) * 16) ≤ 22 * ((9 + 35) * 16) := Nat.mul_le_mul hd22 (by omega)
  have hhB : p.h ≤ 22 * 9 := by rw [hhe]; exact Nat.mul_le_mul hd22 hp9
  have hh2 : 2 * p.hp ≤ p.h := by rw [hhe]; exact Nat.mul_le_mul_right _ hd2
  have hKa : p.k * 2 ^ p.a ≤ 2 ^ 32 := by
    have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
    calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul hk35 h2
      _ ≤ 2 ^ 32 := by decide
  have hmd : p.mdBytes = (p.a * p.k + 7) / 8 := by
    unfold Spec.Params.mdBytes; rw [Nat.mul_comm]
  have htb : p.treeBytes = (p.h - p.hp + 7) / 8 := by
    unfold Spec.Params.treeBytes; rw [hdiv p hv]
  have hlb : p.leafBytes = (p.hp + 7) / 8 := by
    unfold Spec.Params.leafBytes; rw [hdiv p hv]
  have hmeq : p.m = (p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 := by
    rw [hv.m_eq, hmd, htb, hlb]
  have hfsB : p.forsSigBytes = 16 * (p.k * (p.a + 1)) := by
    unfold Spec.Params.forsSigBytes; rw [hn, Nat.add_comm 1 p.a, Nat.mul_comm (p.k * (p.a + 1)) 16]
  have hsB := sig_eq p hn hl hv
  have hfr : stackFrameAt s0.sp 2240 =
      (stackFrameAt s0.sp 272 ∗ stackFrameAt (s0.sp - BitVec.ofNat 64 272) 1968) :=
    stackFrameAt_split s0.sp 272 1968
  rw [hfr, stackFrameAt_eq_memRegion s0.sp 272, frame272] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, y7, y6, y5, y4, x6, x5, y3, y2, x4, x3,
    y1, y0, x2, x1, x1b, x0, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  refine sepWP_of_pre_eq ?_ (vchkR s0 P 16 p.m p.h p.d p.hp p.a p.k sig.length
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 rfl (by omega) (by omega) (by omega) (by omega) hsl
    (by omega)
    ((msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
      Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
      ((s0.sp - 272#64) ↦₆₄ x0) ∗ ((s0.sp - 272#64 + 8#64) ↦₆₄ x1b) ∗
      ((s0.sp - 272#64 + 16#64) ↦₆₄ x1) ∗ ((s0.sp - 272#64 + 24#64) ↦₆₄ x2) ∗
      ((s0.sp - 272#64 + 32#64) ↦₃₂ y0) ∗ ((s0.sp - 272#64 + 36#64) ↦₃₂ y1) ∗
      ((s0.sp - 272#64 + 40#64) ↦₆₄ x3) ∗ ((s0.sp - 272#64 + 48#64) ↦₆₄ x4) ∗
      ((s0.sp - 272#64 + 56#64) ↦₃₂ y2) ∗ ((s0.sp - 272#64 + 60#64) ↦₃₂ y3) ∗
      memRegion (s0.sp - 272#64 + 64#64) 24 ∗ memRegion (s0.sp - 272#64 + 88#64) 24 ∗
      ((s0.sp - 272#64 + 112#64) ↦₆₄ x5) ∗ ((s0.sp - 272#64 + 120#64) ↦₆₄ x6) ∗
      ((s0.sp - 272#64 + 128#64) ↦₃₂ y4) ∗ ((s0.sp - 272#64 + 132#64) ↦₃₂ y5) ∗
      ((s0.sp - 272#64 + 136#64) ↦₃₂ y6) ∗ ((s0.sp - 272#64 + 140#64) ↦₃₂ y7) ∗
      memRegion (s0.sp - 272#64 + 144#64) 16 ∗ memRegion (s0.sp - 272#64 + 160#64) 16 ∗
      stackFrameAt (s0.sp - 272#64) 1968)
    _ _ hpc hrun hal hx0 hx3 ?_)
  · rw [show s0.sp - 272#64 + 176#64 = s0.sp - 96#64 from by bv_omega,
      show s0.sp - 272#64 + 184#64 = s0.sp - 88#64 from by bv_omega,
      show s0.sp - 272#64 + 192#64 = s0.sp - 80#64 from by bv_omega,
      show s0.sp - 272#64 + 200#64 = s0.sp - 72#64 from by bv_omega,
      show s0.sp - 272#64 + 208#64 = s0.sp - 64#64 from by bv_omega,
      show s0.sp - 272#64 + 216#64 = s0.sp - 56#64 from by bv_omega,
      show s0.sp - 272#64 + 224#64 = s0.sp - 48#64 from by bv_omega,
      show s0.sp - 272#64 + 232#64 = s0.sp - 40#64 from by bv_omega,
      show s0.sp - 272#64 + 240#64 = s0.sp - 32#64 from by bv_omega,
      show s0.sp - 272#64 + 248#64 = s0.sp - 24#64 from by bv_omega,
      show s0.sp - 272#64 + 256#64 = s0.sp - 16#64 from by bv_omega,
      show s0.sp - 272#64 + 264#64 = s0.sp - 8#64 from by bv_omega]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 g19 g20 g21 g22 g23 g25 g26 g28 g0 g1 g2 g3 g4 g5 gv
  have hs0 : s0.sp = s1.sp + 272#64 := by rw [hsp1]; bv_omega
  rw [show Saved s0.sp = Saved (s1.sp + 272#64) from by rw [hs0]]
  by_cases hlen : sig.length = 16 + 16 * (p.k * (p.a + 1)) + p.d * ((p.hp + 35) * 16)
  · -- the length matches
    rw [if_pos hlen] at hpc1
    have len16 : ∀ l : List (BitVec 8), l.length = 16 →
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
          l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
      intro l hl
      match l, hl with
      | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
        exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hc⟩ :=
      len16 ((pk.drop 16).take 16) (by simp [hpk])
    have hX' : p.d * (560 + 16 * p.hp) = p.d * ((p.hp + 35) * 16) := by congr 1; omega
    rw [← hsp1, pk_split pk hpk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 hc,
      sig_split sig (16 * (p.k * (p.a + 1))) (by omega)]
    refine sepWP_of_pre_eq ?_ (vmainR hwc hhm hf hx s1 P msgp ctxp x1 x2 x5 x6 x0 x3 x4
      y4 y5 y6 y0 y1 y2 y3
      (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
      (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
      (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5))
      (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
      msg ctx (sig.take 16) (pk.take 16) ((sig.drop 16).take (16 * (p.k * (p.a + 1))))
      (sig.drop (16 + 16 * (p.k * (p.a + 1)))) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      p.m p.h p.hp p.a p.k (p.k * (p.a + 1)) sig.length p.d off0
      (by simp; omega) (by simp; omega) hctx hmsg (by simp; omega) rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hsl hKa (by omega) (by omega) (by omega) (by omega)
      (by simp; omega) (by omega)
      ((P ↦₆₄ᵣ 16#64) ∗ ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗ ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       ((s1.sp + 8#64) ↦₆₄ x1b) ∗ ((s1.sp + 140#64) ↦₃₂ y7))
      _ hpc1 hrun1 hal1 g0 (by rw [g1, hx1]) (by rw [g2, hx2]) g3 (by rw [g4, hx4]) (by rw [g5, hx5])
      g19 (by rw [g20]; congr 1; omega) g21 g22 g23 g25 g26 (by rw [g28, hX']) ?_)
    · simp only [PrmR, sepConj_assoc]; ac_rfl
    intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv' capF pOff offF off'
      hp1 hp2 hp4 o1 o2
    refine ⟨fun hmf => ?_, by rw [hsp', hsp1]; bv_omega,
      e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, hv'.trans gv⟩
    have hres : s'.readReg64 (.gpr 0#5) =
        if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64 := by
      have hctxF : ¬ ctx.length > 255 := by omega
      simp only [_root_.Spec.slhVerify, hctxF, ↓reduceIte]
      rw [h0, vfy16_eq_spec p hfam hn hl hv (_root_.Spec.withContext msg ctx) sig pk (hlen.trans hsB.symm),
        hc, ← wcBytes_eq_spec msg ctx]
      have hnode : foldF (pk.take 16) ((sig.drop 16).take (16 * (p.k * (p.a + 1))))
          (sig.drop (16 + 16 * (p.k * (p.a + 1))))
          (digF (sig.take 16) (pk.take 16)
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
            (wcBytes msg ctx) p.m) p.h p.hp p.a p.k p.d =
          nodeB p (wcBytes msg ctx) sig pk := by
        simp only [foldF, nodeF, digF, nodeB, forsOut, dig, treeB, leafB, treeI, leafI, hmd, htb, hlb,
          hfsB, hc]
      rw [hnode]
      by_cases hq : nodeB p (wcBytes msg ctx) sig pk =
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
      · simp [hq]
      · simp [hq]
    have hfl := fold_len (pk.take 16) (sig.drop (16 + 16 * (p.k * (p.a + 1)))) p.hp
      (560 + 16 * p.hp) (List.range' 0 p.d)
      (nodeF (pk.take 16) ((sig.drop 16).take (16 * (p.k * (p.a + 1))))
        (digF (sig.take 16) (pk.take 16)
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
          (wcBytes msg ctx) p.m) p.h p.hp p.a p.k,
       treeI ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) (p.h - p.hp)
        (digF (sig.take 16) (pk.take 16)
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
          (wcBytes msg ctx) p.m),
       leafI ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) ((p.hp + 7) / 8) p.hp
        (digF (sig.take 16) (pk.take 16)
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
          (wcBytes msg ctx) p.m))
      (Xpk16.finishRef_length _ _ _)
    have hX := heap_ent_wc off0 pOff (2 + ctx.length + msg.length) offF p.m off'
      (wcBytes msg ctx)
      (digF (sig.take 16) (pk.take 16)
        [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
        (wcBytes msg ctx) p.m)
      (wcBytes_length msg ctx) (Xpk16.finishRef_length _ _ _) hp1 hp2 o1 (by omega)
    have hY := pointsToBytes_entails_memRegion_of_length (a := s1.sp + 144#64) hfl
    have hS1968 : (stackFrameAt s1.sp 1936 ∗ stackFrameAt (s1.sp - BitVec.ofNat 64 1936) 32) =
        stackFrameAt s1.sp 1968 := (stackFrameAt_split s1.sp 1936 32).symm
    simp only [Ht16.Used] at hmf
    have h2 := Satisfies.mono (sepConj_mono_left (Entails.trans (Entails.of_eq (by sep_focus))
      (sepConj_mono_left (sepConj_mono hX hY)))) hmf
    clear hmf
    simp only [Ht16.Inv, Halves, At, saved272, BitVec.add_assoc, BitVec.reduceAdd] at h2
    simp only [vfy16SpecR, PrmR]
    rw [pk_split pk hpk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 hc,
      sig_split sig (16 * (p.k * (p.a + 1))) (by omega), hfr,
      stackFrameAt_eq_memRegion s0.sp 272, frame272post, ← hsp1, ← hS1968]
    sep_entail
  · -- the length does not match: return `0`
    rw [if_neg hlen] at hpc1
    refine vzero s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc1 hrun1 hal1 ?_
    intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv'
    refine ⟨fun hmf => ?_, by rw [hsp', hsp1]; bv_omega,
      e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, hv'.trans gv⟩
    have hres : s'.readReg64 (.gpr 0#5) =
        if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64 := by
      have hctxF : ¬ ctx.length > 255 := by omega
      have hf' : _root_.Spec.slhVerifyInternal p (_root_.Spec.withContext msg ctx) sig pk = false := by
        unfold _root_.Spec.slhVerifyInternal
        rw [if_pos (by rw [hsB]; exact hlen)]
      simp only [_root_.Spec.slhVerify, hctxF, ↓reduceIte, hf']
      rw [h0]; rfl
    have hX := heap0 off0 (by omega)
    have h2 := Satisfies.mono (sepConj_mono_left (Entails.trans (Entails.of_eq (by sep_focus))
      (sepConj_mono_left hX))) hmf
    clear hmf
    simp only [saved272] at h2
    rw [hsp1] at h2
    simp only [vfy16SpecR, PrmR]
    rw [hfr, stackFrameAt_eq_memRegion s0.sp 272, frame272]
    sep_entail

end Harness.Shake.Vfy16
end

#print axioms Harness.Shake.Vfy16.vfy16_okR
