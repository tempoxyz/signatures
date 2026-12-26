/-
The prologue: 46 instructions from entry to the loop header `+0xb8`. Opens a 0x90-byte frame,
spills `x19..x28` and `lr`, saves the state pointer and a zero round counter, and loads the 25
lanes into the header layout (`Loop.HeaderRegs`), lane 9 to `[sp+56]`.
-/
import KeccakBin.Round
open Arm64 ProofLib KeccakBin.Code KeccakBin.Rot KeccakBin KeccakBin.Round

namespace KeccakBin.Prologue

arm64_proof_prelude

/-- `sub sp, sp, #0x90` keeps `sp` 16-byte aligned. -/
theorem aligned_sub144 (x : BitVec 64) (h : (x &&& 15#64 == 0#64) = true) :
    ((x - 144#64) &&& 15#64 == 0#64) = true := by
  have e : ∀ y : BitVec 64, (y &&& 15#64).toNat = y.toNat % 16 := fun y => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 4
  simp only [beq_iff_eq, ← BitVec.toNat_inj, e, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

set_option maxHeartbeats 16000000 in
theorem prologue (s : State) (p b : BitVec 64)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : BitVec 64)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e57c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hb : b = s.sp - 144#64) (hx0 : s.readReg64 .x0 = p)
    (hpost : ∀ (s' : State) (c v56 : BitVec 64), c = 0#64 → v56 = rotl l9 3 →
      s'.pc = 0x22e634#64 → s'.status = .Running → s'.spAligned = true → s'.sp = b →
      s'.readReg64 .fp = s.readReg64 .fp → calleeSavedVRegs s' = calleeSavedVRegs s →
      s'.readReg64 .x5 = rotl l0 0 →
      s'.readReg64 .x6 = rotl l1 20 →
      s'.readReg64 .x18 = rotl l2 21 →
      s'.readReg64 .x12 = rotl l3 43 →
      s'.readReg64 .x21 = rotl l4 50 →
      s'.readReg64 .x1 = rotl l5 36 →
      s'.readReg64 .x17 = rotl l6 44 →
      s'.readReg64 .x16 = rotl l7 61 →
      s'.readReg64 .x22 = rotl l8 19 →
      s'.readReg64 .x10 = rotl l10 63 →
      s'.readReg64 .x14 = rotl l11 58 →
      s'.readReg64 .x4 = rotl l12 39 →
      s'.readReg64 .x2 = rotl l13 56 →
      s'.readReg64 .x9 = rotl l14 46 →
      s'.readReg64 .x24 = rotl l15 37 →
      s'.readReg64 .x23 = rotl l16 28 →
      s'.readReg64 .x20 = rotl l17 54 →
      s'.readReg64 .x7 = rotl l18 49 →
      s'.readReg64 .x3 = rotl l19 8 →
      s'.readReg64 .x27 = rotl l20 2 →
      s'.readReg64 .x26 = rotl l21 9 →
      s'.readReg64 .x25 = rotl l22 25 →
      s'.readReg64 .x28 = rotl l23 23 →
      s'.readReg64 .x19 = rotl l24 62 →
      SepWP permuteProg target s' ((b ↦₆₄ p) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗ ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ c) ∗ ((b + 48#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ ((b + 56#64) ↦₆₄ v56) ∗ ((b + 64#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗ ((b + 72#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗ ((b + 80#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗ ((b + 88#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗ ((b + 96#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((b + 104#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗ ((b + 112#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗ ((b + 120#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗ ((b + 128#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((b + 136#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ (p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3) ∗ ((p + 32#64) ↦₆₄ l4) ∗ ((p + 40#64) ↦₆₄ l5) ∗ ((p + 48#64) ↦₆₄ l6) ∗ ((p + 56#64) ↦₆₄ l7) ∗ ((p + 64#64) ↦₆₄ l8) ∗ ((p + 72#64) ↦₆₄ l9) ∗ ((p + 80#64) ↦₆₄ l10) ∗ ((p + 88#64) ↦₆₄ l11) ∗ ((p + 96#64) ↦₆₄ l12) ∗ ((p + 104#64) ↦₆₄ l13) ∗ ((p + 112#64) ↦₆₄ l14) ∗ ((p + 120#64) ↦₆₄ l15) ∗ ((p + 128#64) ↦₆₄ l16) ∗ ((p + 136#64) ↦₆₄ l17) ∗ ((p + 144#64) ↦₆₄ l18) ∗ ((p + 152#64) ↦₆₄ l19) ∗ ((p + 160#64) ↦₆₄ l20) ∗ ((p + 168#64) ↦₆₄ l21) ∗ ((p + 176#64) ↦₆₄ l22) ∗ ((p + 184#64) ↦₆₄ l23) ∗ ((p + 192#64) ↦₆₄ l24) ∗ R) post) :
    SepWP permuteProg target s ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗ ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7) ∗ ((b + 64#64) ↦₆₄ w8) ∗ ((b + 72#64) ↦₆₄ w9) ∗ ((b + 80#64) ↦₆₄ w10) ∗ ((b + 88#64) ↦₆₄ w11) ∗ ((b + 96#64) ↦₆₄ w12) ∗ ((b + 104#64) ↦₆₄ w13) ∗ ((b + 112#64) ↦₆₄ w14) ∗ ((b + 120#64) ↦₆₄ w15) ∗ ((b + 128#64) ↦₆₄ w16) ∗ ((b + 136#64) ↦₆₄ w17) ∗ (p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3) ∗ ((p + 32#64) ↦₆₄ l4) ∗ ((p + 40#64) ↦₆₄ l5) ∗ ((p + 48#64) ↦₆₄ l6) ∗ ((p + 56#64) ↦₆₄ l7) ∗ ((p + 64#64) ↦₆₄ l8) ∗ ((p + 72#64) ↦₆₄ l9) ∗ ((p + 80#64) ↦₆₄ l10) ∗ ((p + 88#64) ↦₆₄ l11) ∗ ((p + 96#64) ↦₆₄ l12) ∗ ((p + 104#64) ↦₆₄ l13) ∗ ((p + 112#64) ↦₆₄ l14) ∗ ((p + 120#64) ↦₆₄ l15) ∗ ((p + 128#64) ↦₆₄ l16) ∗ ((p + 136#64) ↦₆₄ l17) ∗ ((p + 144#64) ↦₆₄ l18) ∗ ((p + 152#64) ↦₆₄ l19) ∗ ((p + 160#64) ↦₆₄ l20) ∗ ((p + 168#64) ↦₆₄ l21) ∗ ((p + 176#64) ↦₆₄ l22) ∗ ((p + 184#64) ↦₆₄ l23) ∗ ((p + 192#64) ↦₆₄ l24) ∗ R) post := by
  have hcode := permuteProg_hasCode
  subst hb
  wp_sym_steps 46
  refine sepWP_of_pre_eq ?heq (hpost _ ?c ?v56 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case heq => rfl
  case refine_5 =>
    have h0 : (s.sp &&& 15#64 == 0#64) = true := hal
    have key : ∀ x : BitVec 64, x = s.sp - 144#64 → (x &&& 15#64 == 0#64) = true :=
      fun x hx => hx ▸ aligned_sub144 _ h0
    unfold State.spAligned
    apply key
    simp [wp_norm]
  all_goals (try simp [wp_norm, hrun])
  all_goals (try simp (config := { decide := true }) only [setWidth_append_ushiftRight,
    Nat.reduceSub, rotl_zero])
  all_goals first
    | rfl
    | (have h0 : (s.sp &&& 15#64 == 0#64) = true := hal
       rw [h0]; simp only [wp_norm]; exact aligned16_sub (by decide) h0)
    | (rw [← hal]; simp only [State.spAligned, State.sp_setPC, State.sp_setMem, State.sp_setPState, State.sp_writeReg64_gpr])
    | (simp only [State.spAligned] at hal ⊢; simpa [wp_norm] using hal)
