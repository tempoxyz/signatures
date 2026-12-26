/-
`withContext_ok`: `slhdsa::slh::with_context` (`0x232464`, 79 instructions) builds a `Vec<u8>`
holding `[0x00, ctx.length] ++ ctx ++ msg` in the bump arena and returns `(cap, ptr, len)` at `out`.
-/
import Harness.Shake.WithContextCode
import Harness.Shake.WDigBase
import Harness.Alloc.GrowOneU8
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps Harness.Alloc Harness.Shake.WDig Harness.Shake.WithContext KeccakBin.Round

namespace Harness.Shake

arm64_proof_prelude

/-- Arena bytes needed by `with_context(msg, ctx)`. -/
abbrev wcBudget (ctxl msgl : Nat) : Nat := 64 + 3 * ctxl + msgl

/-- The domain-separated bytes `[0x00, |ctx|] ++ ctx ++ msg`. -/
def wcBytes (msg ctx : List (BitVec 8)) : List (BitVec 8) :=
  [0#8, BitVec.ofNat 8 ctx.length] ++ ctx ++ msg

@[simp] theorem wcBytes_length (msg ctx : List (BitVec 8)) :
    (wcBytes msg ctx).length = 2 + ctx.length + msg.length := by
  simp [wcBytes]; omega

/-- Contract of `slhdsa::slh::with_context` (`0x232464`). -/
def withContextSpec :
    Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (out, msgp, ctxp, msg, ctx, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = msgp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length ∧ s0.readReg64 (.gpr 3#5) = ctxp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ctx.length ∧
      ctx.length < 256 ∧ msg.length < 2 ^ 24 ∧ off0 < 2 ^ 32 ∧
      off0 + wcBudget ctx.length msg.length ≤ 0x1000000⌝ ∗
    memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ HeapAt off0 ∗ stackFrameAt s0.sp 224
  post := fun (out, msgp, ctxp, msg, ctx, off0) s0 _ =>
    ∃∗ capF : Nat, ∃∗ pOff : Nat, ∃∗ offF : Nat,
      ⌜off0 ≤ pOff ∧ pOff + (2 + ctx.length + msg.length) ≤ offF ∧ offF ≤ 0x1000000 ∧
        offF ≤ off0 + wcBudget ctx.length msg.length⌝ ∗
      (out ↦₆₄ BitVec.ofNat 64 capF) ∗
      ((out + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
      ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
        (offF - (pOff + (2 + ctx.length + msg.length))) ∗
      HeapAt offF ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ stackFrameAt s0.sp 224

private abbrev WcSv (S u0 u5 x30 x26 x25 x24 x23 x22 x21 x20 x19 : BitVec 64) : SepProp :=
  ((S - 112#64) ↦₆₄ u0) ∗ ((S - 72#64) ↦₆₄ u5) ∗ ((S - 80#64) ↦₆₄ x30) ∗
  ((S - 64#64) ↦₆₄ x26) ∗ ((S - 56#64) ↦₆₄ x25) ∗ ((S - 48#64) ↦₆₄ x24) ∗
  ((S - 40#64) ↦₆₄ x23) ∗ ((S - 32#64) ↦₆₄ x22) ∗ ((S - 24#64) ↦₆₄ x21) ∗
  ((S - 16#64) ↦₆₄ x20) ∗ ((S - 8#64) ↦₆₄ x19)

private theorem wc_entails_pair {A B C D : SepProp} (h1 : A ⊢ B) (h2 : C ⊢ D) : A ∗ C ⊢ B ∗ D :=
  entails_frame_left h1 (Entails.trans (Entails.of_eq (sepConj_comm B C))
    (entails_frame_left h2 (Entails.of_eq (sepConj_comm D B))))

private theorem sub112_add (S : BitVec 64) (k : Nat) (hk : k ≤ 112) :
    S - 112#64 + BitVec.ofNat 64 k = S - BitVec.ofNat 64 (112 - k) := by bv_omega

private theorem wc_frame_close (S u0 v0 v1 v2 u5 x30 x26 x25 x24 x23 x22 x21 x20 x19 : BitVec 64) :
    (WcSv S u0 u5 x30 x26 x25 x24 x23 x22 x21 x20 x19 ∗
      ((S - 104#64) ↦₆₄ v0) ∗ ((S - 96#64) ↦₆₄ v1) ∗ ((S - 88#64) ↦₆₄ v2)) ∗
      stackFrameAt (S - 112#64) 112 ⊢ stackFrameAt S 224 := by
  refine Entails.trans (Entails.of_eq ?_) (frame_close S u0 v0 v1 v2 x30 u5 x26 x25 x24 x23 x22 x21 x20 x19)
  have e1 : S - 112#64 + 8#64 = S - 104#64 := sub112_add S 8 (by decide)
  have e2 : S - 112#64 + 16#64 = S - 96#64 := sub112_add S 16 (by decide)
  have e3 : S - 112#64 + 24#64 = S - 88#64 := sub112_add S 24 (by decide)
  have e4 : S - 112#64 + 32#64 = S - 80#64 := sub112_add S 32 (by decide)
  have e5 : S - 112#64 + 40#64 = S - 72#64 := sub112_add S 40 (by decide)
  have e6 : S - 112#64 + 48#64 = S - 64#64 := sub112_add S 48 (by decide)
  have e7 : S - 112#64 + 56#64 = S - 56#64 := sub112_add S 56 (by decide)
  have e8 : S - 112#64 + 64#64 = S - 48#64 := sub112_add S 64 (by decide)
  have e9 : S - 112#64 + 72#64 = S - 40#64 := sub112_add S 72 (by decide)
  have e10 : S - 112#64 + 80#64 = S - 32#64 := sub112_add S 80 (by decide)
  have e11 : S - 112#64 + 88#64 = S - 24#64 := sub112_add S 88 (by decide)
  have e12 : S - 112#64 + 96#64 = S - 16#64 := sub112_add S 96 (by decide)
  have e13 : S - 112#64 + 104#64 = S - 8#64 := sub112_add S 104 (by decide)
  simp only [WcSv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  ac_rfl

private theorem wc_frame_open (S : BitVec 64) :
    stackFrameAt S 224 =
      ∃∗ x19, ∃∗ x20, ∃∗ x21, ∃∗ x22, ∃∗ x23, ∃∗ x24, ∃∗ x25, ∃∗ x26,
      ∃∗ u5, ∃∗ x30, ∃∗ v2, ∃∗ v1, ∃∗ v0, ∃∗ u0,
      ((S - 112#64) ↦₆₄ u0) ∗ ((S - 104#64) ↦₆₄ v0) ∗ ((S - 96#64) ↦₆₄ v1) ∗ ((S - 88#64) ↦₆₄ v2) ∗
      ((S - 80#64) ↦₆₄ x30) ∗ ((S - 72#64) ↦₆₄ u5) ∗ ((S - 64#64) ↦₆₄ x26) ∗ ((S - 56#64) ↦₆₄ x25) ∗
      ((S - 48#64) ↦₆₄ x24) ∗ ((S - 40#64) ↦₆₄ x23) ∗ ((S - 32#64) ↦₆₄ x22) ∗ ((S - 24#64) ↦₆₄ x21) ∗
      ((S - 16#64) ↦₆₄ x20) ∗ ((S - 8#64) ↦₆₄ x19) ∗ stackFrameAt (S - 112#64) 112 := by
  rw [show stackFrameAt S 224 = (stackFrameAt S 112 ∗ stackFrameAt (S - 112#64) 112)
      from stackFrameAt_split S 112 112, stackFrameAt_eq_memRegion S 112, wframe112]
  have step : ∀ p : BitVec 64, memRegion p 8 = ∃∗ w : BitVec 64, p ↦₆₄ w := fun p => by
    rw [memRegion_uncons p (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
      memRegion_zero]
    simp only [sepConj_emp]
  simp only [step, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  have e1 : S - 112#64 + 8#64 = S - 104#64 := sub112_add S 8 (by decide)
  have e2 : S - 112#64 + 16#64 = S - 96#64 := sub112_add S 16 (by decide)
  have e3 : S - 112#64 + 24#64 = S - 88#64 := sub112_add S 24 (by decide)
  have e4 : S - 112#64 + 32#64 = S - 80#64 := sub112_add S 32 (by decide)
  have e5 : S - 112#64 + 40#64 = S - 72#64 := sub112_add S 40 (by decide)
  have e6 : S - 112#64 + 48#64 = S - 64#64 := sub112_add S 48 (by decide)
  have e7 : S - 112#64 + 56#64 = S - 56#64 := sub112_add S 56 (by decide)
  have e8 : S - 112#64 + 64#64 = S - 48#64 := sub112_add S 64 (by decide)
  have e9 : S - 112#64 + 72#64 = S - 40#64 := sub112_add S 72 (by decide)
  have e10 : S - 112#64 + 80#64 = S - 32#64 := sub112_add S 80 (by decide)
  have e11 : S - 112#64 + 88#64 = S - 24#64 := sub112_add S 88 (by decide)
  have e12 : S - 112#64 + 96#64 = S - 16#64 := sub112_add S 96 (by decide)
  have e13 : S - 112#64 + 104#64 = S - 8#64 := sub112_add S 104 (by decide)
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

private theorem memRegion_one_eq (p : BitVec 64) :
    memRegion p 1 = ∃∗ b : BitVec 8, p ↦₈ b := by
  rw [memRegion_eq_exists_bytes p 1 (by decide)]
  apply Entails.antisymm
  · refine Entails.sepExists_elim fun bs => Entails.pure_left fun hlen => ?_
    match bs, hlen with
    | [b], _ =>
      rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      exact Entails.sepExists_intro b
  · refine Entails.sepExists_elim fun b => ?_
    refine Entails.trans ?_ (Entails.sepExists_intro [b])
    refine Entails.pure_right rfl ?_
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
    exact Entails.refl _

private theorem wc_mem8_split (p : BitVec 64) :
    memRegion p 8 = ∃∗ b1 : BitVec 8, ∃∗ b0 : BitVec 8,
      (p ↦₈ b0) ∗ ((p + 1#64) ↦₈ b1) ∗ memRegion (p + 2#64) 6 := by
  have h1 : memRegion p 8 = memRegion p 1 ∗ memRegion (p + 1#64) 7 :=
    memRegion_split p 1 7 (by decide)
  have h2 : memRegion (p + 1#64) 7 = memRegion (p + 1#64) 1 ∗ memRegion (p + 1#64 + 1#64) 6 :=
    memRegion_split (p + 1#64) 1 6 (by decide)
  rw [h1, h2, show p + 1#64 + 1#64 = p + 2#64 from by bv_omega,
    memRegion_one_eq p, memRegion_one_eq (p + 1#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]

private theorem wc_pair_bytes (p : BitVec 64) (b0 b1 : BitVec 8) :
    (p ↦₈ b0) ∗ ((p + 1#64) ↦₈ b1) = (p ↦ₛ [b0, b1]) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]

private theorem wc_moved1 (p : BitVec 64) (pref junk : List (BitVec 8)) (cap nc : Nat)
    (hj : junk.length = cap - pref.length) (hc : pref.length ≤ cap) (hn : cap ≤ nc)
    (hnc : nc < 2 ^ 28) :
    (p ↦ₛ (pref ++ junk)) ∗ memRegion (p + BitVec.ofNat 64 cap) (nc - cap) ⊢
      (p ↦ₛ pref) ∗ memRegion (p + BitVec.ofNat 64 pref.length) (nc - pref.length) := by
  rw [pointsToBytes_append, sepConj_assoc]
  refine sepConj_mono_right ?_
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
    (a := p + BitVec.ofNat 64 pref.length) (n := cap - pref.length) hj)) ?_
  rw [← memRegion_split' (b := p + BitVec.ofNat 64 pref.length) (b' := p + BitVec.ofNat 64 cap)
    (n := cap - pref.length) (k := nc - cap) (N := nc - pref.length) (by omega) (by
      have := p.isLt; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)]
  exact Entails.refl _

private theorem wc_garb1 (off0 pOff cap : Nat) (bs : List (BitVec 8))
    (h1 : off0 ≤ pOff) (hbs : bs.length = cap) (h2 : pOff + cap ≤ 0x1000000) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ bs) ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff + cap - off0) := by
  refine Entails.trans (sepConj_mono_right (pointsToBytes_entails_memRegion_of_length
    (a := 0x244638#64 + BitVec.ofNat 64 pOff) (n := cap) hbs)) ?_
  rw [← memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 off0)
    (b' := 0x244638#64 + BitVec.ofNat 64 pOff)
    (n := pOff - off0) (k := cap) (N := pOff + cap - off0) (by omega) (by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by omega)]
  exact Entails.refl _

private theorem wc_tail1 (pOff cap len : Nat) (h : pOff + cap < 2 ^ 32) (hl : len ≤ cap) :
    memRegion (0x244638#64 + BitVec.ofNat 64 pOff + BitVec.ofNat 64 len) (cap - len) =
      memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + len)) (pOff + cap - (pOff + len)) := by
  rw [heap_at pOff len (by omega), show pOff + cap - (pOff + len) = cap - len by omega]

private theorem wc_bv_add (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem wc_bv_sub (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem wc_ult (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem wc_trunc8 (n : Nat) :
    BitVec.zeroExtend 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 16000000 in
/-- Epilogue of `with_context` from `0x23250c` to `ret`. -/
private theorem wc_epilogue (s0 s : State) (out msgp ctxp r0 r1 r2 u0 u5 v2 : BitVec 64)
    (msg ctx : List (BitVec 8)) (off0 pOff capF : Nat) (R : SepProp)
    (hpc : s.pc = 0x23250c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = s0.sp - 112#64)
    (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (2 + ctx.length))
    (hc27 : s.readReg64 (.gpr 27#5) = s0.readReg64 (.gpr 27#5))
    (hc28 : s.readReg64 (.gpr 28#5) = s0.readReg64 (.gpr 28#5))
    (hfp : s.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5))
    (hv : calleeSavedVRegs s = calleeSavedVRegs s0)
    (hpOff : off0 ≤ pOff) (hcap : 2 + ctx.length + msg.length ≤ capF)
    (hoff : pOff + capF ≤ 0x1000000) (hbud : pOff + capF ≤ off0 + wcBudget ctx.length msg.length) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) ∗
       ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s0.sp - 88#64) ↦₆₄ v2) ∗
       stackFrameAt (s0.sp - 112#64) 112 ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
         (pOff + capF - (pOff + (2 + ctx.length + msg.length))) ∗
       HeapAt (pOff + capF) ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx))
      (fun sf P_f =>
        (sf.mem ⊨ P_f ∗ R →
          sf.mem ⊨ withContextSpec.post (out, msgp, ctxp, msg, ctx, off0) s0 sf ∗ R) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  have hcode := withContext_hasCode
  simp only [WcSv]
  wp_sym_steps 11
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ⟨fun hmf => ?_, ?_, ?_⟩
  · refine Satisfies.mono (sepConj_mono_left ?_) hmf
    simp only [withContextSpec]
    refine Entails.trans ?_ (Entails.sepExists_intro capF)
    refine Entails.trans ?_ (Entails.sepExists_intro pOff)
    refine Entails.trans ?_ (Entails.sepExists_intro (pOff + capF))
    refine Entails.pure_right ⟨hpOff, by omega, hoff, hbud⟩ ?_
    rw [wc_bv_add (2 + ctx.length) msg.length (by omega)]
    sep_frame_apply entails_frame_left (wc_frame_close s0.sp u0 (BitVec.ofNat 64 capF)
      (0x244638#64 + BitVec.ofNat 64 pOff) v2 u5 (s0.readReg64 (.gpr 30#5))
      (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5))
      (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5))
      (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
    sep_entail
  · simp only [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [wp_norm, hc27, hc28, hfp, hv]

set_option maxHeartbeats 32000000 in
/-- Stage 2 of `with_context` from `0x2324e4` to `ret`: appends `msg` after `[0, |ctx|] ++ ctx`. -/
private theorem wc_stage2 (hmc : MemcpyOk) (hdr1 : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (s0 s : State) (out msgp ctxp r0 r1 r2 u0 u5 : BitVec 64)
    (msg ctx : List (BitVec 8)) (off0 pOff1 cap1 : Nat) (R : SepProp)
    (hpc : s.pc = 0x2324e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = s0.sp - 112#64)
    (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx21 : s.readReg64 (.gpr 21#5) = msgp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ctx.length)
    (hx24 : s.readReg64 (.gpr 24#5) = 0x244638#64 + BitVec.ofNat 64 pOff1)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 cap1)
    (hx26 : s.readReg64 (.gpr 26#5) = 2#64)
    (hc27 : s.readReg64 (.gpr 27#5) = s0.readReg64 (.gpr 27#5))
    (hc28 : s.readReg64 (.gpr 28#5) = s0.readReg64 (.gpr 28#5))
    (hfp : s.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5))
    (hv : calleeSavedVRegs s = calleeSavedVRegs s0)
    (hctxl : ctx.length < 256) (hmsgl : msg.length < 2 ^ 24)
    (hpOff1 : off0 ≤ pOff1) (hcap1l : 2 + ctx.length ≤ cap1) (hcap1u : cap1 ≤ 16 + ctx.length)
    (hp1u : pOff1 ≤ off0 + 8)
    (hbud : off0 + wcBudget ctx.length msg.length ≤ 0x1000000) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) ∗
       ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
       ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff1)) ∗
       ((s0.sp - 88#64) ↦₆₄ 2#64) ∗
       stackFrameAt (s0.sp - 112#64) 112 ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff1 - off0) ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff1) ↦ₛ ([0#8, BitVec.ofNat 8 ctx.length] ++ ctx)) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 pOff1 + BitVec.ofNat 64 (2 + ctx.length))
         (cap1 - (2 + ctx.length)) ∗
       HeapAt (pOff1 + cap1) ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx))
      (fun sf P_f =>
        (sf.mem ⊨ P_f ∗ R →
          sf.mem ⊨ withContextSpec.post (out, msgp, ctxp, msg, ctx, off0) s0 sf ∗ R) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  have hcode := withContext_hasCode
  let pref : List (BitVec 8) := [0#8, BitVec.ofNat 8 ctx.length] ++ ctx
  have hpref_def : pref = [0#8, BitVec.ofNat 8 ctx.length] ++ ctx := rfl
  have hplen : pref.length = 2 + ctx.length := by simp [hpref_def]; omega
  have hadd2 : 2#64 + BitVec.ofNat 64 ctx.length = BitVec.ofNat 64 (2 + ctx.length) :=
    wc_bv_add 2 ctx.length (by omega)
  have hsub1 : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (2 + ctx.length) =
      BitVec.ofNat 64 (cap1 - (2 + ctx.length)) := wc_bv_sub cap1 (2 + ctx.length) hcap1l (by omega)
  have hult1 : (BitVec.ofNat 64 (cap1 - (2 + ctx.length))).ult (BitVec.ofNat 64 msg.length) =
      decide (cap1 - (2 + ctx.length) < msg.length) := wc_ult _ _ (by omega) (by omega)
  wp_sym_steps 5
  by_cases hgrow : cap1 - (2 + ctx.length) < msg.length
  · simp only [hgrow, decide_true, ite_true]
    have hmsgnz : 0 < msg.length := by omega
    have hcap2b : rnc1 (2 + ctx.length) msg.length cap1 ≤ 32 + 2 * ctx.length + msg.length := by
      unfold rnc1; split <;> split <;> omega
    have hcap2l : 2 + ctx.length + msg.length ≤ rnc1 (2 + ctx.length) msg.length cap1 := by
      unfold rnc1; split <;> split <;> omega
    have hcap2c : cap1 ≤ rnc1 (2 + ctx.length) msg.length cap1 := by
      unfold rnc1; split <;> split <;> omega
    wp_sym_steps 6
    refine SepWP.memRegion_bytes
      (0x244638#64 + BitVec.ofNat 64 pOff1 + BitVec.ofNat 64 (2 + ctx.length))
      (cap1 - (2 + ctx.length)) (by omega)
      (F := WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) ∗
       ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
       ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff1)) ∗
       ((s0.sp - 88#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length)) ∗
       stackFrameAt (s0.sp - 112#64) 112 ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff1 - off0) ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff1) ↦ₛ pref) ∗
       HeapAt (pOff1 + cap1) ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx)) (by simp only [hpref_def, hadd2]; ac_rfl) fun junk hjunk => ?_
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr1 _ (s0.sp - 104#64) (0x244638#64 + BitVec.ofNat 64 pOff1) cap1
      (2 + ctx.length) msg.length (pOff1 + cap1) (pref ++ junk)
      (by rw [List.length_append, hplen, hjunk]; omega) (by omega) (by omega) (by omega)
      (by unfold wcBudget at *; omega)
      (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) ∗
       ((s0.sp - 88#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length)) ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff1 - off0) ∗
       (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx)) 0x232598#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [show s0.sp - 104#64 + 8#64 = s0.sp - 96#64 from by bv_omega,
        pointsToBytes_append, hplen]
      simp only [State.sp_setMem, State.sp_setPC, State.sp_setPState, State.sp_writeReg64,
        reduceCtorEq, ite_false, hsp]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simp only [wp_norm]; exact hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro s1 hpc1 hrun1 hal1 hsp1 hcs1
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
    simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [show s0.sp - 104#64 + 8#64 = s0.sp - 96#64 from by bv_omega,
      Nat.sub_self, memRegion_zero, emp_sepConj]
    let cap2 := rnc1 (2 + ctx.length) msg.length cap1
    let pOff2 := pOff1 + cap1
    wp_sym_steps 6
    refine SepWP.weaken_pre (P' :=
      memRegion (0x244638#64 + BitVec.ofNat 64 pOff2 + BitVec.ofNat 64 (2 + ctx.length)) msg.length ∗
      (msgp ↦ₛ msg) ∗
      (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) ∗
       ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 cap2) ∗
       ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff2)) ∗
       ((s0.sp - 88#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length)) ∗
       stackFrameAt (s0.sp - 112#64) 112 ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff2 - off0) ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff2) ↦ₛ pref) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff2 + (2 + ctx.length + msg.length)))
         (pOff2 + cap2 - (pOff2 + (2 + ctx.length + msg.length))) ∗
       HeapAt (pOff2 + cap2) ∗ (ctxp ↦ₛ ctx))) ?_ ?_
    · have h1 := wc_moved1 (0x244638#64 + BitVec.ofNat 64 pOff2) pref junk cap1 cap2
        (by rw [hplen]; exact hjunk) (by omega) hcap2c (by omega)
      have h2 := wc_garb1 off0 pOff1 cap1 (pref ++ junk) hpOff1
        (by rw [List.length_append, hplen, hjunk]; omega) (by unfold wcBudget at *; omega)
      rw [hplen] at h1
      rw [memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 pOff2 + BitVec.ofNat 64 (2 + ctx.length))
        (b' := 0x244638#64 + BitVec.ofNat 64 (pOff2 + (2 + ctx.length + msg.length)))
        (n := msg.length) (k := pOff2 + cap2 - (pOff2 + (2 + ctx.length + msg.length)))
        (N := cap2 - (2 + ctx.length)) (by omega) (by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by omega)] at h1
      simp only [newPtr1, State.sp_setMem, State.sp_setPC, State.sp_setPState,
        State.sp_writeReg64, reduceCtorEq, ite_false, hsp]
      have hcomb := wc_entails_pair h1 h2
      let F2 : SepProp :=
        (msgp ↦ₛ msg) ∗
        WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
          (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
          (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
          (s0.readReg64 (.gpr 19#5)) ∗
        ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 cap2) ∗
        ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff2)) ∗
        ((s0.sp - 88#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length)) ∗
        stackFrameAt (s0.sp - 112#64) 112 ∗
        (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
        HeapAt (pOff2 + cap2) ∗ (ctxp ↦ₛ ctx)
      refine Entails.trans (Entails.of_eq (Q := _ ∗ F2) ?_) (entails_frame_left hcomb (Entails.of_eq ?_))
      · dsimp only [F2, cap2, pOff2]; ac_rfl
      · dsimp only [F2, cap2, pOff2]; ac_rfl
    refine call_memcpy hmc _ (0x244638#64 + BitVec.ofNat 64 pOff2 + BitVec.ofNat 64 (2 + ctx.length))
      msgp msg (by omega) _ 0x23250c#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, hrun1]
    · unfold State.spAligned at *; simp only [wp_norm]; exact hal1
    · simp [wp_norm]
    · simp [wp_norm, newPtr1, hadd2, pOff2]
    · simp [wp_norm, c21]
    · simp [wp_norm, c20]
    intro s2 hpc2 hrun2 hal2 hsp2 hcs2 _
    obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
    simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
    refine sepWP_of_pre_eq ?_ (wc_epilogue s0 s2 out msgp ctxp r0 r1 r2 u0 u5
      (BitVec.ofNat 64 (2 + ctx.length)) msg ctx off0 pOff2 cap2 R hpc2 hrun2 hal2
      (by rw [hsp2, hsp1, hsp]) (by rw [d19, c19, hx19]) (by rw [d20, c20, hx20]) (by exact d22)
      (by rw [d27, c27, hc27]) (by rw [d28, c28, hc28]) (by rw [dfp, cfp, hfp])
      (by rw [dv, cv, hv]) (by omega) hcap2l (by unfold wcBudget at *; omega) (by unfold wcBudget at *; omega))
    rw [show wcBytes msg ctx = pref ++ msg from rfl, pointsToBytes_append, hplen]; ac_rfl
  · simp only [hgrow, decide_false, Bool.false_eq_true, ite_false]
    by_cases hmz : msg.length = 0
    · have hmnil : msg = [] := List.eq_nil_of_length_eq_zero hmz
      subst hmnil
      wp_sym_steps 1
      have hadd2' : BitVec.ofNat 64 ctx.length + 2#64 = BitVec.ofNat 64 (2 + ctx.length) := by
        rw [BitVec.add_comm]; exact hadd2
      refine sepWP_of_pre_eq ?_ (wc_epilogue s0 _ out msgp ctxp r0 r1 r2 u0 u5
        (BitVec.ofNat 64 (2 + ctx.length)) [] ctx off0 pOff1 cap1 R
        (by simp [wp_norm]) (by simp [wp_norm, hrun])
        (by unfold State.spAligned at *; simp only [wp_norm]; exact hal) (by simp [wp_norm, hsp])
        (by simp [wp_norm, hx19]) (by simp [wp_norm, hx20]) (by simp [wp_norm, hx22, hx26, hadd2'])
        (by simp [wp_norm, hc27]) (by simp [wp_norm, hc28]) (by simp [wp_norm, hfp])
        (by simp [wp_norm, hv]) hpOff1 (by omega) (by unfold wcBudget at *; omega)
        (by unfold wcBudget at *; omega))
      simp only [wcBytes, List.append_nil, List.length_nil, Nat.add_zero, hadd2]
      rw [wc_tail1 pOff1 cap1 (2 + ctx.length) (by omega) hcap1l]
    · have hmsgnz : 0 < msg.length := by omega
      have hmz_f : (BitVec.ofNat 64 msg.length == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
      wp_sym_steps 5
      refine sepWP_of_pre_eq (P' :=
        memRegion (0x244638#64 + BitVec.ofNat 64 pOff1 + BitVec.ofNat 64 (2 + ctx.length)) msg.length ∗
        (msgp ↦ₛ msg) ∗
        (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
          (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
          (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
          (s0.readReg64 (.gpr 19#5)) ∗
         ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
         ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff1)) ∗
         ((s0.sp - 88#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length)) ∗
         stackFrameAt (s0.sp - 112#64) 112 ∗
         (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff1 - off0) ∗
         ((0x244638#64 + BitVec.ofNat 64 pOff1) ↦ₛ pref) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 (pOff1 + (2 + ctx.length + msg.length)))
           (pOff1 + cap1 - (pOff1 + (2 + ctx.length + msg.length))) ∗
         HeapAt (pOff1 + cap1) ∗ (ctxp ↦ₛ ctx))) ?_ ?_
      · rw [memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 pOff1 + BitVec.ofNat 64 (2 + ctx.length))
          (b' := 0x244638#64 + BitVec.ofNat 64 (pOff1 + (2 + ctx.length + msg.length)))
          (n := msg.length) (k := pOff1 + cap1 - (pOff1 + (2 + ctx.length + msg.length)))
          (N := cap1 - (2 + ctx.length)) (by omega) (by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by omega)]
        simp only [hpref_def, hadd2]; ac_rfl
      have hadd2' : BitVec.ofNat 64 ctx.length + 2#64 = BitVec.ofNat 64 (2 + ctx.length) := by
        rw [BitVec.add_comm]; exact hadd2
      refine call_memcpy hmc _ (0x244638#64 + BitVec.ofNat 64 pOff1 + BitVec.ofNat 64 (2 + ctx.length))
        msgp msg (by omega) _ 0x23250c#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [wp_norm]
      · simp [wp_norm, hrun]
      · unfold State.spAligned at *; simp only [wp_norm]; exact hal
      · simp [wp_norm]
      · simp [wp_norm, hx24, hx22, hx26, hadd2']
      · simp [wp_norm, hx21]
      · simp [wp_norm, hx20]
      intro s2 hpc2 hrun2 hal2 hsp2 hcs2 _
      obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
      simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
      refine sepWP_of_pre_eq ?_ (wc_epilogue s0 s2 out msgp ctxp r0 r1 r2 u0 u5
        (BitVec.ofNat 64 (2 + ctx.length)) msg ctx off0 pOff1 cap1 R hpc2 hrun2 hal2
        (by rw [hsp2, hsp]) (by rw [d19, hx19]) (by rw [d20, hx20]) (by exact d22)
        (by rw [d27, hc27]) (by rw [d28, hc28]) (by rw [dfp, hfp]) (by rw [dv, hv])
        hpOff1 (by omega) (by unfold wcBudget at *; omega) (by unfold wcBudget at *; omega))
      rw [show wcBytes msg ctx = pref ++ msg from rfl, pointsToBytes_append, hplen]; ac_rfl

set_option maxHeartbeats 32000000 in
/-- `slhdsa::slh::with_context` (`0x232464`) meets `withContextSpec`. -/
theorem withContext_ok (hmc : MemcpyOk)
    (hgoU8 : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr1 : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) :
    subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, msgp, ctxp, msg, ctx, off0⟩ R s0 hpc hrun hpre hal
  simp only [withContextSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hctxl, hmsgl, hoff0, hbud⟩, hm⟩ := hpre
  rw [vec24, wc_frame_open] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨w19, w20, w21, w22, w23, w24, w25, w26, u5, w30, v2, v1, v0, u0, r0, r1, r2, hm⟩ := hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by
    simp only [WcSv]; ac_rfl : _ = ((WcSv s0.sp u0 u5 w30 w26 w25 w24 w23 w22 w21 w20 w19 ∗
      ((s0.sp - 104#64) ↦₆₄ v0) ∗ ((s0.sp - 96#64) ↦₆₄ v1) ∗ ((s0.sp - 88#64) ↦₆₄ v2) ∗
      stackFrameAt (s0.sp - 112#64) 112 ∗
      (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
      (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ HeapAt off0) ∗ R))) hm, ?_⟩
  clear hm
  have hcode := withContext_hasCode
  simp only [WcSv]
  wp_sym_steps 15
  refine sepWP_of_pre_eq (P' :=
    ((s0.sp - 104#64) ↦₆₄ 0#64) ∗ ((s0.sp - 104#64 + 8#64) ↦₆₄ 1#64) ∗ (1#64 ↦ₛ ([] : List (BitVec 8))) ∗
    HeapAt off0 ∗ stackFrameAt (s0.sp - 112#64) 112 ∗
    (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
      (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
      (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 19#5)) ∗
     ((s0.sp - 88#64) ↦₆₄ 0#64) ∗
     (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
     (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx))) ?_ ?_
  · rw [show s0.sp - 104#64 + 8#64 = s0.sp - 96#64 from by bv_omega, pointsToBytes_nil, emp_sepConj]
    simp only [WcSv, wp_norm]; ac_rfl
  refine call_goU8 hgoU8 _ (s0.sp - 104#64) 1#64 0 off0 [] rfl (by decide) hoff0
    (by dsimp only [wcBudget, ncOf1] at *; simp only [Nat.mul_zero, show ¬(8 < 0) by decide, ite_false]; omega)
    _ 0x2324a0#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [show s0.sp - 104#64 + 8#64 = s0.sp - 96#64 from by bv_omega,
    show ncOf1 0 = 8 from rfl, BitVec.add_zero, Nat.sub_zero, wc_mem8_split]
  simp only [pointsToBytes_nil, emp_sepConj, sepConj_emp, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b1 => SepWP.exists_elim fun b0 => ?_
  generalize hSF : stackFrameAt _ 112 = SF
  wp_sym_steps 11
  have hult6 : (6#64).ult (BitVec.ofNat 64 ctx.length) = decide (6 < ctx.length) :=
    wc_ult 6 ctx.length (by decide) (by omega)
  rw [hult6, wc_trunc8]
  by_cases hcg : 6 < ctx.length
  · simp only [hcg, decide_true, ite_true]
    have hctxnz : 0 < ctx.length := by omega
    have hcap1l : 2 + ctx.length ≤ rnc1 2 ctx.length 8 := by unfold rnc1; split <;> split <;> omega
    have hcap1u : rnc1 2 ctx.length 8 ≤ 16 + ctx.length := by unfold rnc1; split <;> split <;> omega
    wp_sym_steps 6
    subst hSF
    refine SepWP.memRegion_bytes (newPtr1 off0 + 2#64) 6 (by decide)
      (F := HeapAt (off0 + 8) ∗
       (newPtr1 off0 ↦₈ 0#8) ∗ ((newPtr1 off0 + 1#64) ↦₈ BitVec.ofNat 8 ctx.length) ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       ((s0.sp - 88#64) ↦₆₄ 2#64) ∗ ((s0.sp - 96#64) ↦₆₄ newPtr1 off0) ∗ ((s0.sp - 104#64) ↦₆₄ 8#64) ∗
       (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ stackFrameAt (s0.sp - 112#64) 112 ∗
       WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
         (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
         (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
         (s0.readReg64 (.gpr 19#5))) (by simp only [wp_norm]; ac_rfl) fun tail6 htail6 => ?_
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr1 _ (s0.sp - 104#64) (newPtr1 off0) 8 2 ctx.length (off0 + 8)
      ([0#8, BitVec.ofNat 8 ctx.length] ++ tail6)
      (by simp [htail6]) (by decide) (by omega) (by omega) (by unfold wcBudget at *; omega)
      (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) ∗
       ((s0.sp - 88#64) ↦₆₄ 2#64) ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx)) 0x232574#64 _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [show s0.sp - 104#64 + 8#64 = s0.sp - 96#64 from by bv_omega,
        pointsToBytes_append, show ([0#8, BitVec.ofNat 8 ctx.length]).length = 2 from rfl,
        ← wc_pair_bytes]
      simp only [State.sp_setMem, State.sp_setPC, State.sp_setPState, State.sp_writeReg64,
        reduceCtorEq, ite_false, hsp1]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun1]
    · unfold State.spAligned at *; simp only [wp_norm]; exact hal1
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, c22]
    · simp [wp_norm]
    · simp [wp_norm]
    intro s2 hpc2 hrun2 hal2 hsp2 hcs2
    obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
    simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
    rw [show s0.sp - 104#64 + 8#64 = s0.sp - 96#64 from by bv_omega,
      Nat.sub_self, memRegion_zero, emp_sepConj]
    let cap1 := rnc1 2 ctx.length 8
    wp_sym_steps 7
    refine SepWP.weaken_pre (P' :=
      memRegion (0x244638#64 + BitVec.ofNat 64 (off0 + 8) + 2#64) ctx.length ∗ (ctxp ↦ₛ ctx) ∗
      (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) ∗
       ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
       ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 (off0 + 8))) ∗
       ((s0.sp - 88#64) ↦₆₄ 2#64) ∗
       stackFrameAt (s0.sp - 112#64) 112 ∗
       (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off0 + 8 - off0) ∗
       ((0x244638#64 + BitVec.ofNat 64 (off0 + 8)) ↦ₛ [0#8, BitVec.ofNat 8 ctx.length]) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (off0 + 8) + BitVec.ofNat 64 (2 + ctx.length))
         (cap1 - (2 + ctx.length)) ∗
       HeapAt (off0 + 8 + cap1) ∗ (msgp ↦ₛ msg))) ?_ ?_
    · have h1 := wc_moved1 (0x244638#64 + BitVec.ofNat 64 (off0 + 8))
        [0#8, BitVec.ofNat 8 ctx.length] tail6 8 cap1 (by simp [htail6]) (by simp)
        (by omega) (by omega)
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1
      rw [memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 (off0 + 8) + 2#64)
        (b' := 0x244638#64 + BitVec.ofNat 64 (off0 + 8) + BitVec.ofNat 64 (2 + ctx.length))
        (n := ctx.length) (k := cap1 - (2 + ctx.length)) (N := cap1 - 2) (by omega) (by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by omega)] at h1
      have h2 := pointsToBytes_entails_memRegion_of_length (a := 0x244638#64 + BitVec.ofNat 64 off0)
        (bs := [0#8, BitVec.ofNat 8 ctx.length] ++ tail6) (n := off0 + 8 - off0)
        (by simp [htail6])
      simp only [newPtr1, State.sp_setMem, State.sp_setPC, State.sp_setPState,
        State.sp_writeReg64, reduceCtorEq, ite_false, hsp1]
      have hcomb := wc_entails_pair h1 h2
      let F1 : SepProp :=
        (ctxp ↦ₛ ctx) ∗
        WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
          (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
          (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
          (s0.readReg64 (.gpr 19#5)) ∗
        ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
        ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 (off0 + 8))) ∗
        ((s0.sp - 88#64) ↦₆₄ 2#64) ∗
        stackFrameAt (s0.sp - 112#64) 112 ∗
        (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
        HeapAt (off0 + 8 + cap1) ∗ (msgp ↦ₛ msg)
      refine Entails.trans (Entails.of_eq (Q := _ ∗ F1) ?_) (entails_frame_left hcomb (Entails.of_eq ?_))
      · dsimp only [F1, cap1]; ac_rfl
      · dsimp only [F1, cap1]; ac_rfl
    refine call_memcpy hmc _ (0x244638#64 + BitVec.ofNat 64 (off0 + 8) + 2#64) ctxp ctx (by omega) _
      0x2324e4#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, hrun2]
    · unfold State.spAligned at *; simp only [wp_norm]; exact hal2
    · simp [wp_norm]
    · simp [wp_norm, newPtr1]
    · simp [wp_norm, d23, c23]
    · simp [wp_norm, d22, c22]
    intro s3 hpc3 hrun3 hal3 hsp3 hcs3 _
    obtain ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, efp, ev⟩ := hcs3
    simp only [wp_norm] at hsp3 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 efp ev
    refine sepWP_of_pre_eq ?_ (wc_stage2 hmc hdr1 s0 s3 out msgp ctxp r0 r1 r2 u0 u5 msg ctx
      off0 (off0 + 8) cap1 R hpc3 hrun3 hal3 (by rw [hsp3, hsp2, hsp1])
      (by rw [e19, d19, c19]) (by rw [e20, d20, c20]) (by rw [e21, d21, c21])
      (by rw [e22, d22, c22]) (by rw [e24]) (by rw [e25]) (by rw [e26])
      (by rw [e27, d27, c27]) (by rw [e28, d28, c28]) (by rw [efp, dfp, cfp])
      (by rw [ev, dv, cv]) hctxl hmsgl (by omega) hcap1l hcap1u (by omega) hbud)
    rw [pointsToBytes_append, show ([0#8, BitVec.ofNat 8 ctx.length]).length = 2 from rfl]; ac_rfl
  · simp only [hcg, decide_false, Bool.false_eq_true, ite_false]
    by_cases hcz : ctx.length = 0
    · have hcnil : ctx = [] := List.eq_nil_of_length_eq_zero hcz
      subst hcnil
      wp_sym_steps 2
      subst hSF
      refine sepWP_of_pre_eq ?_ (wc_stage2 hmc hdr1 s0 _ out msgp ctxp r0 r1 r2 u0 u5 msg []
        off0 off0 8 R (by simp [wp_norm]) (by simp [wp_norm, hrun1])
        (by unfold State.spAligned at *; simp only [wp_norm]; exact hal1)
        (by simp [wp_norm, hsp1]) (by simp [wp_norm, c19]) (by simp [wp_norm, c20])
        (by simp [wp_norm, c21]) (by simp [wp_norm, c22]) (by simp [wp_norm, newPtr1])
        (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, c27]) (by simp [wp_norm, c28])
        (by simp [wp_norm, cfp]) (by simp [wp_norm, cv]) (by decide) hmsgl (by omega) (by decide)
        (by decide) (by omega) hbud)
      rw [Nat.sub_self, memRegion_zero, emp_sepConj, List.append_nil, ← wc_pair_bytes]
      simp only [newPtr1, List.length_nil, Nat.add_zero, wp_norm]; ac_rfl
    · have hctxnz : 0 < ctx.length := by omega
      have hcz_f : (BitVec.ofNat 64 ctx.length == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
      wp_sym_steps 6
      subst hSF
      refine sepWP_of_pre_eq (P' :=
        memRegion (0x244638#64 + BitVec.ofNat 64 off0 + 2#64) ctx.length ∗ (ctxp ↦ₛ ctx) ∗
        (WcSv s0.sp u0 u5 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5))
          (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5))
          (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
          (s0.readReg64 (.gpr 19#5)) ∗
         ((s0.sp - 104#64) ↦₆₄ 8#64) ∗
         ((s0.sp - 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off0)) ∗
         ((s0.sp - 88#64) ↦₆₄ 2#64) ∗
         stackFrameAt (s0.sp - 112#64) 112 ∗
         (out ↦₆₄ r0) ∗ ((out + 8#64) ↦₆₄ r1) ∗ ((out + 16#64) ↦₆₄ r2) ∗
         ((0x244638#64 + BitVec.ofNat 64 off0) ↦ₛ [0#8, BitVec.ofNat 8 ctx.length]) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0 + BitVec.ofNat 64 (2 + ctx.length))
           (8 - (2 + ctx.length)) ∗
         HeapAt (off0 + 8) ∗ (msgp ↦ₛ msg))) ?_ ?_
      · rw [memRegion_split' (b := newPtr1 off0 + 2#64)
          (b' := newPtr1 off0 + BitVec.ofNat 64 (2 + ctx.length))
          (n := ctx.length) (k := 8 - (2 + ctx.length)) (N := 6) (by omega) (by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by omega), ← wc_pair_bytes]
        simp only [newPtr1, wp_norm]; ac_rfl
      refine call_memcpy hmc _ (0x244638#64 + BitVec.ofNat 64 off0 + 2#64) ctxp ctx (by omega) _
        0x2324e4#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [wp_norm]
      · simp [wp_norm, hrun1]
      · unfold State.spAligned at *; simp only [wp_norm]; exact hal1
      · simp [wp_norm]
      · simp [wp_norm, newPtr1]
      · simp [wp_norm]
      · simp [wp_norm]
      intro s3 hpc3 hrun3 hal3 hsp3 hcs3 _
      obtain ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, efp, ev⟩ := hcs3
      simp only [wp_norm] at hsp3 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 efp ev
      refine sepWP_of_pre_eq ?_ (wc_stage2 hmc hdr1 s0 s3 out msgp ctxp r0 r1 r2 u0 u5 msg ctx
        off0 off0 8 R hpc3 hrun3 hal3 (by rw [hsp3, hsp1])
        (by rw [e19, c19]) (by rw [e20, c20]) (by rw [e21, c21]) (by rw [e22, c22])
        (by rw [e24]) (by rw [e25]) (by rw [e26])
        (by rw [e27, c27]) (by rw [e28, c28]) (by rw [efp, cfp]) (by rw [ev, cv])
        hctxl hmsgl (by omega) (by omega) (by omega) (by omega) hbud)
      rw [Nat.sub_self, memRegion_zero, emp_sepConj, pointsToBytes_append,
        show ([0#8, BitVec.ofNat 8 ctx.length]).length = 2 from rfl]
      ac_rfl

/-- Call `with_context` by its contract. -/
theorem call_withContext (h : subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec)
    (s : State) (out msgp ctxp : BitVec 64) (msg ctx : List (BitVec 8)) (off0 : Nat)
    (hctxl : ctx.length < 256) (hmsgl : msg.length < 2 ^ 24) (hoff0 : off0 < 2 ^ 32)
    (hbud : off0 + wcBudget ctx.length msg.length ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232464#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = ctxp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ctx.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      ∀ capF pOff offF : Nat,
        off0 ≤ pOff → pOff + (2 + ctx.length + msg.length) ≤ offF → offF ≤ 0x1000000 →
        offF ≤ off0 + wcBudget ctx.length msg.length →
      SepWP Harness.Text.textProg target sf
        ((out ↦₆₄ BitVec.ofNat 64 capF) ∗
         ((out + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
         ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
         ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
           (offF - (pOff + (2 + ctx.length + msg.length))) ∗
         HeapAt offF ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ stackFrameAt s.sp 224 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ HeapAt off0 ∗ stackFrameAt s.sp 224 ∗ F)
      post := by
  refine SepWP.call_subroutine_frame h (x := (out, msgp, ctxp, msg, ctx, off0)) (F := F)
    hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [withContextSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hctxl, hmsgl, hoff0, hbud⟩,
      by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [withContextSpec, satisfies_pure_sepConj] at h; exact h.1
  · intro R' code sf _ h
    simp only [withContextSpec, satisfies_pure_sepConj] at h; exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [withContextSpec, sepExists_sepConj_left]
    refine SepWP.exists_elim fun capF => SepWP.exists_elim fun pOff => SepWP.exists_elim fun offF => ?_
    rw [sepConj_assoc]
    refine SepWP.pure_elim fun ⟨h1, h2, h3, h4⟩ => ?_
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs capF pOff offF h1 h2 h3 h4)
    simp only [sepConj_assoc]

end Harness.Shake
