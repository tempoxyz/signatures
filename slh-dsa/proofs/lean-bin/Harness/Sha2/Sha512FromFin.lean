/-
sha512_from's epilogue (0x221a38 … ret): the big-endian digest of the state words written to out,
the callee-saved registers restored and the frame popped.
-/
import Harness.Sha2.Sha512FromL2
import Harness.Shake.Thash32Ok
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF
open Harness.Sha2.C512

arm64_proof_prelude

/-- One digest byte built by the SIMD byte reversal and shifts, against its specification. -/
macro "fin_byte" : tactic => `(tactic| (
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
  try simp
  try simp only [show ∀ x : BitVec 64, (pure x : Id (BitVec 64)) = x from fun _ => rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
  iterate 8 (rcases i with _ | i; · simp)
  omega))

set_option maxHeartbeats 64000000 in
/-- The epilogue on the expanded cells: each out byte is the specified state-word byte. -/
theorem fin_core (s : State) (S out : BitVec 64) (t0 t1 t2 t3 t4 t5 t6 t7 y0 y1 y2 y3 y4 y5 y6 y7
    o0 o1 o2 o3 o4 o5 o6 o7 v29 v30 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221a38#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hnext : ∀ (s' : State) (z0 z1 z2 z3 z4 z5 z6 z7 : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 d56 d57 d58 d59 d60 d61 d62 d63 : BitVec 8),
      d0 = t0.extractLsb' 56 8 → d1 = t0.extractLsb' 48 8 → d2 = t0.extractLsb' 40 8 → d3 = t0.extractLsb' 32 8 →
      d4 = t0.extractLsb' 24 8 → d5 = t0.extractLsb' 16 8 → d6 = t0.extractLsb' 8 8 → d7 = t0.extractLsb' 0 8 →
      d8 = t1.extractLsb' 56 8 → d9 = t1.extractLsb' 48 8 → d10 = t1.extractLsb' 40 8 → d11 = t1.extractLsb' 32 8 →
      d12 = t1.extractLsb' 24 8 → d13 = t1.extractLsb' 16 8 → d14 = t1.extractLsb' 8 8 → d15 = t1.extractLsb' 0 8 →
      d16 = t2.extractLsb' 56 8 → d17 = t2.extractLsb' 48 8 → d18 = t2.extractLsb' 40 8 → d19 = t2.extractLsb' 32 8 →
      d20 = t2.extractLsb' 24 8 → d21 = t2.extractLsb' 16 8 → d22 = t2.extractLsb' 8 8 → d23 = t2.extractLsb' 0 8 →
      d24 = t3.extractLsb' 56 8 → d25 = t3.extractLsb' 48 8 → d26 = t3.extractLsb' 40 8 → d27 = t3.extractLsb' 32 8 →
      d28 = t3.extractLsb' 24 8 → d29 = t3.extractLsb' 16 8 → d30 = t3.extractLsb' 8 8 → d31 = t3.extractLsb' 0 8 →
      d32 = t4.extractLsb' 56 8 → d33 = t4.extractLsb' 48 8 → d34 = t4.extractLsb' 40 8 → d35 = t4.extractLsb' 32 8 →
      d36 = t4.extractLsb' 24 8 → d37 = t4.extractLsb' 16 8 → d38 = t4.extractLsb' 8 8 → d39 = t4.extractLsb' 0 8 →
      d40 = t5.extractLsb' 56 8 → d41 = t5.extractLsb' 48 8 → d42 = t5.extractLsb' 40 8 → d43 = t5.extractLsb' 32 8 →
      d44 = t5.extractLsb' 24 8 → d45 = t5.extractLsb' 16 8 → d46 = t5.extractLsb' 8 8 → d47 = t5.extractLsb' 0 8 →
      d48 = t6.extractLsb' 56 8 → d49 = t6.extractLsb' 48 8 → d50 = t6.extractLsb' 40 8 → d51 = t6.extractLsb' 32 8 →
      d52 = t6.extractLsb' 24 8 → d53 = t6.extractLsb' 16 8 → d54 = t6.extractLsb' 8 8 → d55 = t6.extractLsb' 0 8 →
      d56 = t7.extractLsb' 56 8 → d57 = t7.extractLsb' 48 8 → d58 = t7.extractLsb' 40 8 → d59 = t7.extractLsb' 32 8 →
      d60 = t7.extractLsb' 24 8 → d61 = t7.extractLsb' 16 8 → d62 = t7.extractLsb' 8 8 → d63 = t7.extractLsb' 0 8 →
      s'.pc = v30 → s'.status = .Running → s'.spAligned = true → s'.sp = S + 272#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 29#5) = v29 → KeepRegsV [27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((S ↦₆₄ z0) ∗ ((S + 8#64) ↦₆₄ z1) ∗ ((S + 16#64) ↦₆₄ z2) ∗ ((S + 24#64) ↦₆₄ z3) ∗ ((S + 32#64) ↦₆₄ z4) ∗ ((S + 40#64) ↦₆₄ z5) ∗ ((S + 48#64) ↦₆₄ z6) ∗ ((S + 56#64) ↦₆₄ z7) ∗
         ((S + 64#64) ↦₆₄ t0) ∗ ((S + 72#64) ↦₆₄ t1) ∗ ((S + 80#64) ↦₆₄ t2) ∗ ((S + 88#64) ↦₆₄ t3) ∗ ((S + 96#64) ↦₆₄ t4) ∗ ((S + 104#64) ↦₆₄ t5) ∗ ((S + 112#64) ↦₆₄ t6) ∗ ((S + 120#64) ↦₆₄ t7) ∗
         (out ↦₈ d0) ∗ ((out + 1#64) ↦₈ d1) ∗ ((out + 2#64) ↦₈ d2) ∗ ((out + 3#64) ↦₈ d3) ∗
         ((out + 4#64) ↦₈ d4) ∗ ((out + 5#64) ↦₈ d5) ∗ ((out + 6#64) ↦₈ d6) ∗ ((out + 7#64) ↦₈ d7) ∗
         ((out + 8#64) ↦₈ d8) ∗ ((out + 9#64) ↦₈ d9) ∗ ((out + 10#64) ↦₈ d10) ∗ ((out + 11#64) ↦₈ d11) ∗
         ((out + 12#64) ↦₈ d12) ∗ ((out + 13#64) ↦₈ d13) ∗ ((out + 14#64) ↦₈ d14) ∗ ((out + 15#64) ↦₈ d15) ∗
         ((out + 16#64) ↦₈ d16) ∗ ((out + 17#64) ↦₈ d17) ∗ ((out + 18#64) ↦₈ d18) ∗ ((out + 19#64) ↦₈ d19) ∗
         ((out + 20#64) ↦₈ d20) ∗ ((out + 21#64) ↦₈ d21) ∗ ((out + 22#64) ↦₈ d22) ∗ ((out + 23#64) ↦₈ d23) ∗
         ((out + 24#64) ↦₈ d24) ∗ ((out + 25#64) ↦₈ d25) ∗ ((out + 26#64) ↦₈ d26) ∗ ((out + 27#64) ↦₈ d27) ∗
         ((out + 28#64) ↦₈ d28) ∗ ((out + 29#64) ↦₈ d29) ∗ ((out + 30#64) ↦₈ d30) ∗ ((out + 31#64) ↦₈ d31) ∗
         ((out + 32#64) ↦₈ d32) ∗ ((out + 33#64) ↦₈ d33) ∗ ((out + 34#64) ↦₈ d34) ∗ ((out + 35#64) ↦₈ d35) ∗
         ((out + 36#64) ↦₈ d36) ∗ ((out + 37#64) ↦₈ d37) ∗ ((out + 38#64) ↦₈ d38) ∗ ((out + 39#64) ↦₈ d39) ∗
         ((out + 40#64) ↦₈ d40) ∗ ((out + 41#64) ↦₈ d41) ∗ ((out + 42#64) ↦₈ d42) ∗ ((out + 43#64) ↦₈ d43) ∗
         ((out + 44#64) ↦₈ d44) ∗ ((out + 45#64) ↦₈ d45) ∗ ((out + 46#64) ↦₈ d46) ∗ ((out + 47#64) ↦₈ d47) ∗
         ((out + 48#64) ↦₈ d48) ∗ ((out + 49#64) ↦₈ d49) ∗ ((out + 50#64) ↦₈ d50) ∗ ((out + 51#64) ↦₈ d51) ∗
         ((out + 52#64) ↦₈ d52) ∗ ((out + 53#64) ↦₈ d53) ∗ ((out + 54#64) ↦₈ d54) ∗ ((out + 55#64) ↦₈ d55) ∗
         ((out + 56#64) ↦₈ d56) ∗ ((out + 57#64) ↦₈ d57) ∗ ((out + 58#64) ↦₈ d58) ∗ ((out + 59#64) ↦₈ d59) ∗
         ((out + 60#64) ↦₈ d60) ∗ ((out + 61#64) ↦₈ d61) ∗ ((out + 62#64) ↦₈ d62) ∗ ((out + 63#64) ↦₈ d63) ∗
         ((S + 192#64) ↦₆₄ v29) ∗ ((S + 200#64) ↦₆₄ v30) ∗ ((S + 208#64) ↦₆₄ v26) ∗
       ((S + 216#64) ↦₆₄ v25) ∗ ((S + 224#64) ↦₆₄ v24) ∗ ((S + 232#64) ↦₆₄ v23) ∗
       ((S + 240#64) ↦₆₄ v22) ∗ ((S + 248#64) ↦₆₄ v21) ∗ ((S + 256#64) ↦₆₄ v20) ∗
       ((S + 264#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((S ↦₆₄ y0) ∗ ((S + 8#64) ↦₆₄ y1) ∗ ((S + 16#64) ↦₆₄ y2) ∗ ((S + 24#64) ↦₆₄ y3) ∗
       ((S + 32#64) ↦₆₄ y4) ∗ ((S + 40#64) ↦₆₄ y5) ∗ ((S + 48#64) ↦₆₄ y6) ∗ ((S + 56#64) ↦₆₄ y7) ∗
       ((S + 64#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗
       (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗ ((out + 24#64) ↦₆₄ o3) ∗
       ((out + 32#64) ↦₆₄ o4) ∗ ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗
       ((out + 56#64) ↦₆₄ o7) ∗
       ((S + 192#64) ↦₆₄ v29) ∗ ((S + 200#64) ↦₆₄ v30) ∗ ((S + 208#64) ↦₆₄ v26) ∗
       ((S + 216#64) ↦₆₄ v25) ∗ ((S + 224#64) ↦₆₄ v24) ∗ ((S + 232#64) ↦₆₄ v23) ∗
       ((S + 240#64) ↦₆₄ v22) ∗ ((S + 248#64) ↦₆₄ v21) ∗ ((S + 256#64) ↦₆₄ v20) ∗
       ((S + 264#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := sf_hasCode
  subst hsp
  rw [st8]
  rw [Harness.Shake.Thash32.tword out o0, Harness.Shake.Thash32.tword (out + 8#64) o1,
    Harness.Shake.Thash32.tword (out + 16#64) o2, Harness.Shake.Thash32.tword (out + 24#64) o3,
    Harness.Shake.Thash32.tword (out + 32#64) o4, Harness.Shake.Thash32.tword (out + 40#64) o5,
    Harness.Shake.Thash32.tword (out + 48#64) o6, Harness.Shake.Thash32.tword (out + 56#64) o7]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd] at hnext ⊢
  wp_sym_steps 155
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  all_goals try fin_byte
  refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [wp_norm]


/-- The digest of eight state words, byte by byte. -/
theorem digest8 (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64) :
    digest [t0, t1, t2, t3, t4, t5, t6, t7] = [t0.extractLsb' 56 8, t0.extractLsb' 48 8, t0.extractLsb' 40 8, t0.extractLsb' 32 8, t0.extractLsb' 24 8, t0.extractLsb' 16 8, t0.extractLsb' 8 8, t0.extractLsb' 0 8, t1.extractLsb' 56 8, t1.extractLsb' 48 8, t1.extractLsb' 40 8, t1.extractLsb' 32 8, t1.extractLsb' 24 8, t1.extractLsb' 16 8, t1.extractLsb' 8 8, t1.extractLsb' 0 8, t2.extractLsb' 56 8, t2.extractLsb' 48 8, t2.extractLsb' 40 8, t2.extractLsb' 32 8, t2.extractLsb' 24 8, t2.extractLsb' 16 8, t2.extractLsb' 8 8, t2.extractLsb' 0 8, t3.extractLsb' 56 8, t3.extractLsb' 48 8, t3.extractLsb' 40 8, t3.extractLsb' 32 8, t3.extractLsb' 24 8, t3.extractLsb' 16 8, t3.extractLsb' 8 8, t3.extractLsb' 0 8, t4.extractLsb' 56 8, t4.extractLsb' 48 8, t4.extractLsb' 40 8, t4.extractLsb' 32 8, t4.extractLsb' 24 8, t4.extractLsb' 16 8, t4.extractLsb' 8 8, t4.extractLsb' 0 8, t5.extractLsb' 56 8, t5.extractLsb' 48 8, t5.extractLsb' 40 8, t5.extractLsb' 32 8, t5.extractLsb' 24 8, t5.extractLsb' 16 8, t5.extractLsb' 8 8, t5.extractLsb' 0 8, t6.extractLsb' 56 8, t6.extractLsb' 48 8, t6.extractLsb' 40 8, t6.extractLsb' 32 8, t6.extractLsb' 24 8, t6.extractLsb' 16 8, t6.extractLsb' 8 8, t6.extractLsb' 0 8, t7.extractLsb' 56 8, t7.extractLsb' 48 8, t7.extractLsb' 40 8, t7.extractLsb' 32 8, t7.extractLsb' 24 8, t7.extractLsb' 16 8, t7.extractLsb' 8 8, t7.extractLsb' 0 8] := rfl

set_option maxRecDepth 100000 in
theorem out_cells (out t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64) :
    (out ↦ₛ digest [t0, t1, t2, t3, t4, t5, t6, t7]) =
   ((out ↦₈ t0.extractLsb' 56 8) ∗ ((out + 1#64) ↦₈ t0.extractLsb' 48 8) ∗ ((out + 2#64) ↦₈ t0.extractLsb' 40 8) ∗ ((out + 3#64) ↦₈ t0.extractLsb' 32 8) ∗
    ((out + 4#64) ↦₈ t0.extractLsb' 24 8) ∗ ((out + 5#64) ↦₈ t0.extractLsb' 16 8) ∗ ((out + 6#64) ↦₈ t0.extractLsb' 8 8) ∗ ((out + 7#64) ↦₈ t0.extractLsb' 0 8) ∗
    ((out + 8#64) ↦₈ t1.extractLsb' 56 8) ∗ ((out + 9#64) ↦₈ t1.extractLsb' 48 8) ∗ ((out + 10#64) ↦₈ t1.extractLsb' 40 8) ∗ ((out + 11#64) ↦₈ t1.extractLsb' 32 8) ∗
    ((out + 12#64) ↦₈ t1.extractLsb' 24 8) ∗ ((out + 13#64) ↦₈ t1.extractLsb' 16 8) ∗ ((out + 14#64) ↦₈ t1.extractLsb' 8 8) ∗ ((out + 15#64) ↦₈ t1.extractLsb' 0 8) ∗
    ((out + 16#64) ↦₈ t2.extractLsb' 56 8) ∗ ((out + 17#64) ↦₈ t2.extractLsb' 48 8) ∗ ((out + 18#64) ↦₈ t2.extractLsb' 40 8) ∗ ((out + 19#64) ↦₈ t2.extractLsb' 32 8) ∗
    ((out + 20#64) ↦₈ t2.extractLsb' 24 8) ∗ ((out + 21#64) ↦₈ t2.extractLsb' 16 8) ∗ ((out + 22#64) ↦₈ t2.extractLsb' 8 8) ∗ ((out + 23#64) ↦₈ t2.extractLsb' 0 8) ∗
    ((out + 24#64) ↦₈ t3.extractLsb' 56 8) ∗ ((out + 25#64) ↦₈ t3.extractLsb' 48 8) ∗ ((out + 26#64) ↦₈ t3.extractLsb' 40 8) ∗ ((out + 27#64) ↦₈ t3.extractLsb' 32 8) ∗
    ((out + 28#64) ↦₈ t3.extractLsb' 24 8) ∗ ((out + 29#64) ↦₈ t3.extractLsb' 16 8) ∗ ((out + 30#64) ↦₈ t3.extractLsb' 8 8) ∗ ((out + 31#64) ↦₈ t3.extractLsb' 0 8) ∗
    ((out + 32#64) ↦₈ t4.extractLsb' 56 8) ∗ ((out + 33#64) ↦₈ t4.extractLsb' 48 8) ∗ ((out + 34#64) ↦₈ t4.extractLsb' 40 8) ∗ ((out + 35#64) ↦₈ t4.extractLsb' 32 8) ∗
    ((out + 36#64) ↦₈ t4.extractLsb' 24 8) ∗ ((out + 37#64) ↦₈ t4.extractLsb' 16 8) ∗ ((out + 38#64) ↦₈ t4.extractLsb' 8 8) ∗ ((out + 39#64) ↦₈ t4.extractLsb' 0 8) ∗
    ((out + 40#64) ↦₈ t5.extractLsb' 56 8) ∗ ((out + 41#64) ↦₈ t5.extractLsb' 48 8) ∗ ((out + 42#64) ↦₈ t5.extractLsb' 40 8) ∗ ((out + 43#64) ↦₈ t5.extractLsb' 32 8) ∗
    ((out + 44#64) ↦₈ t5.extractLsb' 24 8) ∗ ((out + 45#64) ↦₈ t5.extractLsb' 16 8) ∗ ((out + 46#64) ↦₈ t5.extractLsb' 8 8) ∗ ((out + 47#64) ↦₈ t5.extractLsb' 0 8) ∗
    ((out + 48#64) ↦₈ t6.extractLsb' 56 8) ∗ ((out + 49#64) ↦₈ t6.extractLsb' 48 8) ∗ ((out + 50#64) ↦₈ t6.extractLsb' 40 8) ∗ ((out + 51#64) ↦₈ t6.extractLsb' 32 8) ∗
    ((out + 52#64) ↦₈ t6.extractLsb' 24 8) ∗ ((out + 53#64) ↦₈ t6.extractLsb' 16 8) ∗ ((out + 54#64) ↦₈ t6.extractLsb' 8 8) ∗ ((out + 55#64) ↦₈ t6.extractLsb' 0 8) ∗
    ((out + 56#64) ↦₈ t7.extractLsb' 56 8) ∗ ((out + 57#64) ↦₈ t7.extractLsb' 48 8) ∗ ((out + 58#64) ↦₈ t7.extractLsb' 40 8) ∗ ((out + 59#64) ↦₈ t7.extractLsb' 32 8) ∗
    ((out + 60#64) ↦₈ t7.extractLsb' 24 8) ∗ ((out + 61#64) ↦₈ t7.extractLsb' 16 8) ∗ ((out + 62#64) ↦₈ t7.extractLsb' 8 8) ∗ ((out + 63#64) ↦₈ t7.extractLsb' 0 8)) := by
  rw [digest8]
  conv => lhs; rw [show out = out + BitVec.ofNat 64 0 by simp]
  simp only [pointsToBytes_cons_off, pointsToBytes_nil, sepConj_emp, Nat.reduceAdd]
  simp only [BitVec.add_zero]

theorem cells_mem (a z0 z1 z2 z3 z4 z5 z6 z7 : BitVec 64) :
    ((a ↦₆₄ z0) ∗ ((a + 8#64) ↦₆₄ z1) ∗ ((a + 16#64) ↦₆₄ z2) ∗ ((a + 24#64) ↦₆₄ z3) ∗ ((a + 32#64) ↦₆₄ z4) ∗ ((a + 40#64) ↦₆₄ z5) ∗ ((a + 48#64) ↦₆₄ z6) ∗ ((a + 56#64) ↦₆₄ z7)) ⊢ memRegion a 64 := by
  rw [mr64]
  exact Entails.sepExists_right z0 (Entails.sepExists_right z1 (Entails.sepExists_right z2
    (Entails.sepExists_right z3 (Entails.sepExists_right z4 (Entails.sepExists_right z5
    (Entails.sepExists_right z6 (Entails.sepExists_right z7 (Entails.refl _))))))))

theorem cells_mem_frame (a z0 z1 z2 z3 z4 z5 z6 z7 : BitVec 64) (Q : SepProp) :
    ((a ↦₆₄ z0) ∗ ((a + 8#64) ↦₆₄ z1) ∗ ((a + 16#64) ↦₆₄ z2) ∗ ((a + 24#64) ↦₆₄ z3) ∗ ((a + 32#64) ↦₆₄ z4) ∗ ((a + 40#64) ↦₆₄ z5) ∗ ((a + 48#64) ↦₆₄ z6) ∗ ((a + 56#64) ↦₆₄ z7) ∗ Q) ⊢ memRegion a 64 ∗ Q := by
  have h := sepConj_mono_left (Q := Q) (cells_mem a z0 z1 z2 z3 z4 z5 z6 z7)
  simpa only [sepConj_assoc] using h

set_option maxHeartbeats 64000000 in
/-- 0x221a38 to the return: the digest of the state words written to out, the callee-saved
registers restored from the frame and the frame popped. -/
theorem fin (s : State) (S out : BitVec 64) (t0 t1 t2 t3 t4 t5 t6 t7
    v29 v30 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221a38#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hnext : ∀ s' : State,
      s'.pc = v30 → s'.status = .Running → s'.spAligned = true → s'.sp = S + 272#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 29#5) = v29 → KeepRegsV [27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion S 64 ∗ ((S + 64#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗
         (out ↦ₛ digest [t0, t1, t2, t3, t4, t5, t6, t7]) ∗
         ((S + 192#64) ↦₆₄ v29) ∗ ((S + 200#64) ↦₆₄ v30) ∗ ((S + 208#64) ↦₆₄ v26) ∗
       ((S + 216#64) ↦₆₄ v25) ∗ ((S + 224#64) ↦₆₄ v24) ∗ ((S + 232#64) ↦₆₄ v23) ∗
       ((S + 240#64) ↦₆₄ v22) ∗ ((S + 248#64) ↦₆₄ v21) ∗ ((S + 256#64) ↦₆₄ v20) ∗
       ((S + 264#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion S 64 ∗ ((S + 64#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ memRegion out 64 ∗
       ((S + 192#64) ↦₆₄ v29) ∗ ((S + 200#64) ↦₆₄ v30) ∗ ((S + 208#64) ↦₆₄ v26) ∗
       ((S + 216#64) ↦₆₄ v25) ∗ ((S + 224#64) ↦₆₄ v24) ∗ ((S + 232#64) ↦₆₄ v23) ∗
       ((S + 240#64) ↦₆₄ v22) ∗ ((S + 248#64) ↦₆₄ v21) ∗ ((S + 256#64) ↦₆₄ v20) ∗
       ((S + 264#64) ↦₆₄ v19) ∗ F) post := by
  rw [mr64 S]
  refine SepWP.of_sepExists_left fun y0 => ?_
  refine SepWP.of_sepExists_left fun y1 => ?_
  refine SepWP.of_sepExists_left fun y2 => ?_
  refine SepWP.of_sepExists_left fun y3 => ?_
  refine SepWP.of_sepExists_left fun y4 => ?_
  refine SepWP.of_sepExists_left fun y5 => ?_
  refine SepWP.of_sepExists_left fun y6 => ?_
  refine SepWP.of_sepExists_left fun y7 => ?_
  refine pre_eq (P' := memRegion out 64 ∗ (((S ↦₆₄ y0) ∗ ((S + 8#64) ↦₆₄ y1) ∗ ((S + 16#64) ↦₆₄ y2) ∗ ((S + 24#64) ↦₆₄ y3) ∗ ((S + 32#64) ↦₆₄ y4) ∗ ((S + 40#64) ↦₆₄ y5) ∗ ((S + 48#64) ↦₆₄ y6) ∗ ((S + 56#64) ↦₆₄ y7)) ∗
      ((S + 64#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ ((S + 192#64) ↦₆₄ v29) ∗ ((S + 200#64) ↦₆₄ v30) ∗ ((S + 208#64) ↦₆₄ v26) ∗
       ((S + 216#64) ↦₆₄ v25) ∗ ((S + 224#64) ↦₆₄ v24) ∗ ((S + 232#64) ↦₆₄ v23) ∗
       ((S + 240#64) ↦₆₄ v22) ∗ ((S + 248#64) ↦₆₄ v21) ∗ ((S + 256#64) ↦₆₄ v20) ∗
       ((S + 264#64) ↦₆₄ v19) ∗ F)) ?_ ?_
  · generalize ((S + 64#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) = A
    generalize memRegion out 64 = B
    simp only [sepConj_assoc]
    ac_rfl
  rw [mr64 out]
  refine SepWP.of_sepExists_left fun o0 => ?_
  refine SepWP.of_sepExists_left fun o1 => ?_
  refine SepWP.of_sepExists_left fun o2 => ?_
  refine SepWP.of_sepExists_left fun o3 => ?_
  refine SepWP.of_sepExists_left fun o4 => ?_
  refine SepWP.of_sepExists_left fun o5 => ?_
  refine SepWP.of_sepExists_left fun o6 => ?_
  refine SepWP.of_sepExists_left fun o7 => ?_
  refine pre_eq (P' := (S ↦₆₄ y0) ∗ ((S + 8#64) ↦₆₄ y1) ∗ ((S + 16#64) ↦₆₄ y2) ∗ ((S + 24#64) ↦₆₄ y3) ∗ ((S + 32#64) ↦₆₄ y4) ∗ ((S + 40#64) ↦₆₄ y5) ∗ ((S + 48#64) ↦₆₄ y6) ∗ ((S + 56#64) ↦₆₄ y7) ∗
      ((S + 64#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗ ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗ ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗ ((S + 192#64) ↦₆₄ v29) ∗ ((S + 200#64) ↦₆₄ v30) ∗ ((S + 208#64) ↦₆₄ v26) ∗
       ((S + 216#64) ↦₆₄ v25) ∗ ((S + 224#64) ↦₆₄ v24) ∗ ((S + 232#64) ↦₆₄ v23) ∗
       ((S + 240#64) ↦₆₄ v22) ∗ ((S + 248#64) ↦₆₄ v21) ∗ ((S + 256#64) ↦₆₄ v20) ∗
       ((S + 264#64) ↦₆₄ v19) ∗ F) ?_ ?_
  · generalize ((S + 64#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) = A
    simp only [sepConj_assoc]
    ac_rfl
  refine fin_core s S out t0 t1 t2 t3 t4 t5 t6 t7 y0 y1 y2 y3 y4 y5 y6 y7 o0 o1 o2 o3 o4 o5 o6 o7
    v29 v30 v26 v25 v24 v23 v22 v21 v20 v19 F target post hpc hrun hal hsp hx19 ?_
  intro s' z0 z1 z2 z3 z4 z5 z6 z7 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 d56 d57 d58 d59 d60 d61 d62 d63
  intro hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23 hd24 hd25 hd26 hd27 hd28 hd29 hd30 hd31 hd32 hd33 hd34 hd35 hd36 hd37 hd38 hd39 hd40 hd41 hd42 hd43 hd44 hd45 hd46 hd47 hd48 hd49 hd50 hd51 hd52 hd53 hd54 hd55 hd56 hd57 hd58 hd59 hd60 hd61 hd62 hd63
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  subst hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23 hd24 hd25 hd26 hd27 hd28 hd29 hd30 hd31 hd32 hd33 hd34 hd35 hd36 hd37 hd38 hd39 hd40 hd41 hd42 hd43 hd44 hd45 hd46 hd47 hd48 hd49 hd50 hd51 hd52 hd53 hd54 hd55 hd56 hd57 hd58 hd59 hd60 hd61 hd62 hd63
  refine SepWP.weaken_pre ?_ (hnext s' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14)
  rw [st8, out_cells]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  exact cells_mem_frame S z0 z1 z2 z3 z4 z5 z6 z7 _

end Harness.Sha2.SF
