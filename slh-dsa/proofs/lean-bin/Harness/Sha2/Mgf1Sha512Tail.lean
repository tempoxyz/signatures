/-
mgf1_sha512's block append (0x223048 … loop head / exit): the output Vec `t` grown when fewer
than 64 bytes are spare, the 64-byte digest appended, and the counter advanced.
-/
import Harness.Sha2.Mgf1Sha512Ctr
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.Mgf
open Harness.Sha2.SF Harness.Sha2.C512

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- 0x223058: append the digest at sp+0x30 to `t`, bump the length and the counter. -/
theorem cpy (hmc : MemcpyOk) (s : State) (tptr : BitVec 64) (data blk : List (BitVec 8))
    (i cap len : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223058#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * i))
    (hx23 : s.readReg64 (.gpr 23#5) = tptr)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hd : data.length = 64 * i) (hb : blk.length = 64) (hcap : 64 * i + 64 ≤ cap)
    (hc28 : cap < 2 ^ 28) (hi : i + 1 < 2 ^ 32) (hlen : len < 2 ^ 28)
    (hnext : ∀ s' : State,
      s'.pc = (if 64 * (i + 1) < len then 0x222fc0#64 else 0x2230c0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * (i + 1)) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (i + 1) →
      KeepRegsV [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
          ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * (i + 1))) ∗ (tptr ↦ₛ (data ++ blk)) ∗
          memRegion (tptr + BitVec.ofNat 64 (64 * (i + 1))) (cap - 64 * (i + 1)) ∗
          ((s.sp + 48#64) ↦ₛ blk) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
        ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * i)) ∗ (tptr ↦ₛ data) ∗
        memRegion (tptr + BitVec.ofNat 64 (64 * i)) (cap - 64 * i) ∗
        ((s.sp + 48#64) ↦ₛ blk) ∗ F) post := by
  have hcode := Mgf_hasCode
  rw [memRegion_split_le (tptr + BitVec.ofNat 64 (64 * i)) 64 (cap - 64 * i) (by omega) (by omega)]
  wp_sym_steps 4
  refine pf (f2 (by sep_focus)) (call_memcpy_n hmc _ (tptr + BitVec.ofNat 64 (64 * i))
    (s.sp + 48#64) blk 64 hb (by omega) _ 0x223068#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx22, hx23, BitVec.add_comm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 h1pc h1run h1al h1sp hcs1 _
  simp only [wp_norm] at h1sp
  have k1 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
  have h22 : s1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * i) := by
    rw [k1.1 22#5 (by decide)]; simp [wp_norm, hx22]
  have h27 : s1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i := by
    rw [k1.1 27#5 (by decide)]; simp [wp_norm, hx27]
  have h19 : s1.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len := by
    rw [k1.1 19#5 (by decide)]; simp [wp_norm, hx19]
  have hw : BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq; simp
  have hc : (BitVec.ofNat 32 i + 1#32).ult (BitVec.ofNat 32 i) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  have h27v : BitVec.setWidth 64 (BitVec.ofNat 32 i + 1#32) = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have h22v : BitVec.ofNat 64 (64 * i) + 64#64 = BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [show 64 * (i + 1) = 64 * i + 64 by omega, BitVec.ofNat_add]
  have ha : tptr + BitVec.ofNat 64 (64 * i) + 64#64 = tptr + BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [BitVec.add_assoc, h22v]
  wp_sym_steps 4
  simp only [hw, hc, h27v, h22v, ha, ite_false, Bool.false_eq_true,
    show cap - 64 * i - 64 = cap - 64 * (i + 1) by omega]
  have hkv : KeepRegsV [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 28#5] s s1 := by
    refine KeepRegsV.trans ?_ (KeepRegsV.mono (by decide) k1.toV)
    refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  have hpre : ((s.sp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
          ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * (i + 1))) ∗ (tptr ↦ₛ (data ++ blk)) ∗
          memRegion (tptr + BitVec.ofNat 64 (64 * (i + 1))) (cap - 64 * (i + 1)) ∗
          ((s.sp + 48#64) ↦ₛ blk) ∗ F) =
      (((tptr + BitVec.ofNat 64 (64 * i)) ↦ₛ blk) ∗ ((s.sp + 48#64) ↦ₛ blk) ∗
        (s.sp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
        ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * (i + 1))) ∗ (tptr ↦ₛ data) ∗
        memRegion (tptr + BitVec.ofNat 64 (64 * (i + 1))) (cap - 64 * (i + 1)) ∗ F) := by
    rw [pointsToBytes_append, hd]; ac_rfl
  by_cases hl : 64 * (i + 1) < len
  · have hlt : (BitVec.ofNat 64 (64 * (i + 1))).ult (BitVec.ofNat 64 len) = true := by
      rw [ult_iff _ _ (by omega) (by omega)]; simpa using hl
    wp_sym_steps 2
    refine SF.pre_eq hpre (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp [wp_norm, hl]
    · simp [wp_norm, h1run]
    · unfold State.spAligned at *; simpa [wp_norm] using h1al
    · simp [wp_norm, h1sp]
    · simp [wp_norm]
    · simp [wp_norm]
    · refine KeepRegsV.trans hkv ?_
      refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · have hlt : (BitVec.ofNat 64 (64 * (i + 1))).ult (BitVec.ofNat 64 len) = false := by
      rw [ult_iff _ _ (by omega) (by omega)]; simpa using hl
    wp_sym_steps 3
    refine SF.pre_eq hpre (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp [wp_norm, hl]
    · simp [wp_norm, h1run]
    · unfold State.spAligned at *; simpa [wp_norm] using h1al
    · simp [wp_norm, h1sp]
    · simp [wp_norm]
    · simp [wp_norm]
    · refine KeepRegsV.trans hkv ?_
      refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

theorem add_any (P : SepProp) : P ⊢ P ∗ anyHeap := by
  have h := sepConj_mono_right (P := P) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

theorem grow_mr (p : BitVec 64) (a c n : Nat) (bs : List (BitVec 8)) (hbs : bs.length = c - a)
    (h1 : a ≤ c) (h3 : c ≤ n) (hn : n < 2 ^ 32) :
    ((p + BitVec.ofNat 64 a) ↦ₛ bs) ∗ memRegion (p + BitVec.ofNat 64 c) (n - c) ⊢
      memRegion (p + BitVec.ofNat 64 a) (n - a) := by
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion _ bs)) ?_
  have hb : p + BitVec.ofNat 64 c = p + BitVec.ofNat 64 a + BitVec.ofNat 64 (c - a) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  rw [hbs, hb, ← memRegion_split (p + BitVec.ofNat 64 a) (c - a) (n - c) (by omega),
    show c - a + (n - c) = n - a by omega]
  exact Entails.refl _

set_option maxHeartbeats 16000000 in
/-- 0x223048: grow `t` if fewer than 64 bytes are spare, then append the block (`cpy`). -/
theorem tail (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (tptr : BitVec 64) (data blk : List (BitVec 8))
    (i cap len off : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223048#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * i))
    (hx23 : s.readReg64 (.gpr 23#5) = tptr)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hd : data.length = 64 * i) (hb : blk.length = 64) (hcap : 64 * i ≤ cap)
    (hc28 : cap < 2 ^ 28) (hi : 64 * (i + 1) ≤ 2 ^ 26) (hlen : len < 2 ^ 28)
    (hfit : off + 2 * (64 * i + 64) ≤ 0x1000000)
    (hnext : ∀ (s' : State) (cap' : Nat) (tptr' : BitVec 64) (off' : Nat),
      s'.pc = (if 64 * (i + 1) < len then 0x222fc0#64 else 0x2230c0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64 * (i + 1)) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 23#5) = tptr' →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 28#5] s s' →
      64 * (i + 1) ≤ cap' →
      ((cap' = cap ∧ off' = off) ∨
        (cap < 64 * i + 64 ∧ 2 * cap ≤ cap' ∧ cap' ≤ 2 * (64 * i + 64) ∧ off' = off + cap')) →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦₆₄ BitVec.ofNat 64 cap') ∗ ((s.sp + 8#64) ↦₆₄ tptr') ∗
          ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * (i + 1))) ∗ (tptr' ↦ₛ (data ++ blk)) ∗
          memRegion (tptr' + BitVec.ofNat 64 (64 * (i + 1))) (cap' - 64 * (i + 1)) ∗
          ((s.sp + 48#64) ↦ₛ blk) ∗ HeapAt off' ∗ stackFrameAt s.sp 112 ∗ anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
        ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * i)) ∗ (tptr ↦ₛ data) ∗
        memRegion (tptr + BitVec.ofNat 64 (64 * i)) (cap - 64 * i) ∗
        ((s.sp + 48#64) ↦ₛ blk) ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := Mgf_hasCode
  have hsub : BitVec.ofNat 64 cap - BitVec.ofNat 64 (64 * i) = BitVec.ofNat 64 (cap - 64 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  wp_sym_steps 4
  by_cases hs : cap - 64 * i ≤ 63
  · have hle : (BitVec.ofNat 64 (cap - 64 * i)).ule 63#64 = true := by
      rw [show (63#64 : BitVec 64) = BitVec.ofNat 64 63 from rfl, ule_iff _ _ (by omega) (by omega)]
      simpa using hs
    simp only [hle, ite_true]
    wp_sym_steps 6
    refine SepWP.memRegion_bytes (tptr + BitVec.ofNat 64 (64 * i)) (cap - 64 * i)
      (by omega) (by sep_focus) fun bs hbs => ?_
    obtain ⟨nc, hnc⟩ : ∃ nc, nc = rnc1 (64 * i) 64 cap := ⟨_, rfl⟩
    have hn1 : 64 * i + 64 ≤ nc := by rw [hnc]; unfold rnc1; split <;> split <;> omega
    have hn2 : 2 * cap ≤ nc := by rw [hnc]; unfold rnc1; split <;> split <;> omega
    have hn3 : nc ≤ 2 * (64 * i + 64) := by rw [hnc]; unfold rnc1; split <;> split <;> omega
    refine SF.pre_eq ?_ (call_dr1 hdr _ s.sp tptr cap (64 * i) 64 off (data ++ bs)
      (by simp only [List.length_append, hbs, hd]; omega) hc28 (by omega) (by omega)
      (by rw [← hnc]; omega)
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * i)) ∗ ((s.sp + 48#64) ↦ₛ blk) ∗ F)
      0x2230b8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [pointsToBytes_append, hd]
      simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq, ite_false,
        sepConj_assoc]
      ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx22]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro s1 h1pc h1run h1al h1sp hcs1
    try simp only [wp_norm] at h1sp
    have k1 := KeepRegs.of_calleeSaved
      (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
    rw [← hnc]
    clear hnc
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq, ite_false,
      Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_emp]
    wp_sym_steps 2
    refine SepWP.weaken_pre ?_ (cpy hmc _ (newPtr1 off) data blk i nc len
      (HeapAt (off + nc) ∗ stackFrameAt s.sp 112 ∗ anyHeap ∗ F)
      target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hb hn1 (by omega) (by omega) hlen ?_)
    · simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq, ite_false,
        h1sp, pointsToBytes_append, hd]
      refine ent2 (by sep_focus) (grow_mr (newPtr1 off) (64 * i) cap nc bs hbs hcap (by omega)
        (by omega)) ?_
      refine ent2 (by sep_focus)
        (entails_anyHeap ((tptr ↦ₛ data) ∗ ((tptr + BitVec.ofNat 64 (64 * i)) ↦ₛ bs))) ?_
      sep_entail
    · simp [wp_norm]
    · simp [wp_norm, h1run]
    · unfold State.spAligned at *; simpa [wp_norm] using h1al
    · simp [wp_norm]
    · simp [wp_norm]
    · simp only [wp_norm]; rw [k1.1 27#5 (by decide)]; simp [wp_norm, hx27]
    · simp only [wp_norm]; rw [k1.1 19#5 (by decide)]; simp [wp_norm, hx19]
    intro s' e1 e2 e3 e4 e5 e6 hk
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq,
      ite_false, h1sp] at e4 ⊢
    refine SF.pre_eq ?_ (hnext s' nc (newPtr1 off) (off + nc) e1 e2 e3 e4 e5 e6 ?_ ?_ (by omega)
      (Or.inr ⟨by omega, hn2, hn3, rfl⟩))
    · ac_rfl
    · rw [hk.1 23#5 (by decide)]; simp [wp_norm]
    · refine KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k1.toV)
        (KeepRegsV.trans ?_ (KeepRegsV.mono (by decide) hk)))
      all_goals
        refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · have hle : (BitVec.ofNat 64 (cap - 64 * i)).ule 63#64 = false := by
      rw [show (63#64 : BitVec 64) = BitVec.ofNat 64 63 from rfl, ule_iff _ _ (by omega) (by omega)]
      simpa using hs
    simp only [hle, ite_false, Bool.false_eq_true]
    refine SF.pre_eq ?_ (cpy hmc _ tptr data blk i cap len (HeapAt off ∗ stackFrameAt s.sp 112 ∗ F)
      target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hb (by omega) hc28 (by omega) hlen ?_)
    · simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq, ite_false]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm, hx22]
    · simp [wp_norm, hx23]
    · simp [wp_norm, hx27]
    · simp [wp_norm, hx19]
    intro s' h1 h2 h3 h4 h5 h6 hk
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq,
      ite_false] at h4 ⊢
    refine SepWP.weaken_pre ?_ (hnext s' cap tptr off h1 h2 h3 h4 h5 h6 ?_ ?_ (by omega)
      (Or.inl ⟨rfl, rfl⟩))
    · refine Entails.trans (add_any _) ?_
      sep_entail
    · rw [hk.1 23#5 (by decide)]; simp [wp_norm, hx23]
    · refine KeepRegsV.trans ?_ (KeepRegsV.mono (by decide) hk)
      refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.Mgf
