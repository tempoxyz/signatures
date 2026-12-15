/-
sha256_from after the zero padding (0x21a33c … 0x21a364): the length overflow checks, and a
do_reserve for the 8 length bytes when the buffer has less than 8 bytes spare.
-/
import Harness.Sha2.Sha256FromRem
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF256

arm64_proof_prelude

/-- Bytes past the live data fall back into the spare capacity. -/
theorem vb_forget (S ptr : BitVec 64) (off0 cap off : Nat) (d j : List (BitVec 8))
    (hl : d.length + j.length ≤ cap) (hc : cap < 2 ^ 62) :
    VB S off0 cap ptr off (d ++ j) ⊢ VB S off0 cap ptr off d := by
  unfold VB
  rw [pointsToBytes_append, List.length_append]
  rw [memRegion_split' (b := ptr + BitVec.ofNat 64 d.length) (n := j.length)
    (k := cap - (d.length + j.length)) (N := cap - d.length)
    (b' := ptr + BitVec.ofNat 64 d.length + BitVec.ofNat 64 j.length) (by omega) rfl (by omega)]
  rw [bv_add_nat]
  generalize ((S + 64#64) ↦₆₄ BitVec.ofNat 64 cap) = A
  generalize ((S + 72#64) ↦₆₄ ptr) = B
  generalize (ptr ↦ₛ d) = C
  generalize memRegion (ptr + BitVec.ofNat 64 d.length + BitVec.ofNat 64 j.length)
    (cap - (d.length + j.length)) = D
  generalize memRegion (newPtr1 off0) (off - off0 - cap) = E
  generalize HeapAt off = G
  refine Entails.trans (Entails.of_eq (?_ : _ = (((ptr + BitVec.ofNat 64 d.length) ↦ₛ j) ∗
      (A ∗ B ∗ C ∗ D ∗ E ∗ G))))
    (Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length rfl))
      (Entails.of_eq ?_))
  · ac_rfl
  · ac_rfl

/-- The registers v3 keeps (besides fp). -/
abbrev KV : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- 0x21a33c to 0x21a364: at least 8 bytes of spare capacity afterwards. -/
theorem v3 (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8))
    (len pre k : Nat) (w : BitVec 32) (R : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a33c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 len)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w)
    (hk : k ≤ len + pre) (hlp : len + pre < 2 ^ 61)
    (hv : VI off0 cap data.length off ptr) (hL2 : data.length ≤ 240)
    (hnext : ∀ (s' : State) (cap' off' : Nat) (ptr' : BitVec 64),
      s'.pc = 0x21a364#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (len + pre) →
      s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w →
      KeepRegs KV s s' →
      VI off0 cap' data.length off' ptr' → data.length + 8 ≤ cap' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap' ptr' off' data ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
          stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ w) ∗ ((S + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗
          R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
        stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ w) ∗ ((S + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗
        R) post := by
  have hcode := sf256_hasCode
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  subst hsp
  have hadd : BitVec.ofNat 64 len + BitVec.ofNat 64 pre = BitVec.ofNat 64 (len + pre) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsub : BitVec.ofNat 64 cap - BitVec.ofNat 64 data.length =
      BitVec.ofNat 64 (cap - data.length) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hu : (BitVec.ofNat 64 (len + pre)).ult (BitVec.ofNat 64 k) = false := by
    rw [ult_iff _ _ (by omega) (by omega)]; simp only [decide_eq_false_iff_not]; omega
  have h61 : BitVec.ofNat 64 (len + pre) >>> 61 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  unfold VB
  simp only [sepConj_assoc]
  wp_sym_steps 10
  by_cases hs : cap - data.length ≤ 7
  · have hle : (BitVec.ofNat 64 (cap - data.length)).ule 7#64 = true := by
      rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ule_iff _ _ (by omega) (by omega)]
      simpa using hs
    simp only [hle, ite_true]
    wp_sym_steps 6
    refine SepWP.memRegion_bytes (ptr + BitVec.ofNat 64 data.length) (cap - data.length)
      (by omega) (by sep_focus) ?_
    intro junk hj
    obtain ⟨nc, hnc⟩ : ∃ nc, nc = rnc1 data.length 8 cap := ⟨_, rfl⟩
    have hn1 : data.length + 8 ≤ nc := by rw [hnc]; unfold rnc1; split <;> split <;> omega
    have hn2 : 2 * cap ≤ nc := by rw [hnc]; unfold rnc1; split <;> split <;> omega
    have hn3 : nc ≤ 512 := by rw [hnc]; unfold rnc1; split <;> split <;> omega
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 64#64) ptr cap
      data.length 8 off (data ++ junk) (by simp; omega) (by omega) (by omega) (by omega)
      (by rw [← hnc]; omega)
      (memRegion (newPtr1 off0) (off - off0 - cap) ∗
        ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 36#64) ↦₃₂ w) ∗
        ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗ R) 0x21a6e4#64 target post
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [show s.sp + 64#64 + 8#64 = s.sp + 72#64 by bv_omega, pointsToBytes_append]
      simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false, HeapAt,
        sepConj_assoc]
      ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro s1 h1pc h1run h1al h1sp hcs1
    try simp only [wp_norm] at h1sp
    have k1 := KeepRegs.of_calleeSaved (rs := [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
    rw [← hnc]
    refine SepWP.weaken_pre (P' := VB s.sp off0 nc (newPtr1 off) (off + nc) data ∗
        stackFrameAt s.sp 112 ∗ (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
          ((s.sp + 36#64) ↦₃₂ w) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗ R))
      (Entails.trans (Entails.of_eq ?_) (Entails.trans (vb_grown s.sp ptr off0 cap off nc
        (data ++ junk) (by simp; omega) (by omega) v2 (by omega) v6 (stackFrameAt s.sp 112)
        (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 36#64) ↦₃₂ w) ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗ R))
        (sepConj_mono_left (vb_forget _ _ _ _ _ _ _ (by omega) (by omega))))) ?_
    · simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false, Nat.sub_self,
        memRegion_zero, emp_sepConj, sepConj_assoc]
      ac_rfl
    clear hnc
    unfold VB
    simp only [sepConj_assoc]
    wp_sym_steps 3
    refine pre_eq ?_ (hnext _ nc (off + nc) (newPtr1 off) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ⟨by omega, by omega, by omega, hn3, v5, Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩ hn1)
    · simp only [VB, HeapAt, sepConj_assoc]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, h1run]
    · unfold State.spAligned at *; simpa [wp_norm, h1sp] using hal
    · simp [wp_norm, h1sp]
    · simp [wp_norm]
    · simp only [wp_norm]; rw [k1.1 24#5 (by decide)]; simp [wp_norm]
    · simp [wp_norm]
    · refine KeepRegs.trans ?_ (KeepRegs.trans (KeepRegs.mono (by decide) k1) ?_)
      · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · have hle : (BitVec.ofNat 64 (cap - data.length)).ule 7#64 = false := by
      rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ule_iff _ _ (by omega) (by omega)]
      simpa using hs
    simp only [hle, ite_false, Bool.false_eq_true]
    refine pre_eq ?_ (hnext _ cap off ptr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨v1, v2, v3, v4, v5, v6⟩ (by omega))
    · simp only [VB, HeapAt, sepConj_assoc]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hx22]
    · simp [wp_norm]
    · simp [wp_norm, hx4]
    · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.SF256
