/-
`wots_digits::<32>` (`0x22600c`): pushing one base-16 digit into the `Vec<u32>` at `sp + 0x18`,
growing it through `RawVec::grow_one` when full.
-/
import Harness.Shake.WDig32Code
import Harness.Shake.WDigBase
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.WDig

namespace Harness.Shake.WDig32

arm64_proof_prelude

/-- What the store leaves alone. -/
abbrev K_s (s0 s : State) : Prop :=
  KeepRegs [8#5, 19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x226050`: `bits -= 4`, store `(total >> bits) & 15` at `ptr[len]`, `len += 1`, leave at 64. -/
theorem store (s : State) (ptr w0 : BitVec 64) (w1 : BitVec 32) (bits len t : Nat)
    (hb4 : 4 ≤ bits) (hb : bits < 12) (hlen : len < 64) (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226050#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx22 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 bits)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = (if len + 1 = 64 then 0x2260a4#64 else 0x226070#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (len + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (bits - 4) →
      K_s s s' →
      SepWP Harness.Text.textProg target s'
        (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ BitVec.ofNat 32 ((t >>> (bits - 4)) % 16)) ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (len + 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ w1) ∗ ((s.sp + 40#64) ↦₆₄ w0) ∗ F) post := by
  have hcode := wdig32_hasCode
  rw [← shl2 len (by omega)]
  wp_sym_steps 8
  have hd : (t >>> (bits - 4)) % 16 < 2 ^ 32 := by omega
  rw [dig t bits ht hb4 hb, tr32 _ hd, sub4 bits hb4 hb, shl2 len (by omega), add1, beqN len 64 hlen (by decide)]
  refine hnext _ (by by_cases h : len + 1 = 64 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- `0x226050` with room in the buffer: the digit appended to the encoded `Vec`. -/
theorem push_room (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap bits t : Nat)
    (hb4 : 4 ≤ bits) (hb : bits < 12) (hlt : ds.length < cap) (hl32 : ds.length < 64)
    (hcap : cap < 2 ^ 28) (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226050#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx22 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ds.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 bits)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = (if ds.length + 1 = 64 then 0x2260a4#64 else 0x226070#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (bits - 4) →
      K_s s s' →
      SepWP Harness.Text.textProg target s'
        ((ptr ↦ₛ enc (ds ++ [(t >>> (bits - 4)) % 16])) ∗
          memRegion (ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (4 * cap - 4 * (ds.length + 1)) ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
        ((s.sp + 40#64) ↦₆₄ w0) ∗ F) post := by
  rw [memRegion_split' (n := 4) (k := 4 * cap - 4 * (ds.length + 1))
    (b' := ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (by omega) (addr4 ptr _) (by omega)]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by
      rw [show ∀ A B C D G : SepProp, A ∗ (B ∗ C) ∗ D ∗ G = B ∗ (D ∗ A ∗ C ∗ G) from by
        intro A B C D G; ac_rfl]))
    (mem4_cell _ _)) ?_
  refine SepWP.exists_elim fun w1 => ?_
  refine store s ptr w0 w1 bits ds.length t hb4 hb hl32 ht _ target post hpc hrun hal
    hx8 hx22 hx23 hx24 ?_
  intro s' hpc' hrun' hal' hsp' h22 h23 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' h22 h23 hk')
  rw [enc_snoc, pointsToBytes_append, enc_length, ← pointsTo32_eq_pointsToBytes]
  ac_rfl

/-- What `emit` leaves alone. -/
abbrev K_e (s0 s : State) : Prop :=
  KeepRegs [19#5, 22#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- `0x226044`: push one digit, growing the `Vec` first when it is full. -/
theorem emit (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap off0 g off bits t : Nat)
    (hb4 : 4 ≤ bits) (hb : bits < 12) (ht : t < 2 ^ 32) (hok : VecB ptr ds.length cap off0 g off)
    (hdk : ds.length < 64) (hheap : off0 + 1300 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226044#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx22 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ds.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 bits)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecB ptr' (ds.length + 1) cap' off0 g' off' →
      s'.pc = (if ds.length + 1 = 64 then 0x2260a4#64 else 0x226070#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (bits - 4) →
      K_e s s' →
      SepWP Harness.Text.textProg target s'
        (VM (s.sp + 24#64) ptr' (ds ++ [(t >>> (bits - 4)) % 16]) cap' off0 g' off' ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VM (s.sp + 24#64) ptr ds cap off0 g off ∗ ((s.sp + 40#64) ↦₆₄ w0) ∗
        stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := wdig32_hasCode
  obtain ⟨⟨hlc, hcb0, hoff12, hoff, hcase⟩, hcb⟩ := hok
  have hcap : cap < 2 ^ 23 := by
    rcases hcase with ⟨hc, -⟩ | ⟨-, -, ho⟩ <;> omega
  have hoff0 : off0 ≤ off := by
    rcases hcase with ⟨-, -, ho, -⟩ | ⟨-, -, ho⟩ <;> omega
  have hbeq : (BitVec.ofNat 64 ds.length == BitVec.ofNat 64 cap) = decide (ds.length = cap) := by
    by_cases h : ds.length = cap
    · rw [h]; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  simp only [VM]
  try rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 from by bv_omega]
  wp_sym_steps 3
  try rw [hbeq]
  by_cases hfull : ds.length = cap
  · try simp only [hfull, decide_true, ite_true]
    wp_sym_steps 2
    have hfit : r4 off + 4 * ncOf cap ≤ 0x1000000 := by
      unfold r4 ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (call_go hgo _ (s.sp + 24#64) ptr cap off (enc ds) (by simp [hfull])
      (by omega) (by omega) hfit
      (memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ ((s.sp + 40#64) ↦₆₄ w0) ∗ F)
      0x22609c#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt]
      try rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 from by bv_omega]
      ac_rfl
    intro sf hpcf hrunf half hspf hcsf
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
    simp only [wp_norm] at hspf c19 c22 c20 c21 c23 c24 c25 c26 c27 c28 cfp cv
    simp only [wp_norm, -reduceStackFrameAt]
    try rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 from by bv_omega]
    wp_sym_steps 2
    have hnc : cap < ncOf cap := by unfold ncOf; split <;> omega
    have hnc' : ncOf cap ≤ 2 * cap + 4 := by unfold ncOf; split <;> omega
    have hnc2 : 2 * cap ≤ ncOf cap ∧ 4 ≤ ncOf cap := by unfold ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (push_room _ (newPtr off) w0 ds (ncOf cap) bits t hb4 hb
      (by omega) hdk (by omega) ht
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (ncOf cap)) ∗ ((s.sp + 32#64) ↦₆₄ newPtr off) ∗
        (ptr ↦ₛ enc ds) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
        HeapAt (r4 off + 4 * ncOf cap) ∗ stackFrameAt s.sp 112 ∗
        memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrunf])
      (by unfold State.spAligned at *; simpa [wp_norm, hspf] using hal) (by simp [wp_norm])
      (by simp [wp_norm, c21, hx22]) (by simp [wp_norm, c23, hx23]) (by simp [wp_norm, c24, hx24]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt, hfull, hspf]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h22 h23 hk'
    have hsp2 : s'.sp = s.sp := by rw [hsp']; simp [wp_norm, hspf]
    refine SepWP.weaken_pre ?_ (hnext s' (newPtr off) (ncOf cap) (r4 off - off0)
      (r4 off + 4 * ncOf cap) ?_ hpc' hrun' hal' hsp2 ?_ h22 h23 ?_)
    · simp only [VM, List.length_append, List.length_singleton, wp_norm, -reduceStackFrameAt,
        hspf, Nat.sub_self, memRegion_zero, hfull]
      try rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 from by bv_omega]
      sep_frame_apply entails_frame_left (garbage_merge ptr ds cap off0 g off
        ⟨hlc, hcb0, hoff12, hoff, hcase⟩ hfull)
      sep_entail
    · refine ⟨⟨by omega, by omega, by unfold r4; omega, hfit, Or.inr ⟨by omega, ?_, by unfold r4; omega⟩⟩, by omega⟩
      simp only [newPtr]; congr 2; unfold r4; omega
    · rw [hk'.1 8#5 (by simp)]; simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
          simp [wp_norm, c19, c22, c20, c24, c25, c26, c27, c28]
      · rw [hk'.2.1]; simp [wp_norm, cfp]
      · rw [hk'.2.2]; simp [wp_norm, cv]
  · try simp only [hfull, decide_false, ite_false, Bool.false_eq_true]
    refine sepWP_of_pre_eq ?_ (push_room _ ptr w0 ds cap bits t hb4 hb (by omega) hdk (by omega) ht
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 32#64) ↦₆₄ ptr) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hx8])
      (by simp [wp_norm, hx22]) (by simp [wp_norm, hx23]) (by simp [wp_norm, hx24]) ?_)
    · simp only [wp_norm]; ac_rfl
    · intro s' hpc' hrun' hal' hsp' h22 h23 hk'
      refine sepWP_of_pre_eq ?_ (hnext s' ptr cap g off ⟨⟨by omega, by omega, hoff12, hoff, ?_⟩, by omega⟩ hpc' hrun' hal'
        (by rw [hsp']; simp [wp_norm]) (by rw [hk'.1 8#5 (by simp)]; simp [wp_norm, hx8]) h22 h23
        (KeepRegs.trans ?_ (KeepRegs.mono ?_ hk')))
      · simp only [VM, List.length_append, List.length_singleton, wp_norm]
        try rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 from by bv_omega]
        ac_rfl
      · rcases hcase with ⟨hc, -⟩ | h
        · omega
        · exact Or.inr h
      · refine ⟨fun r hr => ?_, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
        · simp [wp_norm]
        · simp [wp_norm]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h | h | h | h | h <;> simp [h]

end Harness.Shake.WDig32

