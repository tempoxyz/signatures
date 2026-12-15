/-
`slh_sign_internal_with::<Shake, 16>`: append sixteen bytes to the FORS signature `Vec<u8>` at
`sp + 0x1a0` (capacity, pointer, length), growing it by `do_reserve` when full.
-/
import Harness.Shake.Sign16Vec
import Harness.Shake.Sign16Code
import Harness.Shake.Vfy16Blk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem ult_true' (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x < y) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    decide_eq_true_eq]; exact h

theorem sub_ofNat' (x y : Nat) (h : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ule15_false (x : Nat) (hx : x < 2 ^ 64) (h : 16 ≤ x) :
    (BitVec.ofNat 64 x).ule 15#64 = false := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, decide_eq_false_iff_not]
  omega

theorem ule15_true (x : Nat) (hx : x < 2 ^ 64) (h : x ≤ 15) :
    (BitVec.ofNat 64 x).ule 15#64 = true := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, decide_eq_true_eq]
  omega

/-- What a push keeps. -/
abbrev KP : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 80000000 in
/-- `0x22adac` to `0x22adcc`: the FORS secret key at `sp + 0x178` appended to the signature. -/
theorem pushA (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (off0 cap off : Nat) (data bs : List (BitVec 8)) (hbs : bs.length = 16)
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22adac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx24 : s.readReg64 (.gpr 24#5) = ptr)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = 0x22adcc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
      s'.readReg64 (.gpr 24#5) = ptr' → KeepRegs KP s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 416#64) off0 cap' ptr' off' (data ++ bs) ∗
         ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 376#64) ↦ₛ bs) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 416#64) off0 cap ptr off data ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 376#64) ↦ₛ bs) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  have hv' := hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv'
  have hsub := sub_ofNat' cap data.length h1 (by omega)
  by_cases hroom : data.length + 16 ≤ cap
  · rw [vmo_room _ _ _ _ _ _ hroom (by omega)]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 4
    rw [ule15_false (cap - data.length) (by omega) (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    wp_sym_steps 4
    refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length)
      (s.sp + 376#64) bs (by omega)
      (((s.sp + 416#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 424#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + 16)) (cap - (data.length + 16)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22adcc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [hbs, wp_norm, HeapAt]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hx22, hx24]
    · simp [wp_norm]
    · simp [wp_norm, hbs]
    intro sf hpcf hrunf half hspf hcs _
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    refine sepWP_of_pre_eq ?_ (hnext sf cap ptr off (vio_put _ _ _ _ _ hv hroom) hpcf hrunf half
      hspf (by rw [c22, hx22]) (by rw [c24, hx24]) ?_)
    · rw [← vmo_put _ _ _ _ _ _ _ hbs]
      simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c23, c25, c26, c27, c28]
      · simp [wp_norm, cfp]
      · simp [wp_norm, cv]
  · have hfull := vio_full _ _ _ _ _ hv (by omega)
    obtain ⟨hfit', hv2, hroom2⟩ := vio_grow off0 cap off ptr (hfull ▸ hv) (by omega)
    unfold VMo
    rw [hfull, Nat.sub_self, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 4
    simp only [BitVec.sub_self, show (0#64).ule 15#64 = true from rfl, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 416#64) ptr cap cap 16 off data hfull
      (by omega) (by omega) (by omega) hfit'
      (memRegion (newPtr1 off0) (off - off0 - cap) ∗ ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 376#64) ↦ₛ bs) ∗ F)
      0x22ae7c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx22, hfull]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro sf hpcf hrunf half hspf hcs
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [← hspf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 6
    have hc62 : rnc1 cap 16 cap < 2 ^ 62 := by omega
    refine SepWP.weaken_pre ?_ (call_memcpy hmc _ (newPtr1 off + BitVec.ofNat 64 cap)
      (s.sp + 376#64) bs (by omega)
      (((s.sp + 416#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap 16 cap)) ∗
       ((s.sp + 424#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (cap + 16)) (rnc1 cap 16 cap - (cap + 16)) ∗
       memRegion (newPtr1 off0) (off + rnc1 cap 16 cap - off0 - rnc1 cap 16 cap) ∗
       HeapAt (off + rnc1 cap 16 cap) ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22adcc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · have E := vmo_grow (s.sp + 416#64) ptr off0 cap off data hfull (hfull ▸ hv)
        (((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 376#64) ↦ₛ bs) ∗
         stackFrameAt s.sp 112 ∗ F)
      rw [vmo_room _ _ _ _ _ _ (by rw [hfull]; exact hroom2) hc62, hfull] at E
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans E (Entails.of_eq ?_))
      · simp only [wp_norm, hspf, newPtr1, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
      · simp only [wp_norm, hspf, hbs]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrunf]
    · unfold State.spAligned at *; simpa [wp_norm] using half
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hspf]
    · simp [wp_norm, hbs]
    intro sf2 hpc2 hrun2 hal2 hsp2 hcs2 _
    obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
    simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
    have hv3 := vio_put _ _ _ _ _ hv2 hroom2
    rw [← hfull] at hv3
    refine sepWP_of_pre_eq ?_ (hnext sf2 _ _ _ hv3 hpc2 hrun2 hal2 (by rw [hsp2, hspf])
      (by rw [d22, hfull]) (by rw [d24]) ?_)
    · rw [← vmo_put _ _ _ _ _ _ _ hbs]
      simp only [wp_norm, HeapAt, hfull, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c23, c25, c26, c27, c28, d19, d20, d21, d23, d25, d26,
            d27, d28]
      · simp [wp_norm, cfp, dfp]
      · simp [wp_norm, cv, dv]

set_option maxHeartbeats 80000000 in
/-- `0x22ae08` to `0x22ae2c`: the FORS authentication node at `sp + 0x290` appended to the
signature. -/
theorem pushB (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (off0 cap off : Nat) (data bs : List (BitVec 8)) (hbs : bs.length = 16)
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ae08#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = 0x22ae2c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
      s'.readReg64 (.gpr 24#5) = ptr' → KeepRegs KP s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 416#64) off0 cap' ptr' off' (data ++ bs) ∗
         ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 656#64) ↦ₛ bs) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 416#64) off0 cap ptr off data ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 656#64) ↦ₛ bs) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  have hv' := hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv'
  have hsub := sub_ofNat' cap data.length h1 (by omega)
  by_cases hroom : data.length + 16 ≤ cap
  · rw [vmo_room _ _ _ _ _ _ hroom (by omega)]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 4
    rw [ule15_false (cap - data.length) (by omega) (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    wp_sym_steps 5
    refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length)
      (s.sp + 656#64) bs (by omega)
      (((s.sp + 416#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 424#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + 16)) (cap - (data.length + 16)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22ae2c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [hbs, wp_norm, HeapAt]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hx22]
    · simp [wp_norm]
    · simp [wp_norm, hbs]
    intro sf hpcf hrunf half hspf hcs _
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    refine sepWP_of_pre_eq ?_ (hnext sf cap ptr off (vio_put _ _ _ _ _ hv hroom) hpcf hrunf half
      hspf (by rw [c22, hx22]) (by simp [c24]) ?_)
    · rw [← vmo_put _ _ _ _ _ _ _ hbs]
      simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c23, c25, c26, c27, c28]
      · simp [wp_norm, cfp]
      · simp [wp_norm, cv]
  · have hfull := vio_full _ _ _ _ _ hv (by omega)
    obtain ⟨hfit', hv2, hroom2⟩ := vio_grow off0 cap off ptr (hfull ▸ hv) (by omega)
    unfold VMo
    rw [hfull, Nat.sub_self, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 4
    simp only [BitVec.sub_self, show (0#64).ule 15#64 = true from rfl, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 416#64) ptr cap cap 16 off data hfull
      (by omega) (by omega) (by omega) hfit'
      (memRegion (newPtr1 off0) (off - off0 - cap) ∗ ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 656#64) ↦ₛ bs) ∗ F)
      0x22ae5c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx22, hfull]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro sf hpcf hrunf half hspf hcs
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [← hspf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 7
    have hc62 : rnc1 cap 16 cap < 2 ^ 62 := by omega
    refine SepWP.weaken_pre ?_ (call_memcpy hmc _ (newPtr1 off + BitVec.ofNat 64 cap)
      (s.sp + 656#64) bs (by omega)
      (((s.sp + 416#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap 16 cap)) ∗
       ((s.sp + 424#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (cap + 16)) (rnc1 cap 16 cap - (cap + 16)) ∗
       memRegion (newPtr1 off0) (off + rnc1 cap 16 cap - off0 - rnc1 cap 16 cap) ∗
       HeapAt (off + rnc1 cap 16 cap) ∗
       ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22ae2c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · have E := vmo_grow (s.sp + 416#64) ptr off0 cap off data hfull (hfull ▸ hv)
        (((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 656#64) ↦ₛ bs) ∗
         stackFrameAt s.sp 112 ∗ F)
      rw [vmo_room _ _ _ _ _ _ (by rw [hfull]; exact hroom2) hc62, hfull] at E
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans E (Entails.of_eq ?_))
      · simp only [wp_norm, hspf, newPtr1, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
      · simp only [wp_norm, hspf, hbs]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrunf]
    · unfold State.spAligned at *; simpa [wp_norm] using half
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hspf]
    · simp [wp_norm, hbs]
    intro sf2 hpc2 hrun2 hal2 hsp2 hcs2 _
    obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
    simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
    have hv3 := vio_put _ _ _ _ _ hv2 hroom2
    rw [← hfull] at hv3
    refine sepWP_of_pre_eq ?_ (hnext sf2 _ _ _ hv3 hpc2 hrun2 hal2 (by rw [hsp2, hspf])
      (by simp [d22, hfull]) (by simp [d24]) ?_)
    · rw [← vmo_put _ _ _ _ _ _ _ hbs]
      simp only [wp_norm, HeapAt, hfull, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c23, c25, c26, c27, c28, d19, d20, d21, d23, d25, d26,
            d27, d28]
      · simp [wp_norm, cfp, dfp]
      · simp [wp_norm, cv, dv]

end Harness.Shake.Sign16
