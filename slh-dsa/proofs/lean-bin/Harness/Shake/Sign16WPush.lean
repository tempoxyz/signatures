/-
`slh_sign_internal_with::<Shake, 16>`: append the WOTS+ chain value at `sp + 0x190` (copied to
`sp + 0x290` first) to the WOTS+ signature `Vec<u8>` at `sp + 0x178` (capacity, pointer, length),
growing it by `do_reserve` when full (`0x22aa6c` to the `memcpy` return `0x22aaa0`), and the
counter update with the branch back to the next chain or out of the loop (`0x22aaa0`).
-/
import Harness.Shake.Sign16FPush
import Harness.Shake.Sign16HLoop
import Harness.Shake.Xpk16Load
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- Sixteen bytes are two words, wherever they are stored. -/
theorem bytes_pair (bs : List (BitVec 8)) (hbs : bs.length = 16) :
    ∃ c0 c1 : BitVec 64, ∀ a : BitVec 64, (a ↦ₛ bs) = ((a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1)) := by
  match bs, hbs with
  | [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15], _ =>
    exact ⟨_, _, fun a => (Xpk16.pair_bytes a d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14
      d15).symm⟩

/-- What a WOTS+ push keeps. -/
abbrev KWQ : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 28#5]

/-- `0x22aaa0`: the chain counter and the length advance, the length is stored, and the loop
continues with the next chain or leaves for `0x22aae0`. -/
theorem wtail (s : State) (c n len : Nat) (hc : c < n) (hn : n < 2 ^ 64)
    (hl : len + 16 < 2 ^ 64) (w : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aaa0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 len)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = n then 0x22aae0#64 else 0x22a7cc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (len + 16) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (c + 1) →
      s'.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 n) ∗
         ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 (len + 16)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 n) ∗ ((s.sp + 392#64) ↦₆₄ w) ∗ F) post := by
  have hcode := sign16_hasCode
  have e1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : BitVec.ofNat 64 len + 16#64 = BitVec.ofNat 64 (len + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hiff : BitVec.ofNat 64 (c + 1) = BitVec.ofNat 64 n ↔ c + 1 = n := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · intro h; rw [h]
  by_cases h : c + 1 = n
  · have hb : (BitVec.ofNat 64 (c + 1) != BitVec.ofNat 64 n) = false := by rw [h]; simp
    wp_sym_steps 7
    refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [e2]
    · simp [wp_norm, h]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hx27, e2]
    · simp [wp_norm, h]
    · simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
      · simp [wp_norm]
      · simp [wp_norm]
  · have h' : ¬ BitVec.ofNat 64 (c + 1) = BitVec.ofNat 64 n := fun e => h (hiff.mp e)
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [e2]
    · simp [wp_norm, hx27, hx28, e1, h, h']
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hx27, e2]
    · simp [wp_norm, hx28, e1]
    · simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
      · simp [wp_norm]
      · simp [wp_norm]

set_option maxHeartbeats 80000000 in
/-- 0x22aa6c to 0x22aaa0: the chain value appended to the WOTS+ signature. -/
theorem wpush (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (off0 cap off : Nat) (data bs : List (BitVec 8)) (hbs : bs.length = 16)
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (hpv : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aa6c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = 0x22aaa0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data.length →
      s'.readReg64 (.gpr 29#5) = hpv → KeepRegsV KWQ s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 376#64) off0 cap' ptr' off' (data ++ bs) ∗
         ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 56#64) ↦₆₄ ptr') ∗
         ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 72#64) ↦₆₄ hpv) ∗
         ((s.sp + 400#64) ↦ₛ bs) ∗ ((s.sp + 656#64) ↦ₛ bs) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 376#64) off0 cap ptr off data ∗
       ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 56#64) ↦₆₄ ptr) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 72#64) ↦₆₄ hpv) ∗
       ((s.sp + 400#64) ↦ₛ bs) ∗ memRegion (s.sp + 656#64) 16 ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign16_hasCode
  obtain ⟨c0, c1, hcc⟩ := bytes_pair bs hbs
  have hv' := hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv'
  have hsub := sub_ofNat' cap data.length h1 (by omega)
  rw [hcc (s.sp + 400#64)]
  simp only [hcc (s.sp + 656#64), hcc (s.sp + 400#64)] at hnext
  rw [show (VMo (s.sp + 376#64) off0 cap ptr off data ∗
       ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 56#64) ↦₆₄ ptr) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 72#64) ↦₆₄ hpv) ∗
       (((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 400#64 + 8#64) ↦₆₄ c1)) ∗
       memRegion (s.sp + 656#64) 16 ∗ stackFrameAt s.sp 112 ∗ F) =
      (memRegion (s.sp + 656#64) 16 ∗ (VMo (s.sp + 376#64) off0 cap ptr off data ∗
       ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 56#64) ↦₆₄ ptr) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 72#64) ↦₆₄ hpv) ∗
       (((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 400#64 + 8#64) ↦₆₄ c1)) ∗
       stackFrameAt s.sp 112 ∗ F)) by ac_rfl]
  refine sepWP_region16 _ _ fun z0 z1 => ?_
  by_cases hroom : data.length + 16 ≤ cap
  · rw [vmo_room _ _ _ _ _ _ hroom (by omega)]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 7
    rw [ule15_false (cap - data.length) (by omega) (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length)
      (s.sp + 656#64) bs (by omega)
      (((s.sp + 376#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 384#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + 16)) (cap - (data.length + 16)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗
       ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 56#64) ↦₆₄ ptr) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 72#64) ↦₆₄ hpv) ∗
       ((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 408#64) ↦₆₄ c1) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22aaa0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [hbs, hcc, wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hbs]
    intro sf hpcf hrunf half hspf hcs _
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    refine sepWP_of_pre_eq ?_ (hnext sf cap ptr off (vio_put _ _ _ _ _ hv hroom) hpcf hrunf half
      hspf (by simp [c27]) (by simp [wp_norm, cfp]) ?_)
    · rw [← vmo_put _ _ _ _ _ _ _ hbs]
      simp only [hcc, wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KWQ, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c26, c28]
      · trivial
      · simp [wp_norm, cv]
  · have hfull := vio_full _ _ _ _ _ hv (by omega)
    obtain ⟨hfit', hv2, hroom2⟩ := vio_grow off0 cap off ptr (hfull ▸ hv) (by omega)
    unfold VMo
    rw [hfull, Nat.sub_self, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 7
    simp only [BitVec.sub_self, show (0#64).ule 15#64 = true from rfl, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 376#64) ptr cap cap 16 off data hfull
      (by omega) (by omega) (by omega) hfit'
      (memRegion (newPtr1 off0) (off - off0 - cap) ∗ ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 56#64) ↦₆₄ ptr) ∗ ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 72#64) ↦₆₄ hpv) ∗ ((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 408#64) ↦₆₄ c1) ∗
       ((s.sp + 656#64) ↦₆₄ c0) ∗ ((s.sp + 664#64) ↦₆₄ c1) ∗ F)
      0x22aad4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hfull]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro sf hpcf hrunf half hspf hcs
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [← hspf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 9
    have hc62 : rnc1 cap 16 cap < 2 ^ 62 := by omega
    refine SepWP.weaken_pre ?_ (call_memcpy hmc _ (newPtr1 off + BitVec.ofNat 64 cap)
      (s.sp + 656#64) bs (by omega)
      (((s.sp + 376#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap 16 cap)) ∗
       ((s.sp + 384#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (cap + 16)) (rnc1 cap 16 cap - (cap + 16)) ∗
       memRegion (newPtr1 off0) (off + rnc1 cap 16 cap - off0 - rnc1 cap 16 cap) ∗
       HeapAt (off + rnc1 cap 16 cap) ∗
       ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 56#64) ↦₆₄ newPtr1 off) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 72#64) ↦₆₄ hpv) ∗
       ((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 408#64) ↦₆₄ c1) ∗ stackFrameAt s.sp 112 ∗ F)
      0x22aaa0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · have E := vmo_grow (s.sp + 376#64) ptr off0 cap off data hfull (hfull ▸ hv)
        (((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 56#64) ↦₆₄ newPtr1 off) ∗
         ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 72#64) ↦₆₄ hpv) ∗
         ((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 408#64) ↦₆₄ c1) ∗ ((s.sp + 656#64) ↦ₛ bs) ∗
         stackFrameAt s.sp 112 ∗ F)
      rw [vmo_room _ _ _ _ _ _ (by rw [hfull]; exact hroom2) hc62, hfull] at E
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans E (Entails.of_eq ?_))
      · simp only [hcc, wp_norm, hspf, newPtr1, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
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
      (by simp [d27, hfull]) (by simp [wp_norm, dfp]) ?_)
    · rw [← vmo_put _ _ _ _ _ _ _ hbs]
      simp only [hcc, wp_norm, HeapAt, hfull, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KWQ, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c26, c28, d19, d20, d21, d22, d23,
            d24, d25, d26, d28]
      · trivial
      · simp [wp_norm, cv, dv]

end Harness.Shake.Sign16


