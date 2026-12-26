/-
`slh_sign_internal::<16>`: append the FORS secret key to the signature `Vec<u8>`, growing it by
`do_reserve` when full (`0x227de8` to `0x227e8c`).
-/
import Harness.Shake.Sig16FSt
import Harness.Shake.Sig16Vec
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Alloc

namespace Harness.Shake.Sig16

arm64_proof_prelude

theorem ult_true (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x < y) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    decide_eq_true_eq]; exact h

theorem sub_ofNat (x y : Nat) (h : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- What the push keeps. -/
abbrev KS3 : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 27#5]

set_option maxHeartbeats 80000000 in
/-- `0x227de8` to `0x227e8c`: the FORS secret key (the lanes at `sp + 0x2b0`) appended to the
signature `Vec<u8>`, after `do_reserve` if it is full. -/
theorem skpush (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 doReserve1Spec) (s : State)
    (ptr l0 l1 : BitVec 64) (off0 cap off a : Nat) (data : List (BitVec 8)) (ha : a < 2 ^ 32)
    (hv : VInv off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227de8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 data.length)
    (hx25 : s.readReg64 (.gpr 25#5) = ptr) (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VInv off0 cap' (data.length + 16) off' ptr' →
      s'.pc = 0x227e8c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = 0#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (data.length + 16) →
      s'.readReg64 (.gpr 25#5) = ptr' → s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 a →
      KeepRegs KS3 s s' →
      SepWP Harness.Text.textProg target s'
        (VM s.sp off0 cap' ptr' off' (data ++ (unpack64 l0 ++ unpack64 l1)) ∗
         ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16)) ∗ ((s.sp + 688#64) ↦₆₄ l0) ∗
         ((s.sp + 696#64) ↦₆₄ l1) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VM s.sp off0 cap ptr off data ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 688#64) ↦₆₄ l0) ∗ ((s.sp + 696#64) ↦₆₄ l1) ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sig16_hasCode
  have hv' := hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv'
  have hsub := sub_ofNat cap data.length h1 (by omega)
  have hbs : (unpack64 l0 ++ unpack64 l1).length = 16 := by simp [unpack64]
  by_cases hroom : data.length + 16 ≤ cap
  · rw [vm_room _ _ _ _ _ _ hroom (by omega)]
    simp only [sepConj_assoc]
    wp_sym_steps 6
    try rw [hsub]
    rw [Vfy16.ult_false (cap - data.length) 16 (by omega) (by omega) (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    refine sepWP_of_pre_eq ?_ (skput _ ptr l0 l1 (BitVec.ofNat 64 data.length) data.length a ha
      (((s.sp + 408#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 416#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + 16)) (cap - (data.length + 16)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗ ((s.sp + 688#64) ↦₆₄ l0) ∗
       ((s.sp + 696#64) ↦₆₄ l1) ∗ stackFrameAt s.sp 112 ∗ F)
      target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, HeapAt]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm, hx24]
    · simp [wp_norm, hx25]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx27]
    intro s' hpc' hrun' hal' hsp' h19 h24 h28 hk
    have hsp : s'.sp = s.sp := by simpa [wp_norm] using hsp'
    refine sepWP_of_pre_eq ?_ (hnext s' cap ptr off (vinv_put _ _ _ _ _ hv hroom) hpc' hrun' hal'
      hsp h19 h24 ?_ h28 ?_)
    · rw [← vm_put _ _ _ _ _ _ _ hbs]
      simp only [wp_norm]; ac_rfl
    · rw [hk.1 25#5 (by decide)]; simp [wp_norm, hx25]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KS3, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h <;> subst h <;> rw [hk.1 _ (by decide)] <;> simp [wp_norm]
      · rw [hk.2.1]; simp [wp_norm]
      · rw [hk.2.2]; simp [wp_norm]
  · have hfull := vinv_full _ _ _ _ _ hv (by omega)
    obtain ⟨hfit', hv2, hroom2⟩ := vinv_grow off0 cap off ptr (hfull ▸ hv) (by omega)
    unfold VM
    rw [hfull, Nat.sub_self, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    wp_sym_steps 6
    simp only [BitVec.sub_self, show (0#64).ult 16#64 = true from rfl, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 408#64) ptr cap cap 16 off data hfull
      (by omega) (by omega) (by omega) hfit'
      (memRegion (newPtr1 off0) (off - off0 - cap) ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 688#64) ↦₆₄ l0) ∗ ((s.sp + 696#64) ↦₆₄ l1) ∗ F)
      0x227f28#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx24, hfull]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro sf hpcf hrunf half hspf hcs
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [← hspf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 2
    have hc62 : rnc1 cap 16 cap < 2 ^ 62 := by omega
    refine SepWP.weaken_pre ?_ (skput _ (newPtr1 off) l0 l1 (BitVec.ofNat 64 cap) cap a ha
      (((s.sp + 408#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap 16 cap)) ∗ ((s.sp + 416#64) ↦₆₄ newPtr1 off) ∗
       (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (cap + 16)) (rnc1 cap 16 cap - (cap + 16)) ∗
       memRegion (newPtr1 off0) (off + rnc1 cap 16 cap - off0 - rnc1 cap 16 cap) ∗
       HeapAt (off + rnc1 cap 16 cap) ∗ ((s.sp + 688#64) ↦₆₄ l0) ∗
       ((s.sp + 696#64) ↦₆₄ l1) ∗ stackFrameAt s.sp 112 ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrunf])
      (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm])
      (by simp [wp_norm]) (by simp [wp_norm, c26]) (by simp [wp_norm, c28])
      (by simp [wp_norm, c27, hx27]) ?_)
    · have E := vm_grow s.sp ptr off0 cap off data hfull (hfull ▸ hv)
        (((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 688#64) ↦₆₄ l0) ∗
         ((s.sp + 696#64) ↦₆₄ l1) ∗ stackFrameAt s.sp 112 ∗ F)
      rw [vm_room _ _ _ _ _ _ (by rw [hfull]; exact hroom2) hc62, hfull] at E
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans E (Entails.of_eq ?_))
      · simp only [wp_norm, hspf, newPtr1, BitVec.add_assoc]; ac_rfl
      · simp only [wp_norm, hspf]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h19 h24 h28 hk
    have hsp : s'.sp = s.sp := by simpa [wp_norm, hspf] using hsp'
    have hv3 := vinv_put _ _ _ _ _ hv2 hroom2
    rw [← hfull] at hv3 h24
    refine sepWP_of_pre_eq ?_ (hnext s' _ _ _ hv3 hpc' hrun' hal' hsp h19 h24 ?_ h28 ?_)
    · rw [← vm_put _ _ _ _ _ _ _ hbs]
      simp only [wp_norm, hspf, hfull]; ac_rfl
    · rw [hk.1 25#5 (by decide)]; simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KS3, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h <;> subst h <;> rw [hk.1 _ (by decide)] <;>
          simp [wp_norm, c20, c21, c22, c23, c27]
      · rw [hk.2.1]; simp [wp_norm, cfp]
      · rw [hk.2.2]; simp [wp_norm, cv]

end Harness.Shake.Sig16
