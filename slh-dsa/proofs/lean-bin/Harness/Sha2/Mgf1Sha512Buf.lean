/-
mgf1_sha512's per-block message buffer (0x222fc0 … 0x22300c): a fresh Vec<u8> at sp+0x18
reserved for the seed, the seed copied in, and room for the four counter bytes.
-/
import Harness.Sha2.Sha512FromOk
import Harness.Sha2.Mgf1Sha512Code
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.Mgf
open Harness.Sha2.SF

arm64_proof_prelude

theorem mr24 (a : BitVec 64) :
    memRegion a 24 = ∃∗ c0, ∃∗ c1, ∃∗ c2,
      (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) := by
  rw [memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells24 (a c0 c1 c2 : BitVec 64) :
    ((a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2)) ⊢ memRegion a 24 := by
  rw [mr24]
  exact Entails.sepExists_right c0 (Entails.sepExists_right c1 (Entails.sepExists_right c2
    (Entails.refl _)))

theorem drop_r (P Q : SepProp) : P ∗ Q ⊢ P ∗ anyHeap :=
  sepConj_mono_right (entails_anyHeap Q)

theorem ent1 {P A C F Q : SepProp} (hP : P = A ∗ F) (h : A ⊢ C) (hQ : C ∗ F ⊢ Q) : P ⊢ Q := by
  rw [hP]; exact Entails.trans (sepConj_mono_left h) hQ

theorem ent2 {P A B C F Q : SepProp} (hP : P = (A ∗ B) ∗ F) (h : A ∗ B ⊢ C) (hQ : C ∗ F ⊢ Q) :
    P ⊢ Q := by
  rw [hP]; exact Entails.trans (sepConj_mono_left h) hQ

theorem tail4 (p : BitVec 64) (sl nc n2 : Nat) (bs : List (BitVec 8)) (hbs : bs.length = nc - sl)
    (h1 : sl ≤ nc) (h2 : sl + 4 ≤ n2) (h3 : nc ≤ n2) (hn2 : n2 < 2 ^ 32) :
    ((p + BitVec.ofNat 64 sl) ↦ₛ bs) ∗ memRegion (p + BitVec.ofNat 64 nc) (n2 - nc) ⊢
      memRegion (p + BitVec.ofNat 64 sl) 4 ∗ anyHeap := by
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion _ bs)) ?_
  have hb : p + BitVec.ofNat 64 nc = p + BitVec.ofNat 64 sl + BitVec.ofNat 64 (nc - sl) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  rw [hbs, hb, ← memRegion_split (p + BitVec.ofNat 64 sl) (nc - sl) (n2 - nc) (by omega), show nc - sl + (n2 - nc) = n2 - sl by omega,
    memRegion_split_le (p + BitVec.ofNat 64 sl) 4 (n2 - sl) (by omega) (by omega)]
  exact drop_r _ _

theorem cells24f (a b c c0 c1 c2 : BitVec 64) (Q : SepProp) (hb : b = a + 8#64)
    (hc : c = a + 16#64) :
    ((a ↦₆₄ c0) ∗ (b ↦₆₄ c1) ∗ (c ↦₆₄ c2) ∗ Q) ⊢ memRegion a 24 ∗ Q := by
  subst hb hc
  have h := sepConj_mono_left (Q := Q) (cells24 a c0 c1 c2)
  simpa only [sepConj_assoc] using h

theorem pf {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop}
    (hP : P = P') (h : SepWP prog target_pc s P' post) :
    SepWP prog target_pc s P post := by
  rw [hP]; exact h

theorem f2 {P A B F : SepProp} (h : P = (A ∗ B) ∗ F) : P = A ∗ B ∗ F := by
  rw [h, sepConj_assoc]

theorem f3 {P A B C F : SepProp} (h : P = (A ∗ B ∗ C) ∗ F) : P = A ∗ B ∗ C ∗ F := by
  rw [h]; simp only [sepConj_assoc]

set_option maxHeartbeats 16000000 in
theorem buf (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (seedp : BitVec 64) (seed : List (BitVec 8)) (off : Nat) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222fc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 seed.length)
    (hx21 : s.readReg64 (.gpr 21#5) = seedp) (hx28 : s.readReg64 (.gpr 28#5) = 1#64)
    (hsl : seed.length < 2 ^ 24) (hfit : off + 3 * seed.length + 24 ≤ 0x1000000)
    (hnext : ∀ (s' : State) (bp : BitVec 64) (off' : Nat),
      s'.pc = 0x22300c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = bp → s'.readReg64 (.gpr 1#5) = BitVec.ofNat 64 seed.length →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s s' →
      off ≤ off' → off' ≤ off + 3 * seed.length + 24 →
      SepWP Harness.Text.textProg target s'
        ((bp ↦ₛ seed) ∗ memRegion (bp + BitVec.ofNat 64 seed.length) 4 ∗
          memRegion (s.sp + 24#64) 24 ∗ (seedp ↦ₛ seed) ∗ HeapAt off' ∗
          stackFrameAt s.sp 112 ∗ anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 24#64) 24 ∗ (seedp ↦ₛ seed) ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F)
      post := by
  have hcode := Mgf_hasCode
  rw [mr24]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun c0 => SepWP.exists_elim fun c1 => SepWP.exists_elim fun c2 => ?_
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 8
  obtain ⟨nc, hnc⟩ : ∃ nc, nc = rnc1 0 seed.length 0 := ⟨_, rfl⟩
  have hn1 : seed.length ≤ nc := by rw [hnc]; unfold rnc1; split <;> split <;> omega
  have hn2 : nc ≤ seed.length + 8 := by rw [hnc]; unfold rnc1; split <;> split <;> omega
  have hn3 : 8 ≤ nc := by rw [hnc]; unfold rnc1; split <;> split <;> omega
  refine SF.pre_eq ?_ (call_dr1 hdr _ (s.sp + 24#64) 1#64 0 0 seed.length off [] rfl (by decide)
    (by omega) (by omega) (by rw [← hnc]; omega)
    (((s.sp + 40#64) ↦₆₄ 0#64) ∗ (seedp ↦ₛ seed) ∗ F) 0x222fe0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 by bv_omega]
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, reduceCtorEq, ite_false,
      HeapAt, pointsToBytes_nil, emp_sepConj, sepConj_assoc]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx20]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 h1pc h1run h1al h1sp hcs1
  try simp only [wp_norm] at h1sp
  have k1 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
  rw [← hnc]
  clear hnc
  rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 by bv_omega]
  simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, reduceCtorEq, ite_false,
    pointsToBytes_nil, emp_sepConj, Nat.sub_self, Nat.sub_zero, memRegion_zero, BitVec.add_zero]
  rw [memRegion_split_le (newPtr1 off) seed.length nc hn1 (by omega)]
  wp_sym_steps 5
  refine pf (f2 (by sep_focus)) (call_memcpy_n hmc _ (newPtr1 off) seedp seed seed.length rfl
    (by omega) _ 0x222ff4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm, h1pc]
  · simp [wp_norm, h1run]
  · unfold State.spAligned at *; simpa [wp_norm] using h1al
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [k1.1 21#5 (by decide)]; simp [wp_norm, hx21]
  · simp only [wp_norm]; rw [k1.1 20#5 (by decide)]; simp [wp_norm, hx20]
  intro s2 h2pc h2run h2al h2sp hcs2 _
  simp only [wp_norm] at h2sp
  rw [h1sp] at h2sp
  have k2 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs2
  have h20 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 seed.length := by
    rw [k2.1 20#5 (by decide)]; simp only [wp_norm]; rw [k1.1 20#5 (by decide)]
    simp [wp_norm, hx20]
  have h29 : s2.readReg64 (.gpr 29#5) = 0#64 := by
    have := k2.2.1; simp only [wp_norm] at this ⊢; simpa using this
  have hsub : BitVec.ofNat 64 nc - BitVec.ofNat 64 seed.length =
      BitVec.ofNat 64 (nc - seed.length) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  wp_sym_steps 6
  by_cases hs : nc - seed.length ≤ 3
  · have hle : (BitVec.ofNat 64 (nc - seed.length)).ule 3#64 = true := by
      rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ule_iff _ _ (by omega) (by omega)]
      simpa using hs
    simp only [hle, ite_true]
    wp_sym_steps 5
    refine SepWP.memRegion_bytes (newPtr1 off + BitVec.ofNat 64 seed.length) (nc - seed.length)
      (by omega) (by sep_focus) fun bs hbs => ?_
    obtain ⟨n2, hn2e⟩ : ∃ n2, n2 = rnc1 seed.length 4 nc := ⟨_, rfl⟩
    have hn2v : n2 = 2 * nc := by rw [hn2e]; unfold rnc1; split <;> split <;> omega
    refine SF.pre_eq ?_ (call_dr1 hdr _ (s.sp + 24#64) (newPtr1 off) nc seed.length 4 (off + nc)
      (seed ++ bs) (by simp only [List.length_append, hbs]; omega) (by omega) (by omega) (by omega)
      (by rw [← hn2e]; omega)
      (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 seed.length) ∗ (seedp ↦ₛ seed) ∗ F) 0x223098#64 target
      post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [pointsToBytes_append, show s.sp + 24#64 + 8#64 = s.sp + 32#64 by bv_omega]
      simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, State.sp_setPState, h2sp,
        sepConj_assoc]
      ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, h2run]
    · unfold State.spAligned at *; simpa [wp_norm] using h2al
    · simp [wp_norm]
    · simp [wp_norm, h2sp]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro s3 h3pc h3run h3al h3sp hcs3
    try simp only [wp_norm] at h3sp
    rw [h2sp] at h3sp
    have k3 := KeepRegs.of_calleeSaved
      (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs3
    rw [← hn2e]
    clear hn2e
    rw [show s.sp + 24#64 + 8#64 = s.sp + 32#64 by bv_omega]
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, State.sp_setPState, h2sp,
      reduceCtorEq, ite_false, Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_emp]
    wp_sym_steps 2
    refine SepWP.weaken_pre ?_ (hnext _ (newPtr1 (off + nc)) (off + nc + n2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega))
    · rw [pointsToBytes_append]
      refine ent2 (by sep_focus) (tail4 (newPtr1 (off + nc)) seed.length nc n2 bs hbs hn1 (by omega)
        (by omega) (by omega)) ?_
      refine ent2 (by sep_focus) (entails_anyHeap ((newPtr1 off ↦ₛ (seed ++ bs)) ∗ anyHeap)) ?_
      refine Entails.trans (Entails.of_eq (f3 (A := (s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 n2)
        (B := (s.sp + 32#64) ↦₆₄ newPtr1 (off + nc))
        (C := (s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 seed.length) (by sep_focus))) ?_
      refine Entails.trans (cells24f _ _ _ _ _ _ _ (by bv_omega) (by bv_omega)) ?_
      sep_entail
    · simp [wp_norm]
    · simp [wp_norm, h3run]
    · unfold State.spAligned at *; simpa [wp_norm] using h3al
    · simp [wp_norm, h3sp]
    · simp [wp_norm]
    · simp [wp_norm]
    · refine KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k1.toV)
        (KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k2.toV)
        (KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k3.toV) ?_)))))
      all_goals
        refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · have hle : (BitVec.ofNat 64 (nc - seed.length)).ule 3#64 = false := by
      rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ule_iff _ _ (by omega) (by omega)]
      simpa using hs
    simp only [hle, ite_false, Bool.false_eq_true]
    rw [memRegion_split_le (newPtr1 off + BitVec.ofNat 64 seed.length) 4 (nc - seed.length)
      (by omega) (by omega)]
    refine SepWP.weaken_pre ?_ (hnext _ (newPtr1 off) (off + nc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
      (by omega))
    · refine ent1 (by sep_focus) (entails_anyHeap (memRegion
        (newPtr1 off + BitVec.ofNat 64 seed.length + 4#64) (nc - seed.length - 4))) ?_
      refine Entails.trans (Entails.of_eq (f3 (A := (s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 nc)
        (B := (s.sp + 32#64) ↦₆₄ newPtr1 off)
        (C := (s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 seed.length) (by sep_focus))) ?_
      refine Entails.trans (cells24f _ _ _ _ _ _ _ (by bv_omega) (by bv_omega)) ?_
      sep_entail
    · simp [wp_norm]
    · simp [wp_norm, h2run]
    · unfold State.spAligned at *; simpa [wp_norm] using h2al
    · simp [wp_norm, h2sp]
    · simp only [wp_norm]; rw [k2.1 25#5 (by decide)]; simp [wp_norm]
    · simp [wp_norm]
    · refine KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k1.toV)
        (KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k2.toV) ?_)))
      all_goals
        refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.Mgf
