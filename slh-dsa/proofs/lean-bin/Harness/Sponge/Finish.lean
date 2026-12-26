/-
`Sponge::finish` in the harness ELF (`0x22b234`, 42 instructions): pad, permute, squeeze `out.len()` bytes.
-/
import Harness.Sponge.Code
import Harness.Sponge.Ref
import Harness.Permute.Proof
import ProofLib.SepLogic.WP.StepsProcess
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Code

namespace Harness.Sponge.Finish

arm64_proof_prelude

/-! ## Word-array updates at a focused index -/

theorem words_update_idx (ptr : BitVec 64) (ws : List (BitVec 64)) (idx : BitVec 64) (v : BitVec 64)
    (hi : idx.toNat < ws.length) (hsh : 8 * idx.toNat < 2 ^ 64) :
    (((ptr + (idx <<< 3)) ↦₆₄ v) ∗
      (pointsToArray 8 (· ↦₆₄ ·) ptr (ws.take idx.toNat) ∗
       pointsToArray 8 (· ↦₆₄ ·) (ptr + BitVec.ofNat 64 (8 * (idx.toNat + 1))) (ws.drop (idx.toNat + 1)))) =
      (ptr ↦₆₄* ws.set idx.toNat v) := by
  have hm : idx.toNat * 8 < 2 ^ 64 := by omega
  have hshift : idx <<< 3 = BitVec.ofNat 64 (8 * idx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hm,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh, Nat.mul_comm]
  rw [hshift, pointsToWords64_eq_pointsToArray]
  exact pointsToArray_update 8 (· ↦₆₄ ·) ptr ws idx.toNat v hi

theorem words_update (ptr : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (v : BitVec 64)
    (hi : i < ws.length) :
    (((ptr + BitVec.ofNat 64 (8 * i)) ↦₆₄ v) ∗
      (pointsToArray 8 (· ↦₆₄ ·) ptr (ws.take i) ∗
       pointsToArray 8 (· ↦₆₄ ·) (ptr + BitVec.ofNat 64 (8 * (i + 1))) (ws.drop (i + 1)))) =
      (ptr ↦₆₄* ws.set i v) := by
  rw [pointsToWords64_eq_pointsToArray]
  exact pointsToArray_update 8 (· ↦₆₄ ·) ptr ws i v hi

/-! ## Registers `finish` never writes -/

/-- The callee-saved state `finish` does not touch itself (it saves and restores `x19..x21`). -/
def Keep (s0 s : State) : Prop :=
  s.readReg64 (.gpr 22#5) = s0.readReg64 (.gpr 22#5) ∧
  s.readReg64 (.gpr 23#5) = s0.readReg64 (.gpr 23#5) ∧
  s.readReg64 (.gpr 24#5) = s0.readReg64 (.gpr 24#5) ∧
  s.readReg64 (.gpr 25#5) = s0.readReg64 (.gpr 25#5) ∧
  s.readReg64 (.gpr 26#5) = s0.readReg64 (.gpr 26#5) ∧
  s.readReg64 (.gpr 27#5) = s0.readReg64 (.gpr 27#5) ∧
  s.readReg64 (.gpr 28#5) = s0.readReg64 (.gpr 28#5) ∧
  s.readReg64 Reg.fp = s0.readReg64 Reg.fp ∧
  calleeSavedVRegs s = calleeSavedVRegs s0

theorem Keep.trans {a b c : State} (h1 : Keep a b) (h2 : Keep b c) : Keep a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9⟩

theorem Keep.of_calleeSaved {a b : State} (h : CalleeSavedPreserved a b) : Keep a b := by
  obtain ⟨_, _, _, h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩ := h
  exact ⟨h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩

/-! ## Arithmetic the stepper leaves -/

theorem idx_toNat (pos : BitVec 64) : (pos >>> 3).toNat = pos.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shift_toNat (pos : BitVec 64) : ((pos &&& 7#64) <<< 3).toNat % 64 = 8 * (pos.toNat % 8) := by
  have e : (pos &&& 7#64).toNat = pos.toNat % 8 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod pos.toNat 3
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e]
  omega

theorem and_neg8_eq (pos : BitVec 64) : pos &&& 0xfffffffffffffff8#64 = (pos >>> 3) <<< 3 := by
  bv_bits

theorem pad_eq (L : Sponge.Lanes) (pos : BitVec 64) :
    (L.set (pos >>> 3).toNat (L.getD (pos >>> 3).toNat 0#64 ^^^ 31#64 <<< (((pos &&& 7#64) <<< 3).toNat % 64))).set 16
      ((L.set (pos >>> 3).toNat (L.getD (pos >>> 3).toNat 0#64 ^^^ 31#64 <<< (((pos &&& 7#64) <<< 3).toNat % 64))).getD 16 0#64
        ^^^ 9223372036854775808#64) = Sponge.pad L pos.toNat := by
  rw [idx_toNat, shift_toNat, show (9223372036854775808#64) = 1#64 <<< 63 from by decide]
  rfl

/-- `sp - n` stays 16-byte aligned for `n` a multiple of 16. -/
theorem aligned_sub (x : BitVec 64) (n : Nat) (hn : n % 16 = 0)
    (h : (x &&& 15#64 == 0#64) = true) :
    ((x - BitVec.ofNat 64 n) &&& 15#64 == 0#64) = true := by
  have e : ∀ y : BitVec 64, (y &&& 15#64).toNat = y.toNat % 16 := fun y => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 4
  simp only [beq_iff_eq, ← BitVec.toNat_inj, e, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

/-! ## Entry to the first `permute` call -/

set_option maxHeartbeats 8000000 in
theorem head (s : State) (p pos w0 w1 w2 w3 : BitVec 64) (L : Sponge.Lanes)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b234#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = p) (hpos : pos.toNat < 136) (hL : L.length = 25)
    (hpost : ∀ s' : State,
      s'.pc = 0x22af0c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 32#64 → s'.readReg64 .lr = 0x22b280#64 →
      s'.readReg64 (.gpr 0#5) = p → s'.readReg64 (.gpr 20#5) = p →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 2#5) →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 1#5) → Keep s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp - 32#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ ((s.sp - 24#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((s.sp - 8#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         ((p + 200#64) ↦₆₄ pos) ∗ (p ↦₆₄* Sponge.pad L pos.toNat) ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 32#64) ↦₆₄ w0) ∗ ((s.sp - 24#64) ↦₆₄ w1) ∗ ((s.sp - 16#64) ↦₆₄ w2) ∗
       ((s.sp - 8#64) ↦₆₄ w3) ∗ ((p + 200#64) ↦₆₄ pos) ∗ (p ↦₆₄* L) ∗ R) post := by
  have hcode := finish_hasCode
  wp_sym_steps 4
  wp_sym_step
  have hc : (pos.ult 200#64) = true := by
    unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega
  have hge : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, hge, Bool.not_true, Bool.false_eq_true, ite_false]
  wp_sym_steps 7
  have hi : (pos >>> 3).toNat < L.length := by rw [hL, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx p L (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx p L (pos >>> 3) _ hi hsh]
  generalize hL1 : L.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hL]
  rw [pointsToWords64_focus p L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show p + 128#64 = p + BitVec.ofNat 64 (8 * 16) from rfl,
    show BitVec.ofNat 64 136 = BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update p L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  refine sepWP_of_pre_eq ?heq (hpost _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case heq => rw [pad_eq]
  case refine_3 =>
    unfold State.spAligned
    have := aligned_sub s.sp 32 rfl hal
    simpa [wp_norm] using this
  case refine_10 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  all_goals (try simp [wp_norm, hrun, hx0])

/-! ## A call to `permute` -/

abbrev rc : SepProp := Harness.Permute.Code.rcBase ↦₆₄ᵣ* Ref.rc

theorem call_permute (s : State) (p : BitVec 64) (A : Sponge.Lanes) (hA : A.length = 25)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22af0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = p)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((p ↦₆₄* Ref.keccakF A) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦₆₄* A) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  refine SepWP.call_subroutine_frame Harness.Permute.Proof.permute_ok (x := (p, A)) (F := F)
    hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Harness.Permute.Proof.permuteSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hA⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Harness.Permute.Proof.permuteSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Harness.Permute.Proof.permuteSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Harness.Permute.Proof.permuteSpec, sepConj_assoc]

/-! ## One output byte -/

set_option maxHeartbeats 8000000 in
theorem byte (s : State) (p cur : BitVec 64) (A : Sponge.Lanes) (hA : A.length = 25)
    (k m : Nat) (hk : k < 136) (hm : m + 1 < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b298#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (m + 1))
    (hx20 : s.readReg64 (.gpr 20#5) = p) (hx21 : s.readReg64 (.gpr 21#5) = cur)
    (hnext : ∀ s' : State,
      s'.pc = (if m = 0 then 0x22b2d0#64 else 0x22b2b8#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (k + 1) →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 20#5) = p → s'.readReg64 (.gpr 21#5) = cur + 1#64 → Keep s s' →
      SepWP Harness.Text.textProg target s'
        ((p ↦₆₄* A) ∗ ((cur ↦₈ Sponge.byteAt A k) ∗ memRegion (cur + 1#64) m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦₆₄* A) ∗ memRegion cur (m + 1) ∗ F) post := by
  have hcode := finish_hasCode
  rw [Nat.add_comm m 1, memRegion_split cur 1 m (by omega), memRegion_one]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b0 => ?_
  have hkn : (BitVec.ofNat 64 k >>> 3).toNat = k / 8 := by
    rw [idx_toNat, BitVec.toNat_ofNat]; omega
  have hi : (BitVec.ofNat 64 k >>> 3).toNat < A.length := by rw [hA, hkn]; omega
  have hsh : 8 * (BitVec.ofNat 64 k >>> 3).toNat < 2 ^ 64 := by rw [hkn]; omega
  rw [pointsToWords64_focus_idx p A (BitVec.ofNat 64 k >>> 3) hi hsh]
  wp_sym_steps 8
  rw [← pointsToWords64_focus_idx p A (BitVec.ofNat 64 k >>> 3) hi hsh]
  have hsn : ((BitVec.ofNat 64 k &&& 7#64) <<< 3).toNat % 64 = 8 * (k % 8) := by
    rw [shift_toNat]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  have hbyte : BitVec.zeroExtend 8 (A.getD (k / 8) 0#64 >>>
      (((BitVec.ofNat 64 k &&& 7#64) <<< 3).toNat % 64)) = Sponge.byteAt A k := by
    rw [hsn]; rfl
  have hcond : (BitVec.ofNat 64 (m + 1) == 1#64) = decide (m = 0) := by
    by_cases h0 : m = 0
    · subst h0; rfl
    · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj,
        BitVec.toNat_ofNat]
      omega
  rw [hbyte]
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [wp_norm, hcond, decide_eq_true_eq]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm, hx8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [wp_norm, hx19]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp [wp_norm, hx20]
  · simp [wp_norm, hx21]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]

/-! ## Loop header: fall through to the byte read -/

set_option maxHeartbeats 8000000 in
theorem head_lt (s : State) (k : Nat) (hk : k < 136)
    (P : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b2b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k)
    (hnext : ∀ s' : State, s'.pc = 0x22b298#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) → Keep s s' →
      SepWP Harness.Text.textProg target s' P post) :
    SepWP Harness.Text.textProg target s P post := by
  have hcode := finish_hasCode
  wp_sym_steps 2
  have hc : (BitVec.ofNat 64 k == 136#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 2
  have hc2 : (BitVec.ofNat 64 k).ult 200#64 = true := by
    unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega
  simp only [hc2, ite_true]
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx8]
  all_goals try simp [wp_norm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]

/-! ## Loop header with the block used up: permute again -/

set_option maxHeartbeats 8000000 in
theorem head_eq (s : State) (p : BitVec 64) (A : Sponge.Lanes) (hA : A.length = 25)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b2b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 136)
    (hx20 : s.readReg64 (.gpr 20#5) = p)
    (hnext : ∀ s' : State, s'.pc = 0x22b298#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) → Keep s s' →
      SepWP Harness.Text.textProg target s'
        ((p ↦₆₄* Ref.keccakF A) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦₆₄* A) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := finish_hasCode
  wp_sym_steps 2
  wp_sym_steps 1
  wp_sym_step
  refine sepWP_of_pre_eq ?_ (call_permute _ p A hA F 0x22b294#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx20]
  intro sf hpc1 hrun1 hal1 hsp1 hcs1
  have hk := Keep.of_calleeSaved hcs1
  obtain ⟨c19, c20, c21, _⟩ := hcs1
  wp_sym_steps 1
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm, hsp1]
  · simp [wp_norm]
  · simp [wp_norm, c19]
  · simp [wp_norm, c20]
  · simp [wp_norm, c21]
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm, *]

/-! ## One loop iteration -/

theorem loop_step (m : Nat) (s : State) (p cur : BitVec 64) (A : Sponge.Lanes) (k : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hA : A.length = 25) (hk : k ≤ 136) (hm : m + 1 < 2 ^ 64)
    (hpc : s.pc = 0x22b2b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (m + 1))
    (hx20 : s.readReg64 (.gpr 20#5) = p) (hx21 : s.readReg64 (.gpr 21#5) = cur)
    (hafter : ∀ (s2 : State) (A1 : Sponge.Lanes) (k1 : Nat), A1.length = 25 → k1 < 136 →
      Sponge.sqz A k (m + 1) = Sponge.byteAt A1 k1 :: Sponge.sqz A1 (k1 + 1) m →
      s2.pc = (if m = 0 then 0x22b2d0#64 else 0x22b2b8#64) → s2.status = .Running →
      s2.spAligned = true → s2.sp = s.sp →
      s2.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (k1 + 1) →
      s2.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m →
      s2.readReg64 (.gpr 20#5) = p → s2.readReg64 (.gpr 21#5) = cur + 1#64 → Keep s s2 →
      SepWP Harness.Text.textProg target s2
        ((p ↦₆₄* A1) ∗ ((cur ↦₈ Sponge.byteAt A1 k1) ∗ memRegion (cur + 1#64) m) ∗
          (rc ∗ stackFrameAt s.sp 176 ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦₆₄* A) ∗ rc ∗ stackFrameAt s.sp 176 ∗ memRegion cur (m + 1) ∗ F) post := by
  by_cases h136 : k = 136
  · subst h136
    refine head_eq s p A hA (memRegion cur (m + 1) ∗ F) target post hpc hrun hal hx8 hx20 ?_
    intro s1 hpc1 hrun1 hal1 hsp1 hx8' h19 h20 h21 hk1
    have hA1 : (Ref.keccakF A).length = 25 := Sponge.keccakF_length A hA
    refine sepWP_of_pre_eq (P' := (p ↦₆₄* Ref.keccakF A) ∗ memRegion cur (m + 1) ∗
      (rc ∗ stackFrameAt s.sp 176 ∗ F)) (by ac_rfl) ?_
    refine byte s1 p cur (Ref.keccakF A) hA1 0 m (by decide) hm _ target post hpc1 hrun1 hal1 hx8'
      (h19.trans hx19) (h20.trans hx20) (h21.trans hx21) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 hx8'' h19' h20' h21' hk2
    exact hafter s2 (Ref.keccakF A) 0 hA1 (by decide) (by simp [Sponge.sqz]) hpc2 hrun2 hal2
      (hsp2.trans hsp1) hx8'' h19' h20' h21' (hk1.trans hk2)
  · have hlt : k < 136 := by omega
    refine head_lt s k hlt _ target post hpc hrun hal hx8 ?_
    intro s1 hpc1 hrun1 hal1 hsp1 hx8' h19 h20 h21 hk1
    refine sepWP_of_pre_eq (P' := (p ↦₆₄* A) ∗ memRegion cur (m + 1) ∗
      (rc ∗ stackFrameAt s.sp 176 ∗ F)) (by ac_rfl) ?_
    refine byte s1 p cur A hA k m hlt hm _ target post hpc1 hrun1 hal1 hx8'
      (h19.trans hx19) (h20.trans hx20) (h21.trans hx21) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 hx8'' h19' h20' h21' hk2
    exact hafter s2 A k hA hlt (by simp [Sponge.sqz, h136]) hpc2 hrun2 hal2
      (hsp2.trans hsp1) hx8'' h19' h20' h21' (hk1.trans hk2)

/-! ## The squeeze loop -/

theorem loop (m : Nat) : ∀ (s : State) (p cur : BitVec 64) (A : Sponge.Lanes) (k : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    A.length = 25 → k ≤ 136 → m + 1 < 2 ^ 64 →
    s.pc = 0x22b2b8#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (m + 1) →
    s.readReg64 (.gpr 20#5) = p → s.readReg64 (.gpr 21#5) = cur →
    (∀ (sf : State) (A' : Sponge.Lanes), A'.length = 25 → sf.pc = 0x22b2d0#64 →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → Keep s sf →
      SepWP Harness.Text.textProg target sf
        ((p ↦₆₄* A') ∗ rc ∗ stackFrameAt s.sp 176 ∗ (cur ↦ₛ Sponge.sqz A k (m + 1)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      ((p ↦₆₄* A) ∗ rc ∗ stackFrameAt s.sp 176 ∗ memRegion cur (m + 1) ∗ F) post := by
  induction m with
  | zero =>
    intro s p cur A k F target post hA hk hm hpc hrun hal hx8 hx19 hx20 hx21 hexit
    refine loop_step 0 s p cur A k F target post hA hk hm hpc hrun hal hx8 hx19 hx20 hx21 ?_
    intro s2 A1 k1 hA1 hk1 hsqz hpc2 hrun2 hal2 hsp2 _ _ _ _ hk2
    refine sepWP_of_pre_eq ?_ (hexit s2 A1 hA1 (by simpa using hpc2) hrun2 hal2 hsp2 hk2)
    rw [hsqz, Sponge.sqz, pointsToBytes_singleton, memRegion_zero, sepConj_emp]
    ac_rfl
  | succ m ih =>
    intro s p cur A k F target post hA hk hm hpc hrun hal hx8 hx19 hx20 hx21 hexit
    refine loop_step (m + 1) s p cur A k F target post hA hk hm hpc hrun hal hx8 hx19 hx20 hx21 ?_
    intro s2 A1 k1 hA1 hk1 hsqz hpc2 hrun2 hal2 hsp2 hx8' hx19' hx20' hx21' hk2
    refine sepWP_of_pre_eq (P' := (p ↦₆₄* A1) ∗ rc ∗ stackFrameAt s2.sp 176 ∗
      memRegion (cur + 1#64) (m + 1) ∗ ((cur ↦₈ Sponge.byteAt A1 k1) ∗ F)) (by rw [hsp2]; ac_rfl) ?_
    refine ih s2 p (cur + 1#64) A1 (k1 + 1) _ target post hA1 (by omega) (by omega)
      (by simpa using hpc2) hrun2 hal2 hx8' hx19' hx20' hx21' ?_
    intro sf A' hA' hpcf hrunf half hspf hkf
    refine sepWP_of_pre_eq ?_ (hexit sf A' hA' hpcf hrunf half (hspf.trans hsp2) (hk2.trans hkf))
    rw [hsqz, pointsToBytes_cons, hsp2]
    ac_rfl

/-! ## Epilogue -/

set_option maxHeartbeats 8000000 in
theorem tail (s : State) (b v30 v21 v20 v19 : BitVec 64)
    (P : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b2d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = b)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = b + 32#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → Keep s s' →
      SepWP Harness.Text.textProg target s'
        ((b ↦₆₄ v30) ∗ ((b + 8#64) ↦₆₄ v21) ∗ ((b + 16#64) ↦₆₄ v20) ∗ ((b + 24#64) ↦₆₄ v19) ∗ P)
        post) :
    SepWP Harness.Text.textProg target s
      ((b ↦₆₄ v30) ∗ ((b + 8#64) ↦₆₄ v21) ∗ ((b + 16#64) ↦₆₄ v20) ∗ ((b + 24#64) ↦₆₄ v19) ∗ P)
      post := by
  have hcode := finish_hasCode
  subst hsp
  wp_sym_steps 3
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]

/-! ## After the first permutation: an empty output skips the loop -/

set_option maxHeartbeats 8000000 in
theorem mid (s : State) (n : Nat) (hn : n < 2 ^ 64)
    (P : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b280#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 n)
    (hnext : ∀ s' : State, s'.pc = (if n = 0 then 0x22b2d0#64 else 0x22b2b8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      (n ≠ 0 → s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 0) →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) → Keep s s' →
      SepWP Harness.Text.textProg target s' P post) :
    SepWP Harness.Text.textProg target s P post := by
  have hcode := finish_hasCode
  by_cases h0 : n = 0
  · subst h0
    wp_sym_steps 1
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try simp [wp_norm, hrun, hx19]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  · have hc : (BitVec.ofNat 64 n == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
    wp_sym_step
    try simp only [hx19, hc, Bool.false_eq_true, ite_false]
    wp_sym_steps 2
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try simp [wp_norm, hrun, h0]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]

/-! ## The contract -/

def finishSpec : Spec (BitVec 64 × BitVec 64 × Sponge.Lanes × Nat × Nat) where
  pre := fun (p, out, L, pos, n) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = p ∧ s0.readReg64 (.gpr 1#5) = out ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 n ∧ L.length = 25 ∧ pos < 136 ∧ n < 2 ^ 64⌝ ∗
    (p ↦₆₄* L) ∗ ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗ memRegion out n ∗ rc ∗
    stackFrameAt s0.sp 208
  post := fun (p, out, L, pos, n) s0 _ =>
    (∃∗ L' : Sponge.Lanes, ⌜L'.length = 25⌝ ∗ (p ↦₆₄* L')) ∗
    ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗
    (out ↦ₛ Sponge.finishRef L pos n) ∗ rc ∗ stackFrameAt s0.sp 208

def FinishOk : Prop := subroutine_ok Harness.Text.textProg finishBase finishSpec

set_option maxHeartbeats 8000000 in
theorem finish_ok : FinishOk := by
  unfold FinishOk
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, out, L, pos, n⟩ R s0 hpc hrun hpre hal
  simp only [finishSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hL, hpos, hn⟩, hm⟩ := hpre
  rw [show (208 : Nat) = 32 + 176 from rfl, stackFrameAt_split s0.sp 32 176,
    show (32 : Nat) = 8 * 4 from rfl, stackFrameAt_eq_exists_pointsToWords64 s0.sp 4] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 : s0.mem ⊨ ⌜ws.length = 4⌝ ∗ (((s0.sp - BitVec.ofNat 64 (8 * 4)) ↦₆₄* ws) ∗
      (p ↦₆₄* L) ∗ ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗ memRegion out n ∗ rc ∗
      stackFrameAt (s0.sp - BitVec.ofNat 64 (8 * 4)) 176 ∗ R) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ a b c d, ws = [a, b, c, d] := by
    match ws, hws with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp] at hm
  have e0 : s0.sp - BitVec.ofNat 64 (8 * 4) = s0.sp - 32#64 := rfl
  have e1 : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
  have e2 : s0.sp - 32#64 + 8#64 + 8#64 = s0.sp - 16#64 := by bv_omega
  have e3 : s0.sp - 32#64 + 8#64 + 8#64 + 8#64 = s0.sp - 8#64 := by bv_omega
  rw [e0, e3, e2, e1] at hm
  refine ⟨((s0.sp - 32#64) ↦₆₄ w0) ∗ ((s0.sp - 24#64) ↦₆₄ w1) ∗ ((s0.sp - 16#64) ↦₆₄ w2) ∗
      ((s0.sp - 8#64) ↦₆₄ w3) ∗ ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗ (p ↦₆₄* L) ∗
      (memRegion out n ∗ rc ∗ stackFrameAt (s0.sp - 32#64) 176),
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm, ?_⟩
  clear hm
  change SepWP Harness.Text.textProg (s0.readReg64 Reg.lr) s0 _ _
  have hposN : (BitVec.ofNat 64 pos).toNat = pos := by rw [BitVec.toNat_ofNat]; omega
  have fin : ∀ (sf : State) (A' : Sponge.Lanes) (bytes : List (BitVec 8)), A'.length = 25 →
      sf.pc = 0x22b2d0#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s0.sp - 32#64 → Keep s0 sf → bytes = Sponge.finishRef L pos n →
      SepWP Harness.Text.textProg (s0.readReg64 Reg.lr) sf
        (((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 24#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
         ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
         ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗ (p ↦₆₄* A') ∗
         ((out ↦ₛ bytes) ∗ rc ∗ stackFrameAt (s0.sp - 32#64) 176))
        (fun sf P_f =>
          (sf.mem ⊨ P_f ∗ R → sf.mem ⊨ finishSpec.post (p, out, L, pos, n) s0 sf ∗ R) ∧
          sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
    intro sf A' bytes hA' hpcf hrunf half hspf hkf hbytes
    have f1 : s0.sp - 24#64 = s0.sp - 32#64 + 8#64 := by bv_omega
    have f2 : s0.sp - 16#64 = s0.sp - 32#64 + 16#64 := by bv_omega
    have f3 : s0.sp - 8#64 = s0.sp - 32#64 + 24#64 := by bv_omega
    rw [f1, f2, f3]
    refine tail sf (s0.sp - 32#64) _ _ _ _ _ _ _ hpcf hrunf half hspf ?_
    intro s4 hpc4 hrun4 hsp4 h19 h20 h21 hk4
    refine SepWP.done hpc4 hrun4 ⟨?_, ?_, ?_⟩
    · intro hmf
      refine Satisfies.mono (sepConj_mono_left ?_) hmf
      simp only [finishSpec]
      rw [show (208 : Nat) = 32 + 176 from rfl, stackFrameAt_split s0.sp 32 176,
        show (32 : Nat) = 8 * 4 from rfl, stackFrameAt_eq_exists_pointsToWords64 s0.sp 4]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Entails.sepExists_right [s0.readReg64 (.gpr 30#5), s0.readReg64 (.gpr 21#5),
        s0.readReg64 (.gpr 20#5), s0.readReg64 (.gpr 19#5)] ?_
      refine Entails.sepExists_right A' ?_
      rw [sepConj_assoc]
      refine Entails.pure_right hA' ?_
      rw [show ∀ A B C D E F : SepProp, (A ∗ B ∗ C ∗ D ∗ ((E ∗ F) ∗ (stackFrameAt (s0.sp - BitVec.ofNat 64 (8 * 4)) 176))) =
          E ∗ (A ∗ B ∗ C ∗ D ∗ F ∗ stackFrameAt (s0.sp - BitVec.ofNat 64 (8 * 4)) 176) from
          fun _ _ _ _ _ _ => by ac_rfl]
      refine Entails.pure_right rfl ?_
      simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, hbytes]
      rw [e0, show s0.sp - 32#64 + 8#64 + 8#64 = s0.sp - 32#64 + 16#64 by bv_omega,
        show s0.sp - 32#64 + 16#64 + 8#64 = s0.sp - 32#64 + 24#64 by bv_omega]
      exact Entails.of_eq (by ac_rfl)
    · rw [hsp4]; exact BitVec.sub_add_cancel _ _
    · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hkf.trans hk4
      exact ⟨h19, h20, h21, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩
  have hpc0 : s0.pc = 0x22b234#64 := hpc
  refine head s0 p (BitVec.ofNat 64 pos) w0 w1 w2 w3 L
    (memRegion out n ∗ rc ∗ stackFrameAt (s0.sp - 32#64) 176) _ _ hpc0 hrun hal hx0
    (by rw [hposN]; exact hpos) hL ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 hx01 h20 h19 h21 hk1
  rw [hposN]
  refine sepWP_of_pre_eq (P' := (p ↦₆₄* Sponge.pad L pos) ∗ rc ∗ stackFrameAt s1.sp 176 ∗
    (((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 24#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
     ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
     ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗ memRegion out n)) (by rw [hsp1]; ac_rfl) ?_
  refine call_permute s1 p (Sponge.pad L pos) (by rw [Sponge.pad_length, hL]) _ 0x22b280#64 _ _
    hpc1 hrun1 hal1 hlr1 hx01 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  have hk2 := Keep.of_calleeSaved hcs2
  obtain ⟨c19, c20, c21, _⟩ := hcs2
  have hA : (Ref.keccakF (Sponge.pad L pos)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hL])
  refine mid s2 n hn _ _ _ hpc2 hrun2 hal2 (by rw [c19, h19, hx2]) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 hx8 d19 d20 d21 hk3
  by_cases h0n : n = 0
  · subst h0n
    refine sepWP_of_pre_eq ?_ (fin s3 (Ref.keccakF (Sponge.pad L pos)) [] hA (by simpa using hpc3) hrun3
      hal3 (hsp3.trans (hsp2.trans hsp1)) (hk1.trans (hk2.trans hk3)) rfl)
    rw [pointsToBytes_nil, memRegion_zero, hsp1]
    ac_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine sepWP_of_pre_eq (P' := (p ↦₆₄* Ref.keccakF (Sponge.pad L pos)) ∗ rc ∗
      stackFrameAt s3.sp 176 ∗ memRegion out (m + 1) ∗
      (((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 24#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
       ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos))) (by rw [hsp3, hsp2]; ac_rfl) ?_
    refine loop m s3 p out _ 0 _ _ _ hA (by omega) hn (by simpa [h0n] using hpc3) hrun3 hal3
      (hx8 h0n) (by rw [d19, c19, h19, hx2]) (by rw [d20, c20, h20]) (by rw [d21, c21, h21, hx1]) ?_
    intro sf A' hA' hpcf hrunf half hspf hkf
    refine sepWP_of_pre_eq ?_ (fin sf A' _ hA' hpcf hrunf half (hspf.trans (hsp3.trans (hsp2.trans hsp1)))
      (hk1.trans (hk2.trans (hk3.trans hkf))) rfl)
    rw [hsp3, hsp2, hsp1]
    ac_rfl

/-- A call to `Sponge::finish` from another function, through `finish_ok`. -/
theorem call_finish (s : State) (sp p out : BitVec 64) (L : Sponge.Lanes) (pos n : Nat)
    (hL : L.length = 25) (hpos : pos < 136) (hn : n < 2 ^ 64)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b234#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = sp) (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = p)
    (hx1 : s.readReg64 (.gpr 1#5) = out) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 n)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((∃∗ L' : Sponge.Lanes, ⌜L'.length = 25⌝ ∗ (p ↦₆₄* L')) ∗
         ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗
         (out ↦ₛ Sponge.finishRef L pos n) ∗ rc ∗ stackFrameAt sp 208 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦₆₄* L) ∗ ((p + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗ memRegion out n ∗ rc ∗
        stackFrameAt sp 208 ∗ F) post := by
  subst hsp
  refine SepWP.call_subroutine_frame finish_ok (x := (p, out, L, pos, n)) (F := F)
    hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [finishSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hL, hpos, hn⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [finishSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [finishSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [finishSpec, sepConj_assoc]

end Harness.Sponge.Finish
